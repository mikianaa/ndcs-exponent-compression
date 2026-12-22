/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: definitions for the full kernel run of the list program (`N = 2500`)

The files `NDCS/ListRun*.lean` evaluate the dynamic program of `NDCS/ListProg.lean` (the function
`no_singleton` of `verification/experiments/verify_general.py`) and its corrections over all stages
`3 ≤ k ≤ N = 2500` (schedule `ns`, `W = 10^42`, `L = 45`). This file contains what they share:

* `qsAll`: the stage primes `p_3, …, p_2500` as the concatenation of the explicit chunks of
  `NDCS/GridRunPrimes.lean`; `qsAll_eq : qsAll = GridRun.stagePrimes` (`= Sieve.primes2500.drop 2`,
  i.e. `PS[3], …, PS[2500]` by `Sieve.primes2500_eq_nth`), `qsAll_length`, `good_qsAll`.
* **Compressed boundary data.** The intermediate stores of laws and the intermediate states of the
  dynamic program are not written as list literals (about `16` KB per store as a list of numerals,
  and a much larger `.olean`) but as single natural numbers, read back by the decoders `decStore`
  (variable-length binary digits, `unpackV`) and `decStates` (digits in base `2^150` for the values,
  base `128` for the codes of the keys). No property of the decoders is needed: every chunk equation
  is checked by the kernel with the decoders evaluated in place, the first store is identified with
  `initStore` (`Stores.S0_eq` in `NDCS/ListRunStore0.lean`), the first states with `[((0,0,0),0)]`,
  and only `maxV` of the last states is used. The encoders `encStore`, `encKeys`, `encVals` are only
  used to print the data (`#eval`).
* `storeGo`, `dpRun_fst`: the store evolves independently of the label (the first component of
  `dpRun`), so the stores are checked once (`NDCS/ListRunStore*.lean`) and shared by all labels.
* `run_chain`: a run from `3 + a` equals the run from `3 + b` once the store equation and the states
  of the chunk between are known (`NDCS.ListProg.Eval.chunk_step` specialised to `qsAll`).
-/
import NDCS.ListProgEvalData
import NDCS.GridRunPrimes

namespace NDCS

namespace ListProg

namespace Run

open GridCert CertStep

/-- The stage primes `p_3, …, p_2500`, as the explicit chunks of `NDCS/GridRunPrimes.lean`. -/
def qsAll : List ℕ :=
  GridRun.chunk0 ++ GridRun.chunk1 ++ GridRun.chunk2 ++ GridRun.chunk3 ++ GridRun.chunk4 ++
    GridRun.chunk5 ++ GridRun.chunk6 ++ GridRun.chunk7 ++ GridRun.chunk8 ++ GridRun.chunk9

theorem qsAll_eq : qsAll = GridRun.stagePrimes := GridRun.stagePrimes_eq.symm

theorem qsAll_length : qsAll.length = 2498 := by decide +kernel

theorem good_qsAll : Good qsAll := by
  intro q hq
  rw [qsAll_eq] at hq
  have := GridRun.stagePrimes_ge q hq
  omega

theorem qsAll_ne : qsAll ≠ [] := by
  intro h; have := qsAll_length; rw [h] at this; simp at this

/-! ### Compressed data -/

/-- The base of the digits of the values of the states. -/
def base : ℕ := 2 ^ 150

/-- The first `c` digits of `n` in base `B` (least significant first). -/
def unpack (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | c + 1, n => force (n / B) fun m => (n % B) :: unpack B c m

/-- `a₀ + B a₁ + B² a₂ + …`. -/
def pack (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + B * pack B l

/-- Variable-length digits: each entry is its bit length `ℓ < 256` (`8` bits) followed by `ℓ` bits. -/
def unpackV : ℕ → ℕ → List ℕ
  | 0, _ => []
  | c + 1, n =>
    force (n / 256) fun m => force (2 ^ (n % 256)) fun B =>
    force (m / B) fun r => (m % B) :: unpackV c r

def packV : List ℕ → ℕ
  | [] => 0
  | a :: l => a.log2 + 1 + 256 * (a + 2 ^ (a.log2 + 1) * packV l)

/-- Splits a list into the laws of a store (`45` entries each), with the keys `storeKeys`. -/
def splitLaws : List (List ℕ) → List ℕ → Store
  | [], _ => []
  | S :: Ss, l => (S, l.take 45) :: splitLaws Ss (l.drop 45)

/-- **The decoder of a store**: the eight laws of `storeKeys`, `45` entries each. -/
def decStore (n : ℕ) : Store := splitLaws storeKeys (unpackV 360 n)

def encStore (s : Store) : ℕ := packV (s.flatMap Prod.snd)

/-- The states with the codes `c + 2 b + 8 u` of the keys and the values. -/
def zipStates : List ℕ → List ℕ → States
  | k :: ks, v :: vs => ((k % 2, k / 2 % 4, k / 8), v) :: zipStates ks vs
  | _, _ => []

/-- **The decoder of the states**: `n` holds the number `m` of states (`n % 256`) and the codes of
the keys (base `128`), `w` the values (base `2^150`). -/
def decStates (n w : ℕ) : States :=
  zipStates (unpack 128 (n % 256) (n / 256)) (unpack base (n % 256) w)

def encKeys (st : States) : ℕ :=
  st.length + 256 * pack 128 (st.map fun ((c, b, u), _) => c + 2 * b + 8 * u)

def encVals (st : States) : ℕ := pack base (st.map Prod.snd)

/-! ### The store alone -/

/-- The evolution of the store of laws alone (the first component of `dpRun`). -/
def storeGo (T : List ℕ) : List ℕ → ℕ → Store → Store
  | [], _, store => store
  | q :: qs, k, store =>
    force (stageP q) fun P =>
    force (stageT T k P) fun t =>
    force (2 * P - t) fun d =>
    storeGo T qs (k + 1) (stepStore k q P d store)

theorem dpRun_fst (kind : RuleKind) (pivot : ℕ) (tab : List (List ℕ)) (qs0 T : List ℕ) :
    ∀ (qs : List ℕ) (k : ℕ) (store : Store) (st : States),
      (dpRun kind pivot tab qs0 T qs k store st).1 = storeGo T qs k store
  | [], _, _, _ => rfl
  | q :: qs, k, store, st => by
    simp only [dpRun, storeGo, force_eq]
    exact dpRun_fst kind pivot tab qs0 T qs _ _ _

/-! ### Chaining -/

/-- A run from `3 + a` is the chunk `a ≤ i < b` followed by the run from `3 + b`; the store after
the chunk is given by `storeGo`, the states by the chunk run. -/
theorem run_chain (kind : RuleKind) (pivot : ℕ) (tab : List (List ℕ)) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ 2498) (S₁ S₂ : Store) (st₁ st₂ : States)
    (hS : storeGo schedNs ((qsAll.drop a).take (b - a)) (3 + a) S₁ = S₂)
    (h : (dpRun kind pivot tab qsAll schedNs ((qsAll.drop a).take (b - a)) (3 + a) S₁ st₁).2 = st₂) :
    dpRun kind pivot tab qsAll schedNs (qsAll.drop a) (3 + a) S₁ st₁ =
      dpRun kind pivot tab qsAll schedNs (qsAll.drop b) (3 + b) S₂ st₂ := by
  refine Eval.chunk_step kind pivot tab qsAll schedNs a b hab (by rw [qsAll_length]; exact hb)
    S₁ S₂ st₁ st₂ ?_
  rw [← hS, ← h, ← dpRun_fst kind pivot tab qsAll schedNs]

theorem qsAll_drop_end : qsAll.drop 2498 = [] := by
  rw [List.drop_eq_nil_iff, qsAll_length]

end Run

end ListProg

end NDCS
