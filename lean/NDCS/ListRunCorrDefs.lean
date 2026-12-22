/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6.2: the correction loops of the list program, cut into chunks

The corrections `extra`, `other`, `peak` (`deltaRun`), `star5gain` (`fifthRun`) and `savings` of
`NDCS/ListProgCorr.lean` (the corresponding loops of `no_singleton` in
`verification/experiments/verify_general.py`) are single passes over the stages. To evaluate them
in the kernel over all stages `3 ≤ k ≤ 2500` in chunks with explicit intermediate values, this file
defines versions of the loops that return their whole state and proves:

* `deltaGo_eq_S`, `deltaS_append`: `deltaGo` is the projection of `deltaS`, which composes over
  concatenated lists of primes;
* `vecOf_cons`: the vector `vecOf l = [D_0(l), …, D_4(l)]` of the sums `sbtN m l` (the sum of all
  entries but the `m` largest) is updated by `vecStep` when an entry is pushed. So the list of
  `prices` (which grows with the stages) can be replaced by these five numbers;
* `fifthGo_eq_S`, `fifthS_append`: `fifthGo` (with the list of prices) is `fifthS` (with the vector)
  up to `vecOf`;
* `savings_eq`: `savings = (vecOf prices)[4]`.

These are used by `NDCS/ListRunCorr.lean`.
-/
import NDCS.ListRunDefs
import NDCS.ListProgCorr

namespace NDCS

namespace ListProg

namespace Run

open CertStep GridCert

/-! ### `extra`, `other`, `peak` -/

abbrev DState := List ℕ × List ℕ × ℤ × ℤ × ℤ

/-- The loop of `deltaGo`, keeping the laws `f`, `v`. -/
def deltaS (T : List ℕ) : List ℕ → ℕ → DState → DState
  | [], _, s => s
  | q :: qs, k, (f, v, e, o, p) =>
    force (stageP q) fun P =>
    force (stageT T k P) fun t =>
    force (2 * P - t) fun d =>
    forceZ (ceilZ (dsumGo (w0 t) f v 0 1 0) d) fun inc =>
    forceZ (ceilZ (dsumGo (w1 t) f v 0 1 0) d) fun alt =>
    forceList (step f q P d 2) fun f' =>
    forceList (step v q P d 0) fun v' =>
    deltaS T qs (k + 1) (f', v', e + inc, o + alt, max p (inc - alt))

theorem deltaGo_eq_S (T : List ℕ) : ∀ (qs : List ℕ) (k : ℕ) (f v : List ℕ) (e o p : ℤ),
    deltaGo T qs k f v e o p = (deltaS T qs k (f, v, e, o, p)).2.2
  | [], _, _, _, _, _, _ => rfl
  | q :: qs, k, f, v, e, o, p => by
    simp only [deltaGo, deltaS, force_eq, forceZ_eq, forceList_eq]
    exact deltaGo_eq_S T qs _ _ _ _ _ _

theorem deltaS_append (T : List ℕ) : ∀ (qs₁ qs₂ : List ℕ) (k : ℕ) (s : DState),
    deltaS T (qs₁ ++ qs₂) k s = deltaS T qs₂ (k + qs₁.length) (deltaS T qs₁ k s)
  | [], _, _, _ => rfl
  | q :: qs, qs₂, k, (f, v, e, o, p) => by
    simp only [List.cons_append, deltaS, force_eq, forceZ_eq, forceList_eq, List.length_cons]
    rw [deltaS_append T qs qs₂ (k + 1)]
    congr 1; omega

/-! ### The vector of `sbtN` -/

/-- `[D_0(l), …, D_4(l)]`, `D_m = sbtN m`. -/
def vecOf (l : List ℕ) : List ℕ := [sbtN 0 l, sbtN 1 l, sbtN 2 l, sbtN 3 l, sbtN 4 l]

/-- The update of the vector when `x` is pushed in front. -/
def vecStep (x : ℕ) : List ℕ → List ℕ
  | [a0, a1, a2, a3, a4] => [x + a0, min (x + a1) a0, min (x + a2) a1, min (x + a3) a2, min (x + a4) a3]
  | V => V

theorem vecOf_cons (x : ℕ) (l : List ℕ) : vecOf (x :: l) = vecStep x (vecOf l) := by
  simp [vecOf, vecStep, sbtN, List.sum_cons]

theorem vecOf_nil : vecOf [] = [0, 0, 0, 0, 0] := by simp [vecOf, sbtN]

/-! ### `star5gain` and the prices -/

abbrev FState := List ℕ × List ℕ × List ℕ × List ℕ × ℤ

/-- The loop of `fifthGo`, with the vector `vecOf` of the prices instead of the prices. -/
def fifthS (T : List ℕ) : List ℕ → ℕ → FState → FState
  | [], _, s => s
  | q :: qs, k, (fi, fU, fB, V, g) =>
    force (stageP q) fun P =>
    force (stageT T k P) fun t =>
    force (2 * P - t) fun d =>
    force (wsumGo (wPrice t) fi 0 1 0 / (4 * d)) fun price =>
    forceZ (3 * dsumGo (wGain t) fU fB 0 1 0 / ((4 * d : ℕ) : ℤ)) fun gain =>
    forceList (step fi q P d 0) fun fi' =>
    forceList (lowStep fU q P d) fun fU' =>
    forceList (step fB q P d 1) fun fB' =>
    forceList (vecStep price V) fun V' =>
    fifthS T qs (k + 1) (fi', fU', fB', V', g + gain)

theorem fifthGo_eq_S (T : List ℕ) : ∀ (qs : List ℕ) (k : ℕ) (fi fU fB pr : List ℕ) (g : ℤ),
    ((fifthS T qs k (fi, fU, fB, vecOf pr, g)).2.2.2.1,
      (fifthS T qs k (fi, fU, fB, vecOf pr, g)).2.2.2.2) =
      (vecOf (fifthGo T qs k fi fU fB pr g).1, (fifthGo T qs k fi fU fB pr g).2)
  | [], _, _, _, _, _, _ => rfl
  | q :: qs, k, fi, fU, fB, pr, g => by
    simp only [fifthGo, fifthS, force_eq, forceZ_eq, forceList_eq]
    rw [← vecOf_cons]
    exact fifthGo_eq_S T qs _ _ _ _ _ _

theorem fifthS_append (T : List ℕ) : ∀ (qs₁ qs₂ : List ℕ) (k : ℕ) (s : FState),
    fifthS T (qs₁ ++ qs₂) k s = fifthS T qs₂ (k + qs₁.length) (fifthS T qs₁ k s)
  | [], _, _, _ => rfl
  | q :: qs, qs₂, k, (fi, fU, fB, V, g) => by
    simp only [List.cons_append, fifthS, force_eq, forceZ_eq, forceList_eq, List.length_cons]
    rw [fifthS_append T qs qs₂ (k + 1)]
    congr 1; omega

/-- `star5gain` and `savings` from the run with the vector. -/
theorem fifthRun_eq_S (qs0 T : List ℕ) (W L : ℕ) :
    (fifthRun qs0 T W L).2 =
      (fifthS T (qs0.drop 1) 4 (initial W L, initial W L, initial W L, [0, 0, 0, 0, 0], 0)).2.2.2.2 ∧
    savings qs0 T W L =
      ((fifthS T (qs0.drop 1) 4
        (initial W L, initial W L, initial W L, [0, 0, 0, 0, 0], 0)).2.2.2.1).getD 4 0 := by
  have h := fifthGo_eq_S T (qs0.drop 1) 4 (initial W L) (initial W L) (initial W L) [] 0
  rw [vecOf_nil] at h
  simp only [Prod.mk.injEq] at h
  refine ⟨by unfold fifthRun; rw [h.2], ?_⟩
  unfold savings fifthRun
  rw [h.1]
  simp [vecOf]

/-! ### Chunk chaining -/

theorem delta_chain (qs0 T : List ℕ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ qs0.length) (s₁ s₂ : DState)
    (h : deltaS T ((qs0.drop a).take (b - a)) (3 + a) s₁ = s₂) :
    deltaS T (qs0.drop a) (3 + a) s₁ = deltaS T (qs0.drop b) (3 + b) s₂ := by
  conv_lhs => rw [← List.take_append_drop (b - a) (qs0.drop a)]
  rw [deltaS_append, h, List.drop_drop, List.length_take, List.length_drop]
  rw [show a + (b - a) = b by omega, show 3 + a + min (b - a) (qs0.length - a) = 3 + b by omega]

/-- The same for `fifthS`, whose stages start at `4` (`fifthRun` runs over `qs0.drop 1`). -/
theorem fifth_chain (qs0 T : List ℕ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ qs0.length) (s₁ s₂ : FState)
    (h : fifthS T ((qs0.drop a).take (b - a)) (3 + a) s₁ = s₂) :
    fifthS T (qs0.drop a) (3 + a) s₁ = fifthS T (qs0.drop b) (3 + b) s₂ := by
  conv_lhs => rw [← List.take_append_drop (b - a) (qs0.drop a)]
  rw [fifthS_append, h, List.drop_drop, List.length_take, List.length_drop]
  rw [show a + (b - a) = b by omega, show 3 + a + min (b - a) (qs0.length - a) = 3 + b by omega]

/-- The decoder of a law of `45` entries (variable-length digits, as for the stores). -/
def decLaw (n : ℕ) : List ℕ := unpackV 45 n

def encLaw (u : List ℕ) : ℕ := packV u

end Run

end ListProg

end NDCS
