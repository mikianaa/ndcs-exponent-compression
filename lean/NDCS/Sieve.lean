/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# A kernel-evaluable prime sieve

The certified finite sums of Section 8 run over the primes `p_k`. The continuation planned in
`lean/ROADMAP.md` (items 4 and 5) runs the exact computation over all primes up to about `2^25`
and only then switches to the dyadic Chebyshev blocks. Both need the primes as an explicit list
that the kernel can compute by itself (no `native_decide`). This file provides that list and
proves it correct.

## The program

The range `[lo, lo + n W)` is cut into `n` segments of width `W`. A segment is one natural number
`mask`, used as a bitmask in which bit `j` stands for `lo + j`. It starts as `2^W - 1`. For every
number `p ≥ 2` of the sieving list, `cross` clears the multiples of `p` that are at least `p²`.
These multiples form the geometric pattern `(2^{pK} - 1)/(2^p - 1) = ∑_{k<K} 2^{pk}`, shifted to
the first multiple `s = firstMul lo p`. So each sieving number costs a constant number of big-number
operations. The surviving bits are read by `extract`, which splits the mask in halves down to
blocks of 256 bits and skips empty halves. Inside a block, `pop` jumps from one set bit to the next.
It guesses the position `t` of the lowest set bit by a table lookup (`2^t = gcd(m, 2^256)`, read
modulo `269`), checks the guess (`m % 2^t = 0`), and falls back to `t = 0` when the check fails.
So correctness never depends on the table. The output comes in increasing order. Each segment is
built in front of the next one through an accumulator, so no list is appended. The kernel
computes `Nat.add/sub/mul/div/mod/gcd/beq/ble/land/lor/xor/shiftLeft/shiftRight/pow` with GMP.
`Nat.log2` is not among them: it is used only on `W`, never on a mask.

About strictness: the `match n with | 0 => f 0 | m + 1 => f (m + 1)` pattern was measured to cost
about 1.7 ms per call on a 65536-bit number (the kernel turns the literal into `Nat.succ` of its
predecessor). Over a chain of 783 crossings that made it about 30 times slower than no forcing. So
`force` here evaluates its argument through `Nat.beq n 0` instead, which costs about as little as
plain sharing. The hot loops `pop` and `extract` are written with the raw `Nat.*` functions; this
saves about 40% compared with the `%`, `>>>` notation. Fuels stay small (structural recursion on a
fuel of `65536` was measurably slow).

## What is proved

With `Hit p x := 2 ≤ p ∧ p * p ≤ x ∧ p ∣ x` (`x` is crossed out by `p`):

* `mem_sieve`: `x ∈ sieve lo W ps n ↔ lo ≤ x ∧ x < lo + n * W ∧ ∀ p ∈ ps, ¬ Hit p x`, for all
  `lo`, `W`, `ps`, `n`, with no hypothesis.
* `sieve_sorted`: the output is strictly increasing (`List.Pairwise (· < ·)`).
* `prime_mem_sieve` (**soundness**, the form the continuation uses): every prime of the range is in
  the output, whatever the sieving list. `mem_sieve_bounds`: the elements lie in the range.
* `mem_sieve_iff_prime` (**exactness**): if `2 ≤ lo` and `ps` contains every prime `p` with
  `p * p < lo + n * W`, the output is exactly the set of primes of the range.
* `getElem_eq_nth_prime`: if a strictly increasing list has exactly the primes below `B` as its
  members, its `k`-th entry is `Nat.nth Nat.Prime k`.

## Certificates

* `smallPrimes := sieve 2 5998 (List.range 78) 1` is exactly the list of primes below `6000`
  (`mem_smallPrimes`; `78² > 6000`). Since `6000² > 2^25`, `mem_sieve_smallPrimes_iff` makes
  `sieve lo W smallPrimes n` exact on every range inside `[2, 3.6 · 10^7)`.
* `primes2500 := sieve 2 22306 (List.range 150) 1` is exactly the list of primes up to `22307`
  (`mem_primes2500`; sieving by every number below `150` suffices because `150² > 22307`).
  `primes2500_length` and `primes2500_last`, both checked by `decide +kernel`, show that it has
  `2500` entries and that the last one is `22307`. `primes2500_eq_nth` shows
  `primes2500[k] = Nat.nth Nat.Prime k`, so the list is `PS[1..2500]` of
  `verification/experiments/verify_general.py`, where `PS[k]` is the `k`-th prime and
  `PS[0] = 0`. `nth_prime_2499` gives `Nat.nth Nat.Prime 2499 = 22307`.
* `sieve_top_length` is a sample at the top of the range: `[2^25 - 2^16, 2^25)` contains `3732`
  primes (checked by the kernel in about one second).

## How this will be used

The finite sums over `k ≤ N = 2500` take their primes from `primes2500`, and `primes2500_eq_nth`
links them to `Nat.nth Nat.Prime`. The continuation up to `2^25` runs over
`sieve lo W smallPrimes n`, with `lo`, `W` and `n` chosen to cover `(p_J, 2^25]`, split into
lemmas of one segment each. It needs only `prime_mem_sieve` (every prime of the range is present)
and `sieve_sorted` (increasing order). By `mem_sieve_smallPrimes_iff` the list is in fact exact.

## Timings (`decide +kernel`, `set_option Elab.async false`, one theorem at a time)

Each figure is a statement `(sieve lo W smallPrimes n).length = c`. It includes the evaluation of
`smallPrimes` (about 0.13 s) and the `length` itself (about 0.1 ms per element).

| range | segments | primes | time |
| --- | --- | --- | --- |
| `[2, 22308)` (`primes2500_length`) | 1 × 22306 | 2500 | 0.4 s |
| `[2^20, 2^20 + 2^16)` | 1 × 2^16 | 4731 | 1.6–1.7 s |
| `[2^25 - 2^16, 2^25)` | 1 × 2^16 | 3732 | 0.95 s |
| `[2^25 - 2^18, 2^25)` | 1 × 2^18 | 15129 | 3.0 s |
| `[2^25 - 2^18, 2^25)` | 4 × 2^16 | 15129 | 3.6 s |
| `[2^25 - 2^20, 2^25)` | 1 × 2^20 | 60598 | 11.4 s |
| `[2^25 - 2^20, 2^25)` | 16 × 2^16 | 60598 | 21 s |

The cost is about `0.2 ms` per prime, nearly all of it in reading the bits; the crossing costs about
`0.6 s` per `2^18` at the top of the range. Extrapolation to `[2, 2^25)`, which holds
`π(2^25) = 2063689` primes: `512` lemmas of width `2^16` take about `512 × (1–1.7 s) ≈ 9–15 min`,
and `32` lemmas of width `2^20` take about `32 × 12 s ≈ 6.5 min`. Long chains of segments in
a single declaration grow slower than linearly (the kernel caches grow), so one segment per
lemma is better.
-/
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace NDCS

namespace Sieve

/-! ### Strict evaluation -/

/-- Evaluates `n` (through `Nat.beq`, which the kernel computes with GMP) before passing it on. -/
def force {β : Sort _} (n : ℕ) (f : ℕ → β) : β := cond (Nat.beq n 0) (f 0) (f n)

theorem force_eq {β : Sort _} (n : ℕ) (f : ℕ → β) : force n f = f n := by
  unfold force
  cases h : Nat.beq n 0
  · rfl
  · rw [Nat.eq_of_beq_eq_true h]; rfl

/-! ### The program -/

/-- `x` is crossed out by the sieving number `p`. -/
def Hit (p x : ℕ) : Prop := 2 ≤ p ∧ p * p ≤ x ∧ p ∣ x

instance (p x : ℕ) : Decidable (Hit p x) := by unfold Hit; infer_instance

/-- The geometric pattern `∑_{k < K} 2^{p k}`: bits at the multiples of `p` below `p K`. -/
def pattern (p K : ℕ) : ℕ := (2 ^ (p * K) - 1) / (2 ^ p - 1)

/-- The first multiple of `p` that is at least `lo` and at least `p * p`. -/
def firstMul (lo p : ℕ) : ℕ := max (p * p) ((lo + p - 1) / p * p)

/-- Clears in the segment mask (bit `j` is `lo + j`, width `W`) the multiples of `p` that are at
least `p * p`. -/
def cross (lo W mask p : ℕ) : ℕ :=
  if p < 2 then mask else
  let s := firstMul lo p
  if lo + W ≤ s then mask else
  let r := s - lo
  let M := pattern p ((W - r + p - 1) / p)
  mask ^^^ (mask &&& (M <<< r))

/-- Crosses out by all numbers of the list. -/
def crossAll (lo W : ℕ) : ℕ → List ℕ → ℕ
  | mask, [] => mask
  | mask, p :: ps => force (cross lo W mask p) fun m => crossAll lo W m ps

/-- The table of `i` at the byte `2^i mod 269`, `i < 256` (`2` is a primitive root mod `269`). -/
def logTable : ℕ := (List.range 256).foldl (fun T i => T ||| (i <<< (8 * (2 ^ i % 269)))) 0

/-- A guess for the position of the lowest set bit of `0 < m < 2^256`. It is only used for speed:
the guess is checked by `pop`. -/
def guess (m : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight logTable (Nat.mul 8 (Nat.mod (Nat.gcd m (Nat.pow 2 256)) 269))) 256

/-- Reads the set bits of `m < 2^f`, as `base + i`, in front of `acc`, lowest bit first. -/
def pop : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | f + 1, m, base, acc =>
      cond (Nat.beq m 0) acc
        (let t0 := guess m
         let t := cond (Nat.beq (Nat.mod m (Nat.pow 2 t0)) 0) t0 0
         let m1 := Nat.shiftRight m t
         let b := Nat.add base t
         let rest := pop f (Nat.shiftRight m1 1) (Nat.succ b) acc
         cond (Nat.beq (Nat.mod m1 2) 1) (b :: rest) rest)

/-- The step of `pop`, in the usual notation. -/
theorem pop_succ (f m base acc) : pop (f + 1) m base acc =
    cond (Nat.beq m 0) acc
      (let t0 := guess m
       let t := cond (Nat.beq (m % 2 ^ t0) 0) t0 0
       let m1 := m >>> t
       let b := base + t
       let rest := pop f (m1 >>> 1) (b + 1) acc
       cond (Nat.beq (m1 % 2) 1) (b :: rest) rest) := rfl

/-- Reads the set bits of `m < 2^(2^(d + 8))`, as `base + i`, in front of `acc`;
binary splitting down to blocks of `256` bits, which are read by `pop`. -/
def extract : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, m, base, acc => pop 256 m base acc
  | d + 1, m, base, acc =>
      cond (Nat.beq m 0) acc
        (let h := Nat.pow 2 (d + 8)
         extract d (Nat.mod m (Nat.pow 2 h)) base
           (extract d (Nat.shiftRight m h) (Nat.add base h) acc))

/-- The step of `extract`, in the usual notation. -/
theorem extract_succ (d m base acc) : extract (d + 1) m base acc =
    cond (Nat.beq m 0) acc
      (let h := 2 ^ (d + 8)
       extract d (m % 2 ^ h) base (extract d (m >>> h) (base + h) acc)) := rfl

/-- The sieved segment `[lo, lo + W)`, in front of `acc`. -/
def segment (lo W : ℕ) (ps : List ℕ) (acc : List ℕ) : List ℕ :=
  extract (Nat.log2 W + 1 - 8) (crossAll lo W (2 ^ W - 1) ps) lo acc

/-- The sieved range `[lo, lo + n W)`, in `n` segments of width `W`. -/
def sieve (lo W : ℕ) (ps : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => segment lo W ps (sieve (lo + W) W ps n)

/-! ### The geometric pattern -/

/-- `∑_{k < K} 2^{p k}`, recursively. -/
def geo (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | K + 1 => 2 ^ p * geo p K + 1

theorem geo_mul (p K : ℕ) : (2 ^ p - 1) * geo p K + 1 = 2 ^ (p * K) := by
  induction K with
  | zero => simp [geo]
  | succ K ih =>
    simp only [geo]
    rw [show p * (K + 1) = p * K + p by ring, pow_add, ← ih]
    obtain ⟨a, ha⟩ : ∃ a, 2 ^ p = a + 1 :=
      ⟨2 ^ p - 1, by have := Nat.one_le_two_pow (n := p); omega⟩
    rw [ha, Nat.add_sub_cancel]
    ring

theorem pattern_eq {p : ℕ} (hp : 1 ≤ p) (K : ℕ) : pattern p K = geo p K := by
  have h2 : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have hpos : 0 < 2 ^ p - 1 := by omega
  have := geo_mul p K
  unfold pattern
  rw [show 2 ^ (p * K) - 1 = (2 ^ p - 1) * geo p K by omega, Nat.mul_div_cancel_left _ hpos]

theorem testBit_geo {p : ℕ} (hp : 1 ≤ p) (K j : ℕ) :
    (geo p K).testBit j = decide (j < p * K ∧ p ∣ j) := by
  induction K generalizing j with
  | zero => simp [geo]
  | succ K ih =>
    have h1 : 1 < 2 ^ p := Nat.one_lt_two_pow (by omega)
    simp only [geo]
    rw [Nat.testBit_two_pow_mul_add _ h1]
    by_cases hj : j < p
    · rw [if_pos hj]
      have hpK : j < p * (K + 1) := by rw [Nat.mul_succ]; omega
      by_cases hj0 : j = 0
      · subst hj0; simp [hpK]
      · have : ¬ p ∣ j := fun h => hj0 (Nat.eq_zero_of_dvd_of_lt h hj)
        have h1j : Nat.testBit 1 j = false := by
          cases h : Nat.testBit 1 j
          · rfl
          · exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h) hj0
        simp [h1j, this]
    · rw [if_neg hj, ih]
      have e : j = (j - p) + p := by omega
      have hd : p ∣ j - p ↔ p ∣ j := by
        conv_rhs => rw [e]
        exact (Nat.dvd_add_self_right).symm
      have hl : j - p < p * K ↔ j < p * (K + 1) := by rw [Nat.mul_succ]; omega
      simp only [hd, hl]

theorem testBit_pattern {p : ℕ} (hp : 1 ≤ p) (K j : ℕ) :
    (pattern p K).testBit j = decide (j < p * K ∧ p ∣ j) := by
  rw [pattern_eq hp, testBit_geo hp]

/-! ### The first multiple -/

theorem le_ceil_mul {p : ℕ} (hp : 1 ≤ p) (a : ℕ) : a ≤ (a + p - 1) / p * p := by
  have h := Nat.div_add_mod (a + p - 1) p
  have hr := Nat.mod_lt (a + p - 1) (show 0 < p by omega)
  rw [Nat.mul_comm] at h
  generalize (a + p - 1) / p * p = A at *
  generalize (a + p - 1) % p = R at *
  omega

theorem ceil_mul_le {p a c : ℕ} (hp : 1 ≤ p) (h : a ≤ p * c) : (a + p - 1) / p * p ≤ p * c := by
  have hq : (a + p - 1) / p < c + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm c]
    omega
  rw [Nat.mul_comm p c]
  exact Nat.mul_le_mul_right _ (by omega)

theorem dvd_firstMul (lo p : ℕ) : p ∣ firstMul lo p := by
  unfold firstMul
  rcases le_total (p * p) ((lo + p - 1) / p * p) with h | h
  · rw [max_eq_right h]; exact Dvd.intro_left _ rfl
  · rw [max_eq_left h]; exact Dvd.intro _ rfl

theorem le_firstMul {p : ℕ} (hp : 1 ≤ p) (lo : ℕ) : lo ≤ firstMul lo p ∧ p * p ≤ firstMul lo p :=
  ⟨(le_ceil_mul hp lo).trans (le_max_right _ _), le_max_left _ _⟩

theorem firstMul_le {p lo x : ℕ} (hp : 1 ≤ p) (hx : p ∣ x) (hlo : lo ≤ x) (hpp : p * p ≤ x) :
    firstMul lo p ≤ x := by
  obtain ⟨c, rfl⟩ := hx
  exact max_le hpp (ceil_mul_le hp hlo)

/-- The hits of `p` at or above `lo` are the numbers `s + p i`, `s = firstMul lo p`. -/
theorem hit_iff {p lo j : ℕ} (hp : 2 ≤ p) :
    Hit p (lo + j) ↔ firstMul lo p - lo ≤ j ∧ p ∣ j - (firstMul lo p - lo) := by
  obtain ⟨hlo, hpp⟩ := le_firstMul (show 1 ≤ p by omega) lo
  have hs := dvd_firstMul lo p
  constructor
  · rintro ⟨-, h1, h2⟩
    have := firstMul_le (show 1 ≤ p by omega) h2 (Nat.le_add_right lo j) h1
    refine ⟨by omega, ?_⟩
    have e : lo + j = firstMul lo p + (j - (firstMul lo p - lo)) := by omega
    rw [e] at h2
    exact (Nat.dvd_add_right hs).mp h2
  · rintro ⟨h1, h2⟩
    have e : lo + j = firstMul lo p + (j - (firstMul lo p - lo)) := by omega
    refine ⟨hp, by omega, ?_⟩
    rw [e]
    exact (Nat.dvd_add_right hs).mpr h2

/-! ### Crossing out -/

theorem testBit_xor_and (mask X j : ℕ) :
    (mask ^^^ (mask &&& X)).testBit j = (mask.testBit j && !X.testBit j) := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases mask.testBit j <;> cases X.testBit j <;> rfl

/-- One crossing step, for a mask without bits at or above `W`. -/
theorem testBit_cross {lo W mask p : ℕ} (hmask : ∀ j, W ≤ j → mask.testBit j = false) (j : ℕ) :
    (cross lo W mask p).testBit j = (mask.testBit j && !decide (Hit p (lo + j))) := by
  unfold cross
  by_cases hp : p < 2
  · rw [if_pos hp]
    have : ¬ Hit p (lo + j) := fun h => by have := h.1; omega
    simp [this]
  rw [if_neg hp]
  dsimp only
  have hp2 : 2 ≤ p := by omega
  have hlo := (le_firstMul (show 1 ≤ p by omega) lo).1
  by_cases hjW : W ≤ j
  · split_ifs
    · simp [hmask j hjW]
    · rw [testBit_xor_and]; simp [hmask j hjW]
  have hjW' : j < W := by omega
  by_cases hs : lo + W ≤ firstMul lo p
  · rw [if_pos hs]
    have : ¬ Hit p (lo + j) := by
      rw [hit_iff hp2]
      intro h
      omega
    simp [this]
  rw [if_neg hs]
  have hceil := le_ceil_mul (show 1 ≤ p by omega) (W - (firstMul lo p - lo))
  rw [testBit_xor_and, Nat.testBit_shiftLeft, testBit_pattern (by omega)]
  have key : (j ≥ firstMul lo p - lo ∧
      (j - (firstMul lo p - lo) < p * ((W - (firstMul lo p - lo) + p - 1) / p) ∧
        p ∣ j - (firstMul lo p - lo))) ↔ Hit p (lo + j) := by
    rw [hit_iff hp2, Nat.mul_comm p]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by omega, h3⟩
  rw [← Bool.decide_and, decide_eq_decide.mpr key]

theorem testBit_crossAll {lo W : ℕ} (ps : List ℕ) :
    ∀ mask, (∀ j, W ≤ j → mask.testBit j = false) → ∀ j,
      (crossAll lo W mask ps).testBit j =
        (mask.testBit j && decide (∀ p ∈ ps, ¬ Hit p (lo + j))) := by
  induction ps with
  | nil => intro mask _ j; simp [crossAll]
  | cons p ps ih =>
    intro mask hmask j
    simp only [crossAll, force_eq]
    have hc : ∀ j, W ≤ j → (cross lo W mask p).testBit j = false := by
      intro j hj; rw [testBit_cross hmask, hmask j hj]; rfl
    rw [ih _ hc j, testBit_cross hmask]
    by_cases h : Hit p (lo + j)
    · simp [h]
    · simp [h]

theorem testBit_crossAll_init (lo W : ℕ) (ps : List ℕ) (j : ℕ) :
    (crossAll lo W (2 ^ W - 1) ps).testBit j =
      decide (j < W ∧ ∀ p ∈ ps, ¬ Hit p (lo + j)) := by
  rw [testBit_crossAll ps _ (fun j hj => by simp; omega), Nat.testBit_two_pow_sub_one]
  by_cases h : j < W <;> simp [h]

/-! ### Reading the bits -/

/-- Every element of `acc` lies above every number `base + i` for a set bit `i` of `m`. -/
def Above (m base : ℕ) (acc : List ℕ) : Prop :=
  ∀ y ∈ acc, ∀ i, m.testBit i = true → base + i < y

/-- What `pop` and `extract` produce: the numbers `base + i` for the set bits `i` of `m`, in
increasing order, in front of `acc`. -/
def Reads (m base : ℕ) (acc L : List ℕ) : Prop :=
  (∀ x, x ∈ L ↔ x ∈ acc ∨ ∃ i, m.testBit i = true ∧ x = base + i) ∧ L.Pairwise (· < ·)

theorem reads_zero (base : ℕ) {acc : List ℕ} (hacc : acc.Pairwise (· < ·)) :
    Reads 0 base acc acc := ⟨fun x => by simp, hacc⟩

theorem pop_reads (f : ℕ) : ∀ m base acc, m < 2 ^ f → acc.Pairwise (· < ·) →
    Above m base acc → Reads m base acc (pop f m base acc) := by
  induction f with
  | zero =>
    intro m base acc hm hacc _
    have : m = 0 := by simpa using hm
    subst this
    exact reads_zero base hacc
  | succ f ih =>
    intro m base acc hm hacc habove
    rw [pop_succ]
    dsimp only
    cases hm0 : Nat.beq m 0
    · have hm0' : m ≠ 0 := Nat.ne_of_beq_eq_false hm0
      simp only [cond_false]
      -- the shift `t`
      generalize ht : cond (Nat.beq (m % 2 ^ guess m) 0) (guess m) 0 = t
      have hz : ∀ i, i < t → m.testBit i = false := by
        intro i hi
        cases hg : Nat.beq (m % 2 ^ guess m) 0
        · rw [hg] at ht; simp only [cond_false] at ht; omega
        · rw [hg] at ht; simp only [cond_true] at ht
          have h0 := Nat.eq_of_beq_eq_true hg
          have := Nat.testBit_mod_two_pow m (guess m) i
          rw [h0, Nat.zero_testBit] at this
          subst ht
          simpa [hi] using this.symm
      have hbit : ∀ i, (m >>> t >>> 1).testBit i = m.testBit (t + 1 + i) := by
        intro i; rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]; congr 1; omega
      have hlt : m >>> t >>> 1 < 2 ^ f := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_one]
        have : m / 2 ^ t / 2 ≤ m / 2 :=
          Nat.div_le_div_right (Nat.div_le_self _ _)
        have : m / 2 < 2 ^ f := by
          rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hm; exact hm
        omega
      have hab : Above (m >>> t >>> 1) (base + t + 1) acc := by
        intro y hy i hi
        rw [hbit] at hi
        have := habove y hy _ hi
        omega
      obtain ⟨hmem, hsort⟩ := ih _ _ acc hlt hacc hab
      have hbt : (Nat.beq (m >>> t % 2) 1) = m.testBit t := by
        have := Nat.testBit_zero (m >>> t)
        rw [Nat.testBit_shiftRight, Nat.add_zero] at this
        rw [this]
        cases h : Nat.beq (m >>> t % 2) 1
        · have := Nat.ne_of_beq_eq_false h; simp [this]
        · have := Nat.eq_of_beq_eq_true h; simp [this]
      rw [hbt]
      -- membership in the rest
      have hrest : ∀ x, x ∈ pop f (m >>> t >>> 1) (base + t + 1) acc ↔
          x ∈ acc ∨ ∃ i, m.testBit i = true ∧ t < i ∧ x = base + i := by
        intro x
        rw [hmem x]
        constructor
        · rintro (h | ⟨i, hi, rfl⟩)
          · exact Or.inl h
          · rw [hbit] at hi
            exact Or.inr ⟨t + 1 + i, hi, by omega, by omega⟩
        · rintro (h | ⟨i, hi, hti, rfl⟩)
          · exact Or.inl h
          · refine Or.inr ⟨i - (t + 1), ?_, by omega⟩
            rw [hbit]; convert hi using 2; omega
      have hall : ∀ x, (x ∈ acc ∨ ∃ i, m.testBit i = true ∧ x = base + i) ↔
          (m.testBit t = true ∧ x = base + t) ∨
            (x ∈ acc ∨ ∃ i, m.testBit i = true ∧ t < i ∧ x = base + i) := by
        intro x
        constructor
        · rintro (h | ⟨i, hi, rfl⟩)
          · exact Or.inr (Or.inl h)
          · rcases lt_trichotomy i t with h | h | h
            · rw [hz i h] at hi; exact absurd hi (by simp)
            · subst h; exact Or.inl ⟨hi, rfl⟩
            · exact Or.inr (Or.inr ⟨i, hi, h, rfl⟩)
        · rintro (⟨hi, rfl⟩ | h | ⟨i, hi, -, rfl⟩)
          · exact Or.inr ⟨t, hi, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨i, hi, rfl⟩
      cases htb : m.testBit t
      · refine ⟨fun x => ?_, hsort⟩
        rw [cond_false, hrest, hall]
        simp [htb]
      · refine ⟨fun x => ?_, ?_⟩
        · rw [cond_true, List.mem_cons, hrest, hall, htb]
          simp only [true_and]
        · rw [cond_true]
          refine List.Pairwise.cons (fun y hy => ?_) hsort
          rcases (hrest y).mp hy with h | ⟨i, -, hti, rfl⟩
          · exact habove y h t htb
          · omega
    · have : m = 0 := Nat.eq_of_beq_eq_true hm0
      subst this
      exact reads_zero base hacc

theorem extract_reads (d : ℕ) : ∀ m base acc, m < 2 ^ 2 ^ (d + 8) → acc.Pairwise (· < ·) →
    Above m base acc → Reads m base acc (extract d m base acc) := by
  induction d with
  | zero =>
    intro m base acc hm hacc habove
    exact pop_reads 256 m base acc (by simpa using hm) hacc habove
  | succ d ih =>
    intro m base acc hm hacc habove
    rw [extract_succ]
    dsimp only
    cases hm0 : Nat.beq m 0
    · simp only [cond_false]
      generalize hh : 2 ^ (d + 8) = h
      have hbb : ∀ i, (m >>> h).testBit i = m.testBit (h + i) := fun i => Nat.testBit_shiftRight _
      have hba : ∀ i, (m % 2 ^ h).testBit i = (decide (i < h) && m.testBit i) :=
        fun i => Nat.testBit_mod_two_pow _ _ _
      have hb : m >>> h < 2 ^ 2 ^ (d + 8) := by
        rw [hh, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
        convert hm using 2
        rw [← hh, ← two_mul, ← pow_succ']
      have ha : m % 2 ^ h < 2 ^ 2 ^ (d + 8) := hh ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
      have habb : Above (m >>> h) (base + h) acc := by
        intro y hy i hi
        rw [hbb] at hi
        have := habove y hy _ hi
        omega
      obtain ⟨hmem2, hsort2⟩ := ih _ _ acc hb hacc habb
      have haba : Above (m % 2 ^ h) base (extract d (m >>> h) (base + h) acc) := by
        intro y hy i hi
        rw [hba] at hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        rcases (hmem2 y).mp hy with h1 | ⟨i', -, rfl⟩
        · exact habove y h1 i hi.2
        · omega
      obtain ⟨hmem1, hsort1⟩ := ih _ _ _ ha hsort2 haba
      refine ⟨fun x => ?_, hsort1⟩
      rw [hmem1, hmem2]
      constructor
      · rintro ((h1 | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
        · exact Or.inl h1
        · rw [hbb] at hi; exact Or.inr ⟨h + i, hi, by omega⟩
        · rw [hba] at hi
          simp only [Bool.and_eq_true] at hi
          exact Or.inr ⟨i, hi.2, rfl⟩
      · rintro (h1 | ⟨i, hi, rfl⟩)
        · exact Or.inl (Or.inl h1)
        · by_cases hih : i < h
          · refine Or.inr ⟨i, ?_, rfl⟩
            rw [hba]; simp [hih, hi]
          · refine Or.inl (Or.inr ⟨i - h, ?_, by omega⟩)
            rw [hbb]; convert hi using 2; omega
    · have : m = 0 := Nat.eq_of_beq_eq_true hm0
      subst this
      exact reads_zero base hacc

/-! ### Segments and the sieve -/

theorem segment_reads (lo W : ℕ) (ps acc : List ℕ) (hacc : acc.Pairwise (· < ·))
    (habove : ∀ y ∈ acc, lo + W ≤ y) :
    (∀ x, x ∈ segment lo W ps acc ↔
      x ∈ acc ∨ (lo ≤ x ∧ x < lo + W ∧ ∀ p ∈ ps, ¬ Hit p x)) ∧
    (segment lo W ps acc).Pairwise (· < ·) := by
  have hbits := testBit_crossAll_init lo W ps
  have hlt : crossAll lo W (2 ^ W - 1) ps < 2 ^ 2 ^ (Nat.log2 W + 1 - 8 + 8) := by
    have h1 : crossAll lo W (2 ^ W - 1) ps < 2 ^ W :=
      Nat.lt_pow_two_of_testBit _ (fun i hi => by rw [hbits]; simp; omega)
    have h2 : W < 2 ^ (Nat.log2 W + 1 - 8 + 8) :=
      Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact h1.trans (Nat.pow_lt_pow_right (by norm_num) h2)
  have hab : Above (crossAll lo W (2 ^ W - 1) ps) lo acc := by
    intro y hy i hi
    rw [hbits] at hi
    simp only [decide_eq_true_eq] at hi
    have := habove y hy
    omega
  obtain ⟨hmem, hsort⟩ := extract_reads _ _ lo acc hlt hacc hab
  refine ⟨fun x => ?_, hsort⟩
  unfold segment
  rw [hmem]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact Or.inl h
    · rw [hbits] at hi
      simp only [decide_eq_true_eq] at hi
      exact Or.inr ⟨by omega, by omega, hi.2⟩
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · refine Or.inr ⟨x - lo, ?_, by omega⟩
      rw [hbits]
      simp only [decide_eq_true_eq]
      exact ⟨by omega, by rwa [Nat.add_sub_cancel' h1]⟩

theorem sieve_spec (W : ℕ) (ps : List ℕ) (n : ℕ) : ∀ lo,
    (∀ x, x ∈ sieve lo W ps n ↔ lo ≤ x ∧ x < lo + n * W ∧ ∀ p ∈ ps, ¬ Hit p x) ∧
    (sieve lo W ps n).Pairwise (· < ·) := by
  induction n with
  | zero =>
    intro lo
    simp only [sieve, List.not_mem_nil, false_iff, Nat.zero_mul, Nat.add_zero,
      List.Pairwise.nil, and_true]
    intro x ⟨h1, h2, _⟩
    omega
  | succ n ih =>
    intro lo
    obtain ⟨hmem, hsort⟩ := ih (lo + W)
    have habove : ∀ y ∈ sieve (lo + W) W ps n, lo + W ≤ y := fun y hy => ((hmem y).mp hy).1
    obtain ⟨hmem', hsort'⟩ := segment_reads lo W ps _ hsort habove
    refine ⟨fun x => ?_, hsort'⟩
    simp only [sieve]
    rw [hmem', hmem]
    rw [Nat.succ_mul]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨by omega, by omega, h3⟩
      · exact ⟨h1, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases h : x < lo + W
      · exact Or.inr ⟨h1, h, h3⟩
      · exact Or.inl ⟨by omega, by omega, h3⟩

/-- Membership in the sieve, with no hypothesis. -/
theorem mem_sieve {lo W : ℕ} {ps : List ℕ} {n x : ℕ} :
    x ∈ sieve lo W ps n ↔ lo ≤ x ∧ x < lo + n * W ∧ ∀ p ∈ ps, ¬ Hit p x :=
  (sieve_spec W ps n lo).1 x

/-- The output of the sieve is strictly increasing. -/
theorem sieve_sorted (lo W : ℕ) (ps : List ℕ) (n : ℕ) : (sieve lo W ps n).Pairwise (· < ·) :=
  (sieve_spec W ps n lo).2

/-- The elements of the sieve lie in the range. -/
theorem mem_sieve_bounds {lo W : ℕ} {ps : List ℕ} {n x : ℕ} (h : x ∈ sieve lo W ps n) :
    lo ≤ x ∧ x < lo + n * W :=
  ⟨(mem_sieve.mp h).1, (mem_sieve.mp h).2.1⟩

theorem not_hit_of_prime {p x : ℕ} (hx : x.Prime) : ¬ Hit p x := by
  rintro ⟨h2, hpp, hd⟩
  rcases (Nat.dvd_prime hx).mp hd with rfl | rfl
  · omega
  · have := hx.two_le
    nlinarith

/-- **Soundness.** Every prime of the range is in the output, whatever the sieving list. -/
theorem prime_mem_sieve {lo W : ℕ} {ps : List ℕ} {n x : ℕ} (hx : x.Prime) (h1 : lo ≤ x)
    (h2 : x < lo + n * W) : x ∈ sieve lo W ps n :=
  mem_sieve.mpr ⟨h1, h2, fun _ _ => not_hit_of_prime hx⟩

/-- **Exactness.** If `2 ≤ lo` and the sieving list contains every prime `p` with
`p * p < lo + n * W`, the output is exactly the set of primes of the range. -/
theorem mem_sieve_iff_prime {lo W : ℕ} {ps : List ℕ} {n : ℕ} (hlo : 2 ≤ lo)
    (hps : ∀ p, p.Prime → p * p < lo + n * W → p ∈ ps) {x : ℕ} :
    x ∈ sieve lo W ps n ↔ lo ≤ x ∧ x < lo + n * W ∧ x.Prime := by
  rw [mem_sieve]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    by_contra hx
    have hpos : 0 < x := by omega
    have hmf := Nat.minFac_sq_le_self hpos hx
    have hprime : (Nat.minFac x).Prime := Nat.minFac_prime (by omega)
    rw [sq] at hmf
    exact h3 _ (hps _ hprime (by omega)) ⟨hprime.two_le, hmf, Nat.minFac_dvd x⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun _ _ => not_hit_of_prime h3⟩

/-! ### Exact lists of primes and `Nat.nth` -/

/-- A strictly increasing list whose members are exactly the primes below `B` lists the primes
`Nat.nth Nat.Prime 0, 1, 2, …` in order. -/
theorem getElem_eq_nth_prime {L : List ℕ} {B : ℕ} (hsort : L.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ L ↔ x.Prime ∧ x < B) (k : ℕ) (hk : k < L.length) :
    L[k] = Nat.nth Nat.Prime k := by
  have hprime : (L[k]).Prime := ((hmem _).mp (List.getElem_mem hk)).1
  have hcount : Nat.count Nat.Prime L[k] = k := by
    rw [Nat.count_eq_card_filter_range]
    have hnodup : (L.take k).Nodup := (hsort.sublist (List.take_sublist _ _)).nodup
    have : Finset.filter Nat.Prime (Finset.range L[k]) = (L.take k).toFinset := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      rw [List.mem_take_iff_getElem]
      constructor
      · rintro ⟨hy, hyp⟩
        have hyL : y ∈ L := (hmem y).mpr ⟨hyp, by
          have := ((hmem _).mp (List.getElem_mem hk)).2; omega⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hyL
        refine ⟨i, ?_, rfl⟩
        rw [Nat.lt_min]
        refine ⟨?_, hi⟩
        by_contra hik
        rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hik) with h | h
        · have := List.pairwise_iff_getElem.mp hsort k i hk hi h
          omega
        · subst h; omega
      · rintro ⟨i, hi, rfl⟩
        rw [Nat.lt_min] at hi
        refine ⟨List.pairwise_iff_getElem.mp hsort i k hi.2 hk hi.1, ?_⟩
        exact ((hmem _).mp (List.getElem_mem hi.2)).1
    rw [this, List.toFinset_card_of_nodup hnodup, List.length_take]
    omega
  conv_lhs => rw [← Nat.nth_count hprime, hcount]

/-! ### Certificates -/

/-- The primes below `6000`, sieved by every number below `78` (`78² > 6000`). -/
def smallPrimes : List ℕ := sieve 2 5998 (List.range 78) 1

theorem mem_smallPrimes {x : ℕ} : x ∈ smallPrimes ↔ x.Prime ∧ x < 6000 := by
  unfold smallPrimes
  rw [mem_sieve_iff_prime (le_refl 2)]
  · constructor
    · rintro ⟨-, h2, h3⟩; exact ⟨h3, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.two_le, by omega, h1⟩
  · intro p _ hpp
    rw [List.mem_range]
    by_contra h
    have : 78 ≤ p := by omega
    nlinarith

theorem smallPrimes_sorted : smallPrimes.Pairwise (· < ·) := sieve_sorted _ _ _ _

/-- `smallPrimes` contains every prime `p` with `p² < 6000² = 3.6 · 10^7`. -/
theorem prime_mem_smallPrimes {p : ℕ} (hp : p.Prime) (h : p * p < 36000000) :
    p ∈ smallPrimes := by
  refine mem_smallPrimes.mpr ⟨hp, ?_⟩
  by_contra h'
  have : 6000 ≤ p := by omega
  nlinarith

/-- Sieving by `smallPrimes` is exact on every range inside `[2, 3.6 · 10^7)`, in particular up
to `2^25`. -/
theorem mem_sieve_smallPrimes_iff {lo W n x : ℕ} (hlo : 2 ≤ lo) (hhi : lo + n * W ≤ 36000000) :
    x ∈ sieve lo W smallPrimes n ↔ lo ≤ x ∧ x < lo + n * W ∧ x.Prime :=
  mem_sieve_iff_prime hlo (fun _ hp _ => prime_mem_smallPrimes hp (by omega))

/-- The primes up to `22307`, sieved by every number below `150` (`150² > 22307`). -/
def primes2500 : List ℕ := sieve 2 22306 (List.range 150) 1

theorem mem_primes2500 {x : ℕ} : x ∈ primes2500 ↔ x.Prime ∧ x < 22308 := by
  unfold primes2500
  rw [mem_sieve_iff_prime (le_refl 2)]
  · constructor
    · rintro ⟨-, h2, h3⟩; exact ⟨h3, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.two_le, by omega, h1⟩
  · intro p _ hpp
    rw [List.mem_range]
    by_contra h
    have : 150 ≤ p := by omega
    nlinarith

theorem primes2500_sorted : primes2500.Pairwise (· < ·) := sieve_sorted _ _ _ _

/-- Checked by the kernel. -/
theorem primes2500_length : primes2500.length = 2500 := by decide +kernel

/-- Checked by the kernel. -/
theorem primes2500_last :
    primes2500[2499]'(by rw [primes2500_length]; norm_num) = 22307 := by decide +kernel

/-- `primes2500[k]` is the `k`-th prime (from `0`), i.e. `PS[k + 1]` of `verify_general.py`. -/
theorem primes2500_eq_nth (k : ℕ) (hk : k < 2500) :
    primes2500[k]'(by rw [primes2500_length]; exact hk) = Nat.nth Nat.Prime k :=
  getElem_eq_nth_prime primes2500_sorted (fun _ => mem_primes2500) k _

/-- The `2500`-th prime is `22307` (`PS[2500]` of `verify_general.py`). -/
theorem nth_prime_2499 : Nat.nth Nat.Prime 2499 = 22307 := by
  rw [← primes2500_eq_nth 2499 (by norm_num), primes2500_last]

/-- A sample at the top of the range: the primes in `[2^25 - 2^16, 2^25)`, sieved by
`smallPrimes` in one segment of width `2^16`; `3732` of them (checked by the kernel). -/
theorem sieve_top_length : (sieve (2 ^ 25 - 2 ^ 16) (2 ^ 16) smallPrimes 1).length = 3732 := by
  decide +kernel

end Sieve

end NDCS
