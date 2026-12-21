/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 8: continuation past the finite optimization, and the third moment up to `2^25`

This file formalizes the continuation of Section 8 ("Continuation past the finite optimization"): the
stages `N < k ≤ J` with `t = D_q = q - 1`, computed backwards by `kernel()` in
`verification/experiments/verify_general.py`. It also formalizes the third-moment bound that replaces
Dusart's estimate beyond `J`. Up to `2^25` the bound uses the exact primes. Beyond `2^25` it uses
`NDCS.tail_beyond`.

## The cost (real side)

* `EY q T G`: the expectation of `G(Y_q)` for the paper's law (`a = 2/q`, `x = 1/q`, `piY` of
  `NDCS/Dyadic.lean`, truncated at `T`). `EY_parts`: summation by parts,
  `E G(Y) = G 0 + ∑_r Pr(Y ≥ r+1)(G(r+1) - G r)`. `EY_two_le`: `E 2^Y ≤ 1 + (2/q)(1 + q²/((q-1)(q²-2)))`.
* `cost T l x`: the backward cost `F_k(x) = φ_q(x) + E F_{k+1}(x 2^{Y_q})` of the paper over a list of
  stages `l` (first stage first), with `φ_q(x) = (2x - (q-1))₊ / (q-1)` and zero terminal cost. Thus
  `cost T l x = ∑_k E φ_{q_k}(x 2^{∑_{s<k} Y_{q_s}})`. The law at `q` is truncated at `T q`. All
  statements hold for every truncation, which is what the dyadic comparison of `NDCS/Dyadic.lean`
  produces. The numbers in `l` only need `q ≥ 2` (the primes of the certificate satisfy this).
* `cost_convex`, `cost_mono`, `cost_nonneg`: the cost is convex (below its chords), nondecreasing and
  nonnegative.

## Part 1: the backward kernel program and its soundness

* `kgo`, `kstep`, `krun`: the program `kernel()` over `ℕ`, with every value forced as in
  `NDCS.CertStep`. A table is a list `f_0, …, f_R` (`R = 24` in the certificate). At the top
  `g_R = ⌈2^{R+1} W/P⌉ + ⌈f_R mass1/W⌉` is the paper's proportional bound. Below it,
  `g_j = ⌈(2^{j+1} - P)₊ W / P⌉ + f_j + ⌈2(c(f_{j+1} - f_j) + d)/(qc)⌉`, with `c = 2(q-1)` and the
  geometric difference sum `d` of the paper (`f_R q²/(q²-2)` at `j = R - 1`, then one backward step
  at a time). `krun W qs f = foldr kstep f qs` processes the last stage first, as the Python loop
  `for k in range(J, N, -1)` does. `krun_append` splits a run into chunks for the kernel.
* `KInv W T qs R f` is the invariant: `W · F_{qs}(2^j) ≤ f_j` for `j ≤ R`, and
  `W · F_{qs}(x) ≤ f_R x / 2^R` for every `x ≥ 0` (the proportional bound above `j = R`).
  `KInv.all` gives `W · F(2^i) ≤ tval f R i` for every `i`, where `tval` is `value(i)` of
  `tail_value`.
* `KInv.zero`, `kstep_inv`, `krun_inv`, `krun_zero_inv`: **soundness of the kernel**, for any list of
  stages `q ≥ 2` and any scale `W > 0`. The proof bounds the next table by `tval` (`row_expect`) and
  uses summation by parts. Natural subtraction `f_{j+1} - f_j` only increases the bound, because its
  coefficient is nonnegative (`kgo_spec`).
* `tailValue`, `tailValue_sound`: `tail_value(h, j, f)` of the Python code, the chord of the convex
  cost between `2^a` and `2^{a+1}` (`a = j + ⌊log₂ h⌋`) through the upper endpoints. For `h ≥ 1`,
  `W · F(h 2^j) ≤ tailValue f R h j`.

## Part 2: the third moment past the kernel

* `E8 T q = E 8^{Y_q}`, `mom T l = ∏ E 8^{Y_q}`, and `Kc T l = ∑_k 32/(27(q_k-1)^3) ∏_{s<k} E 8^{Y_{q_s}}`.
  `cost_le_cube`: `F_l(x) ≤ K(l) x³` for `x ≥ 0`. It uses `NDCS.pos_div_le_cube`, which gives
  `max φ_q(x)/x³ = 32/(27(q-1)³)`. `cost_append_le`: `F_{l₁ ++ l₂}(x) ≤ F_{l₁}(x) + K(l₂) x³ mom(l₁)`.
  `Kc_append`, `mom_append` are the matching identities.
* `mass3`, `momRun`, `tailRun`: the integer programs. `momRun` updates `m ← ⌈m · mass3/W⌉`, which is
  `mass(q,q-1,q-1)[3]` of the Python code. `tailRun` also adds `⌈32 m/(27(q-1)^3)⌉` before each
  update. `E8_le_mass3` is `NDCS.piY_moment_le` with `a = 2/q`, `x = 1/q`, for `q ≥ 3`.
  `momRun_sound`, `tailRun_sound` give the soundness: from `W M ≤ m` they yield `W M mom(l) ≤ m'` and
  `s + W M K(l) ≤ s'`.
* **Monotonicity (extra entries only increase the bound).** `cost_sublist`, `mom_sublist` and
  `Kc_sublist` hold for `l₁` a sublist of `l₂`. So the programs may be run on any list that contains
  all primes of the range in increasing order, for example a sieve output with extra entries. The
  entries must still be at least `3`.
* `Kc_beyond`: for a strictly increasing list of primes beyond `2^25`, `K ≤ 1349/10^18`. This
  combines `NDCS.tail_beyond` with `E 8^{Y_q} ≤ 1 + 15/q` and the growth factor (`growth_step`).
* `continuation_tail`: **the assembly.** Take the kernel stages `l₁`, a list `l₂ ⊇ l₂'` covering the
  true stages from `p_J` to `2^25`, and primes `l₃` beyond `2^25`. Take an input law (weights `w` on
  values `x ≥ 0`, in the certificate `x = h 2^{J'}`) with `∑ w x³ ≤ h³ M₀`, and `W M₀ ≤ m₀`. Then
  `W E F_{l₁ ++ l₂' ++ l₃}(x) ≤ W E F_{l₁}(x) + h³ (s + m · 1349/10^18)`, where
  `(m, s) = tailRun W l₂ (momRun W l₁ m₀) 0`.

## How this is used downstream

The final glue runs `krun` on `l₁ = [p_{N+1}, …, p_J]` from `List.replicate 25 0`, in chunks via
`krun_append`, and bounds `W E F_{l₁}(h 2^{J'})` by `∑_j u_j tailValue f 24 h j` (`tailValue_sound`,
with `u` the masses of `NDCS.CertStep`). It runs `momRun` on `l₁` from the certificate's `m3` at `N`,
and `tailRun` on the certified prime list up to `2^25`. `continuation_tail` then replaces the term
`h³ M₃(J)/(1000 J²)` of the paper. The truncation of the masses at `L₀` is handled separately (see
`NDCS.CertStep`).

## Comparison with the paper's tail constant

Numerically (Python, floating point): the primes in `(p_J, 2^25]` number `1 863 689`, with
`K ≈ 8.63 · 10^{-15}` and `mom ≈ 8.867`. The new tail constant per unit `h³ M₃(J)` is
`K + mom · 1.349 · 10^{-15} ≈ 2.06 · 10^{-14}`. The paper's is `1/(1000 J²) = 2.5 · 10^{-14}`, so the
ratio is about `0.82`.

## Kernel evaluation

The examples at the end evaluate short prefixes with `decide +kernel` and compare them with the
Python values: `kernel()` for the last 1 and 3 stages before `J`, `tailRun` on five primes after
`p_J`, and one `tailValue`.
-/
import NDCS.CertStep
import NDCS.Stage
import NDCS.TailAssembly

namespace NDCS

namespace Continuation

open Finset CertStep

/-! ## The law of `Y_q` at a continuation stage -/

/-- Expectation of `G(Y_q)` for the paper's dominating variable at a stage `q` with
`t = D_q = q - 1`, i.e. `a = 2/q`, `x = 1/q` (law `piY` of `NDCS/Dyadic.lean`, truncated at `T`). -/
noncomputable def EY (q T : ℕ) (G : ℕ → ℝ) : ℝ :=
  ∑ y ∈ range (T + 1), piY (2 / (q : ℝ)) (1 / (q : ℝ)) T y * G y

section law

variable {q : ℕ} (hq : 2 ≤ q)

include hq in
theorem two_le_q : (2 : ℝ) ≤ q := by exact_mod_cast hq

include hq in
theorem a_le_one : 2 / (q : ℝ) ≤ 1 := by
  have := two_le_q hq
  rw [div_le_one (by linarith)]; exact this

include hq in
theorem x_le_half : 1 / (q : ℝ) ≤ 1 / 2 :=
  one_div_le_one_div_of_le (by norm_num) (two_le_q hq)

include hq in
theorem piq_nonneg (T y : ℕ) : 0 ≤ piY (2 / (q : ℝ)) (1 / (q : ℝ)) T y := by
  have := two_le_q hq
  exact piY_nonneg _ _ (by positivity) (a_le_one hq) (by positivity) (x_le_half hq) T y

include hq in
theorem EY_mono (T : ℕ) {G G' : ℕ → ℝ} (h : ∀ y ≤ T, G y ≤ G' y) : EY q T G ≤ EY q T G' :=
  sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_left (h y (by rw [mem_range] at hy; omega)) (piq_nonneg hq T y)

include hq in
theorem EY_nonneg (T : ℕ) {G : ℕ → ℝ} (h : ∀ y ≤ T, 0 ≤ G y) : 0 ≤ EY q T G :=
  sum_nonneg fun y hy => mul_nonneg (piq_nonneg hq T y) (h y (by rw [mem_range] at hy; omega))

end law

theorem EY_const (q T : ℕ) (c : ℝ) : EY q T (fun _ => c) = c := by
  unfold EY; rw [← sum_mul, piY_sum, one_mul]

theorem EY_add (q T : ℕ) (G G' : ℕ → ℝ) :
    EY q T (fun y => G y + G' y) = EY q T G + EY q T G' := by
  unfold EY; rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring

theorem EY_smul (q T : ℕ) (c : ℝ) (G : ℕ → ℝ) : EY q T (fun y => c * G y) = c * EY q T G := by
  unfold EY; rw [mul_sum]; exact sum_congr rfl fun y _ => by ring

/-- **Summation by parts**: `E G(Y) = G 0 + ∑_{r<T} Pr(Y ≥ r+1) (G(r+1) - G r)`. -/
theorem EY_parts (q T : ℕ) (G : ℕ → ℝ) :
    EY q T G = G 0 + ∑ r ∈ range T, uY (2 / (q : ℝ)) (1 / (q : ℝ)) (r + 1) * (G (r + 1) - G r) := by
  have hG : ∀ y ∈ range (T + 1),
      G y = G 0 + ∑ r ∈ range T, (G (r + 1) - G r) * (if r < y then 1 else 0) := by
    intro y hy
    have hyT : y ≤ T := by rw [mem_range] at hy; omega
    have : ∑ r ∈ range T, (G (r + 1) - G r) * (if r < y then (1 : ℝ) else 0)
        = ∑ r ∈ range y, (G (r + 1) - G r) := by
      rw [← sum_range_add_sum_Ico _ hyT]
      have h0 : ∑ r ∈ Ico y T, (G (r + 1) - G r) * (if r < y then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero (fun r hr => by rw [mem_Ico] at hr; simp [not_lt.mpr hr.1])
      rw [h0, add_zero]
      exact sum_congr rfl (fun r hr => by rw [mem_range] at hr; simp [hr])
    rw [this, sum_range_sub (fun r => G r)]; ring
  unfold EY
  rw [sum_congr rfl (fun y hy => by rw [hG y hy])]
  simp only [mul_add, sum_add_distrib, mul_sum]
  rw [← sum_mul, piY_sum, one_mul, sum_comm]
  congr 1
  apply sum_congr rfl
  intro r hr
  rw [← piY_tail _ _ T r (mem_range.mp hr), sum_mul]
  exact sum_congr rfl fun y _ => by ring

/-- The first moment of `2^Y`: `∑_{r<T} Pr(Y ≥ r+1) 2^r ≤ a (1 + x / ((1-x)(1-2x²)))`. -/
theorem two_moment_aux (a x : ℝ) (ha : 0 ≤ a) (hx0 : 0 < x) (hx1 : x < 1) (hx2 : 2 * x ^ 2 < 1)
    (T : ℕ) :
    ∑ r ∈ range T, uY a x (r + 1) * ((2 : ℝ) ^ (r + 1) - 2 ^ r)
      ≤ a * (1 + x / ((1 - x) * (1 - 2 * x ^ 2))) := by
  have h1x : 0 < 1 - x := by linarith
  have h2 : 0 < 1 - 2 * x ^ 2 := by linarith
  rcases T with _ | T
  · simp only [range_zero, sum_empty]; positivity
  rw [sum_range_succ']
  have hterm : ∀ r, uY a x (r + 1 + 1) * ((2 : ℝ) ^ (r + 1 + 1) - 2 ^ (r + 1))
      = a * x / (1 - x) * (2 * x ^ 2) ^ r := by
    intro r
    simp only [uY]
    field_simp
    ring
  rw [sum_congr rfl (fun r _ => hterm r), ← mul_sum]
  have hg : ∑ i ∈ range T, (2 * x ^ 2) ^ i ≤ 1 / (1 - 2 * x ^ 2) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := T) (by positivity) hx2
    rw [← range_eq_Ico, pow_zero] at this
    exact this
  have hc : 0 ≤ a * x / (1 - x) := by positivity
  have huY1 : uY a x (0 + 1) = a := rfl
  rw [huY1]
  calc a * x / (1 - x) * ∑ i ∈ range T, (2 * x ^ 2) ^ i + a * ((2 : ℝ) ^ (0 + 1) - 2 ^ 0)
      ≤ a * x / (1 - x) * (1 / (1 - 2 * x ^ 2)) + a := by
        have := mul_le_mul_of_nonneg_left hg hc
        have e : a * ((2 : ℝ) ^ (0 + 1) - 2 ^ 0) = a := by norm_num
        rw [e]
        linarith
    _ = a * (1 + x / ((1 - x) * (1 - 2 * x ^ 2))) := by
        field_simp
        ring

/-- `E 2^{Y_q} ≤ 1 + (2/q)(1 + q² / ((q-1)(q²-2)))`. -/
theorem EY_two_le {q : ℕ} (hq : 2 ≤ q) (T : ℕ) :
    EY q T (fun y => (2 : ℝ) ^ y)
      ≤ 1 + 2 / (q : ℝ) * (1 + (q : ℝ) * q / (((q : ℝ) - 1) * ((q : ℝ) * q - 2))) := by
  have hq2 := two_le_q hq
  rw [EY_parts]
  simp only [pow_zero]
  have hx0 : (0 : ℝ) < 1 / q := by positivity
  have hx1 : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hx2 : 2 * (1 / (q : ℝ)) ^ 2 < 1 := by
    rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]; nlinarith
  have h := two_moment_aux (2 / (q : ℝ)) (1 / q) (by positivity) hx0 hx1 hx2 T
  have e : 1 / (q : ℝ) / ((1 - 1 / q) * (1 - 2 * (1 / q) ^ 2))
      = (q : ℝ) * q / (((q : ℝ) - 1) * ((q : ℝ) * q - 2)) := by
    have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (q : ℝ) * q - 2 ≠ 0 := by nlinarith
    have h3 : (q : ℝ) ≠ 0 := by linarith
    field_simp
  rw [e] at h
  linarith

/-! ## The cost of the continuation -/

/-- The cost function of the continuation, `φ_q(x) = (2x - (q-1))₊ / (q-1)` (`t = D_q = q - 1`). -/
noncomputable def phiq (q : ℕ) (x : ℝ) : ℝ := phi ((q : ℝ) - 1) ((q : ℝ) - 1) x

theorem phiq_eq (q : ℕ) (x : ℝ) : phiq q x = pos (2 * x - ((q : ℝ) - 1)) / ((q : ℝ) - 1) := by
  unfold phiq phi; congr 1; ring

/-- **The backward cost** `F(x) = φ_q(x) + E F'(x 2^{Y_q})` of the paper, over a list of stages
(`q` first, the later stages after it), with the law of `Y_q` truncated at `T q`. With the empty
terminal cost, `cost T qs x = ∑_k E φ_{q_k}(x 2^{∑_{s<k} Y_{q_s}})`. -/
noncomputable def cost (T : ℕ → ℕ) : List ℕ → ℝ → ℝ
  | [], _ => 0
  | q :: qs, x => phiq q x + EY q (T q) (fun y => cost T qs (x * 2 ^ y))

/-- All stages are at least `2`. -/
def Stages (l : List ℕ) : Prop := ∀ q ∈ l, 2 ≤ q

theorem phiq_nonneg {q : ℕ} (hq : 2 ≤ q) (x : ℝ) : 0 ≤ phiq q x := by
  have := two_le_q hq
  rw [phiq_eq]; exact div_nonneg (pos_nonneg _) (by linarith)

theorem phiq_mono {q : ℕ} (hq : 2 ≤ q) {x x' : ℝ} (h : x ≤ x') : phiq q x ≤ phiq q x' := by
  have := two_le_q hq
  rw [phiq_eq, phiq_eq]
  exact div_le_div_of_nonneg_right (max_le_max (by linarith) le_rfl) (by linarith)

theorem phiq_le_lin {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 ≤ x) : phiq q x ≤ 2 * x / ((q : ℝ) - 1) := by
  have := two_le_q hq
  rw [phiq_eq]
  exact div_le_div_of_nonneg_right (max_le (by linarith) (by linarith)) (by linarith)

theorem phiq_convex {q : ℕ} (hq : 2 ≤ q) (a b θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    phiq q ((1 - θ) * a + θ * b) ≤ (1 - θ) * phiq q a + θ * phiq q b := by
  have := two_le_q hq
  have hd : 0 < (q : ℝ) - 1 := by linarith
  rw [phiq_eq, phiq_eq, phiq_eq, mul_div_assoc', mul_div_assoc', ← add_div]
  apply div_le_div_of_nonneg_right _ hd.le
  have hu := le_max_left (2 * a - ((q : ℝ) - 1)) 0
  have hv := le_max_left (2 * b - ((q : ℝ) - 1)) 0
  have hu0 := le_max_right (2 * a - ((q : ℝ) - 1)) 0
  have hv0 := le_max_right (2 * b - ((q : ℝ) - 1)) 0
  unfold pos
  apply max_le
  · nlinarith
  · nlinarith

theorem cost_nonneg (T : ℕ → ℕ) : ∀ (l : List ℕ), Stages l → ∀ x, 0 ≤ cost T l x
  | [], _, _ => le_rfl
  | q :: qs, hl, x => by
    have hq := hl q (by simp)
    have hqs : Stages qs := fun p hp => hl p (by simp [hp])
    exact add_nonneg (phiq_nonneg hq x)
      (EY_nonneg hq _ fun y _ => cost_nonneg T qs hqs _)

theorem cost_mono (T : ℕ → ℕ) : ∀ (l : List ℕ), Stages l → ∀ {x x' : ℝ}, x ≤ x' →
    cost T l x ≤ cost T l x'
  | [], _, _, _, _ => le_rfl
  | q :: qs, hl, x, x', h => by
    have hq := hl q (by simp)
    have hqs : Stages qs := fun p hp => hl p (by simp [hp])
    exact add_le_add (phiq_mono hq h) (EY_mono hq _ fun y _ =>
      cost_mono T qs hqs (mul_le_mul_of_nonneg_right h (by positivity)))

/-- **Convexity** of the backward cost (it lies below its chords). -/
theorem cost_convex (T : ℕ → ℕ) : ∀ (l : List ℕ), Stages l → ∀ (a b θ : ℝ), 0 ≤ θ → θ ≤ 1 →
    cost T l ((1 - θ) * a + θ * b) ≤ (1 - θ) * cost T l a + θ * cost T l b
  | [], _, _, _, _, _, _ => by simp [cost]
  | q :: qs, hl, a, b, θ, h0, h1 => by
    have hq := hl q (by simp)
    have hqs : Stages qs := fun p hp => hl p (by simp [hp])
    simp only [cost]
    have h2 : EY q (T q) (fun y => cost T qs (((1 - θ) * a + θ * b) * 2 ^ y))
        ≤ (1 - θ) * EY q (T q) (fun y => cost T qs (a * 2 ^ y))
          + θ * EY q (T q) (fun y => cost T qs (b * 2 ^ y)) := by
      rw [← EY_smul, ← EY_smul, ← EY_add]
      apply EY_mono hq
      intro y _
      have e : ((1 - θ) * a + θ * b) * 2 ^ y = (1 - θ) * (a * 2 ^ y) + θ * (b * 2 ^ y) := by ring
      rw [e]
      exact cost_convex T qs hqs _ _ θ h0 h1
    have h3 := phiq_convex hq a b θ h0 h1
    linarith

/-- **Chord between consecutive powers of two.** -/
theorem cost_chord (T : ℕ → ℕ) (l : List ℕ) (hl : Stages l) (a : ℕ) (θ : ℝ) (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) :
    cost T l ((1 + θ) * 2 ^ a) ≤ (1 - θ) * cost T l (2 ^ a) + θ * cost T l (2 ^ (a + 1)) := by
  have e : (1 + θ) * (2 : ℝ) ^ a = (1 - θ) * 2 ^ a + θ * 2 ^ (a + 1) := by ring
  rw [e]
  exact cost_convex T l hl _ _ θ h0 h1

/-! ## The backward kernel program -/

/-- `mass(q, q-1, q-1)[2]` of `verify_general.py`: `W + ⌈W · 2P (z + q²) / (q P z)⌉` with
`P = q - 1`, `z = (q-1)(q²-2)`, an upper bound for `W · E 2^{Y_q}`. -/
def mass1 (W q : ℕ) : ℕ :=
  W + cdiv (W * (2 * (q - 1)) * ((q - 1) * (q * q - 2) + q * q))
    (q * (q - 1) * ((q - 1) * (q * q - 2)))

/-- One backward step of `kernel()` on the table entries `f_j, …, f_R` (the list), starting at the
index `j`. Returns the new entries `g_j, …, g_R` and the geometric difference sum
`∑_{ℓ ≥ 0} q^{-2ℓ} (f_{j+1+ℓ} - f_{j+ℓ})` (rounded up), which the row `j - 1` uses. -/
def kgo (W q m1 : ℕ) : ℕ → List ℕ → List ℕ × ℕ
  | _, [] => ([], 0)
  | j, [fR] =>
    force (cdiv (2 ^ (j + 1) * W) (q - 1) + cdiv (fR * m1) W) fun g =>
    force (cdiv (fR * (q * q)) (q * q - 2)) fun d => ([g], d)
  | j, fj :: fj1 :: rest =>
    match kgo W q m1 (j + 1) (fj1 :: rest) with
    | (gs, d) =>
      force (cdiv ((2 ^ (j + 1) - (q - 1)) * W) (q - 1) + fj
          + cdiv (2 * (2 * (q - 1) * (fj1 - fj) + d)) (q * (2 * (q - 1)))) fun g =>
      force (fj1 - fj + cdiv d (q * q)) fun d' => (g :: gs, d')

/-- One stage of `kernel()`: the new table at the stage `q`. -/
def kstep (W q : ℕ) (f : List ℕ) : List ℕ := (kgo W q (mass1 W q) 0 f).1

/-- `kernel()` over the stages `qs` (processed from the last to the first), from the table `f`
of the later stages. `krun W qs (List.replicate 25 0)` is `kernel()` for `qs = [p_{N+1}, …, p_J]`. -/
def krun (W : ℕ) (qs : List ℕ) (f : List ℕ) : List ℕ := qs.foldr (kstep W) f

theorem krun_append (W : ℕ) (qs qs' : List ℕ) (f : List ℕ) :
    krun W (qs ++ qs') f = krun W qs (krun W qs' f) := by
  simp [krun, List.foldr_append]

/-- The table value at `2^i`: the entry for `i ≤ R`, the proportional bound `f_R 2^{i-R}` above. -/
def tval (f : List ℕ) (R i : ℕ) : ℕ := if i ≤ R then f.getD i 0 else f.getD R 0 * 2 ^ (i - R)

theorem tval_top (f : List ℕ) (R s : ℕ) : tval f R (R + s) = f.getD R 0 * 2 ^ s := by
  unfold tval
  split_ifs with h
  · have : s = 0 := by omega
    subst this; simp
  · congr 2; omega

/-- **The invariant of the kernel.** The table `f` (length `R + 1`) bounds `W` times the cost of the
stages `qs` at the dyadic inputs `2^j`, `j ≤ R`, and the proportional bound `W F(x) ≤ f_R x / 2^R`
holds for every `x ≥ 0`. -/
structure KInv (W : ℕ) (T : ℕ → ℕ) (qs : List ℕ) (R : ℕ) (f : List ℕ) : Prop where
  len : f.length = R + 1
  grid : ∀ j ≤ R, (W : ℝ) * cost T qs (2 ^ j) ≤ f.getD j 0
  prop : ∀ x : ℝ, 0 ≤ x → (W : ℝ) * cost T qs x ≤ f.getD R 0 * x / 2 ^ R

theorem KInv.all {W : ℕ} {T : ℕ → ℕ} {qs : List ℕ} {R : ℕ} {f : List ℕ} (inv : KInv W T qs R f)
    (i : ℕ) : (W : ℝ) * cost T qs (2 ^ i) ≤ tval f R i := by
  by_cases h : i ≤ R
  · rw [tval, if_pos h]; exact inv.grid i h
  · rw [tval, if_neg h]
    have := inv.prop (2 ^ i) (by positivity)
    have e : (2 : ℝ) ^ i = 2 ^ R * 2 ^ (i - R) := by rw [← pow_add]; congr 1; omega
    rw [e] at this ⊢
    push_cast
    rw [mul_div_assoc] at this
    rwa [mul_div_cancel_left₀ _ (by positivity)] at this

/-- The empty continuation: the zero table. -/
theorem KInv.zero (W : ℕ) (T : ℕ → ℕ) (R : ℕ) : KInv W T [] R (List.replicate (R + 1) 0) where
  len := by simp
  grid j _ := by simp [cost]
  prop x _ := by simp [cost]

section kstep

variable {W : ℕ} {T : ℕ → ℕ} {qs : List ℕ} {R : ℕ} {f : List ℕ} {q : ℕ}

theorem cast_pred (hq : 2 ≤ q) : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
  rw [Nat.cast_sub (by omega)]; simp

theorem qq_sub_two (hq : 2 ≤ q) : ((q * q - 2 : ℕ) : ℝ) = (q : ℝ) * q - 2 := by
  rw [Nat.cast_sub (by nlinarith)]; push_cast; ring

/-- `E 2^{Y_q} ≤ mass1 / W`. -/
theorem EY_two_le_mass1 (hW : 0 < W) (hq : 2 ≤ q) (Tq : ℕ) :
    EY q Tq (fun y => (2 : ℝ) ^ y) ≤ (mass1 W q : ℝ) / W := by
  refine (EY_two_le hq Tq).trans ?_
  have hq2 := two_le_q hq
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hz : 0 < q * (q - 1) * ((q - 1) * (q * q - 2)) := by
    have : 2 < q * q := by nlinarith
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt this))
  have hc := le_cdiv (W * (2 * (q - 1)) * ((q - 1) * (q * q - 2) + q * q))
    (q * (q - 1) * ((q - 1) * (q * q - 2))) hz
  unfold mass1
  push_cast [cast_pred hq, qq_sub_two hq] at hc ⊢
  rw [add_div, div_self hWR.ne']
  have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (q : ℝ) * q - 2 ≠ 0 := by nlinarith
  have h3 : (q : ℝ) ≠ 0 := by linarith
  have e : (W : ℝ) * (2 * ((q : ℝ) - 1)) * (((q : ℝ) - 1) * ((q : ℝ) * q - 2) + q * q)
      / (q * ((q : ℝ) - 1) * (((q : ℝ) - 1) * ((q : ℝ) * q - 2)))
      = W * (2 / (q : ℝ) * (1 + (q : ℝ) * q / (((q : ℝ) - 1) * ((q : ℝ) * q - 2)))) := by
    have h2' : (q : ℝ) ^ 2 - 2 ≠ 0 := by nlinarith
    field_simp
  rw [e] at hc
  have := div_le_div_of_nonneg_right hc hWR.le
  rw [mul_div_cancel_left₀ _ hWR.ne'] at this
  linarith

/-- The geometric part above the top of the table. -/
theorem top_diff_le (hq : 2 ≤ q) (fR : ℕ) (n : ℕ) :
    ∑ s ∈ range n, (1 / ((q : ℝ) * q)) ^ s * ((fR : ℝ) * 2 ^ (s + 1) - fR * 2 ^ s)
      ≤ (cdiv (fR * (q * q)) (q * q - 2) : ℕ) := by
  have hq2 := two_le_q hq
  have hQ : (0 : ℝ) < (q : ℝ) * q - 2 := by nlinarith
  have hpos : 0 < q * q - 2 := by have : 2 < q * q := by nlinarith
                                  omega
  refine le_trans ?_ (le_cdiv _ _ hpos)
  push_cast
  rw [qq_sub_two hq]
  have e : ∀ s, (1 / ((q : ℝ) * q)) ^ s * ((fR : ℝ) * 2 ^ (s + 1) - fR * 2 ^ s)
      = fR * (2 / ((q : ℝ) * q)) ^ s := by
    intro s; rw [pow_succ, div_pow, div_pow, one_pow]; ring
  rw [sum_congr rfl fun s _ => e s, ← mul_sum]
  have hr0 : (0 : ℝ) ≤ 2 / ((q : ℝ) * q) := by positivity
  have hr1 : 2 / ((q : ℝ) * q) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hr0 hr1
  rw [← range_eq_Ico, pow_zero] at hg
  have e2 : 1 / (1 - 2 / ((q : ℝ) * q)) = (q : ℝ) * q / ((q : ℝ) * q - 2) := by
    field_simp
  rw [e2] at hg
  have := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg fR)
  rw [mul_div_assoc]
  exact this

/-- Positive part of a natural subtraction. -/
theorem pos_nat_sub (a b : ℕ) : pos ((a : ℝ) - b) ≤ ((a - b : ℕ) : ℝ) :=
  max_le (sub_le_cast a b) (Nat.cast_nonneg _)

variable (hW : 0 < W) (hq : 2 ≤ q) (inv : KInv W T qs R f)

include hq inv in
/-- **The row bound.** Given the bound `V` of the next table at every dyadic input, the expected
next cost at `2^j` is `V_j + ∑_r Pr(Y ≥ r+1)(V_{j+r+1} - V_{j+r})`. -/
theorem row_expect (j : ℕ) :
    (W : ℝ) * EY q (T q) (fun y => cost T qs (2 ^ j * 2 ^ y))
      ≤ tval f R j + ∑ r ∈ range (T q),
          uY (2 / (q : ℝ)) (1 / (q : ℝ)) (r + 1) * ((tval f R (j + r + 1) : ℝ) - tval f R (j + r)) := by
  rw [← EY_smul]
  refine (EY_mono hq _ (G' := fun y => (tval f R (j + y) : ℝ)) fun y _ => ?_).trans ?_
  · rw [← pow_add]; exact inv.all (j + y)
  · rw [EY_parts]; simp only [add_zero]; rfl

include hq inv in
/-- **Soundness of the rows of one backward step.** -/
theorem kgo_spec : ∀ (l : List ℕ) (j : ℕ), l ≠ [] → j + l.length = R + 1 →
    (∀ i < l.length, l.getD i 0 = f.getD (j + i) 0) →
    (kgo W q (mass1 W q) j l).1.length = l.length ∧
    (kgo W q (mass1 W q) j l).1.getD (l.length - 1) 0
      = cdiv (2 ^ (R + 1) * W) (q - 1) + cdiv (f.getD R 0 * mass1 W q) W ∧
    (∀ i < l.length, j + i < R →
      (W : ℝ) * cost T (q :: qs) (2 ^ (j + i)) ≤ (kgo W q (mass1 W q) j l).1.getD i 0) ∧
    (∀ n, ∑ s ∈ range n, (1 / ((q : ℝ) * q)) ^ s
        * ((tval f R (j + s + 1) : ℝ) - tval f R (j + s)) ≤ (kgo W q (mass1 W q) j l).2)
  | [], _, h, _, _ => absurd rfl h
  | [fR], j, _, hlen, hget => by
    simp only [List.length_singleton] at hlen
    have hj : j = R := by omega
    subst hj
    have hfR : fR = f.getD j 0 := by simpa using hget 0 (by simp)
    subst hfR
    simp only [kgo, force_eq, List.length_singleton, Nat.sub_self, List.getD_cons_zero, true_and]
    refine ⟨fun i hi h => by omega, fun n => ?_⟩
    have e : ∀ s, ((tval f j (j + s + 1) : ℕ) : ℝ) - tval f j (j + s)
        = (f.getD j 0 : ℝ) * 2 ^ (s + 1) - f.getD j 0 * 2 ^ s := by
      intro s
      rw [show j + s + 1 = j + (s + 1) by omega, tval_top, tval_top]; push_cast; ring_nf
    rw [sum_congr rfl fun s _ => by rw [e s]]
    exact top_diff_le hq _ n
  | fj :: fj1 :: rest, j, _, hlen, hget => by
    have hlen' : (j + 1) + (fj1 :: rest).length = R + 1 := by simp at hlen ⊢; omega
    have hget' : ∀ i < (fj1 :: rest).length, (fj1 :: rest).getD i 0 = f.getD (j + 1 + i) 0 := by
      intro i hi
      have := hget (i + 1) (by simp at hi ⊢; omega)
      rw [show j + 1 + i = j + (i + 1) by omega, ← this]; simp
    have hfj : fj = f.getD j 0 := by simpa using hget 0 (by simp)
    have hfj1 : fj1 = f.getD (j + 1) 0 := by simpa using hget 1 (by simp)
    obtain ⟨ih1, ih2, ih3, ih4⟩ := kgo_spec (fj1 :: rest) (j + 1) (by simp) hlen' hget'
    have hjR : j < R := by simp at hlen; omega
    have hdef : kgo W q (mass1 W q) j (fj :: fj1 :: rest)
        = ((cdiv ((2 ^ (j + 1) - (q - 1)) * W) (q - 1) + fj
            + cdiv (2 * (2 * (q - 1) * (fj1 - fj) + (kgo W q (mass1 W q) (j + 1) (fj1 :: rest)).2))
              (q * (2 * (q - 1)))) :: (kgo W q (mass1 W q) (j + 1) (fj1 :: rest)).1,
           fj1 - fj + cdiv (kgo W q (mass1 W q) (j + 1) (fj1 :: rest)).2 (q * q)) := by
      rw [kgo]
      rcases kgo W q (mass1 W q) (j + 1) (fj1 :: rest) with ⟨gs, d⟩
      simp only [force_eq]
    rw [hdef]
    set gs := (kgo W q (mass1 W q) (j + 1) (fj1 :: rest)).1
    set d := (kgo W q (mass1 W q) (j + 1) (fj1 :: rest)).2
    have hq2 := two_le_q hq
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hWR : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    -- the real difference at `j` is at most the truncated difference
    have hDj : (tval f R (j + 1) : ℝ) - tval f R j ≤ ((fj1 - fj : ℕ) : ℝ) := by
      rw [tval, if_pos (by omega), tval, if_pos (by omega), ← hfj, ← hfj1]
      exact sub_le_cast _ _
    refine ⟨by simp [ih1], ?_, ?_, ?_⟩
    · simp only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ]
      simpa using ih2
    · intro i hi hiR
      cases i with
      | succ i =>
        simp only [List.getD_cons_succ]
        rw [show j + (i + 1) = j + 1 + i by omega]
        exact ih3 i (by simp at hi ⊢; omega) (by omega)
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero]
        simp only [cost]
        rw [mul_add]
        -- the cost at this stage
        have hphi : (W : ℝ) * phiq q (2 ^ j)
            ≤ (cdiv ((2 ^ (j + 1) - (q - 1)) * W) (q - 1) : ℕ) := by
          refine le_trans ?_ (le_cdiv _ _ (by omega))
          rw [phiq_eq]
          push_cast
          rw [cast_pred hq]
          have h1 : pos (2 * (2 : ℝ) ^ j - ((q : ℝ) - 1)) ≤ ((2 ^ (j + 1) - (q - 1) : ℕ) : ℝ) := by
            have := pos_nat_sub (2 ^ (j + 1)) (q - 1)
            rw [cast_pred hq] at this
            push_cast at this
            rwa [pow_succ, mul_comm] at this
          rw [mul_div_assoc', mul_comm (W : ℝ)]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hWR) hq1.le
        have hexp := row_expect hq inv j
        -- bound the sum by parts
        have hsum : ∑ r ∈ range (T q), uY (2 / (q : ℝ)) (1 / (q : ℝ)) (r + 1)
              * ((tval f R (j + r + 1) : ℝ) - tval f R (j + r))
            ≤ 2 / (q : ℝ) * ((fj1 - fj : ℕ) : ℝ) + 2 / (q : ℝ) / (2 * ((q : ℝ) - 1)) * d := by
          have ha : (0 : ℝ) ≤ 2 / q := by positivity
          have hb : (0 : ℝ) ≤ 2 / (q : ℝ) / (2 * ((q : ℝ) - 1)) := by positivity
          have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
          have hn0 : (0 : ℝ) ≤ ((fj1 - fj : ℕ) : ℝ) := Nat.cast_nonneg _
          rcases hT : T q with _ | n
          · simp only [range_zero, sum_empty]; positivity
          rw [sum_range_succ']
          have huY : ∀ s, uY (2 / (q : ℝ)) (1 / (q : ℝ)) (s + 1 + 1)
              = 2 / (q : ℝ) / (2 * ((q : ℝ) - 1)) * (1 / ((q : ℝ) * q)) ^ s := by
            intro s
            simp only [uY]
            have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
            have h3 : (q : ℝ) ≠ 0 := by linarith
            rw [show (1 / (q : ℝ)) ^ (2 * s + 1) = 1 / q * (1 / ((q : ℝ) * q)) ^ s by
              rw [pow_succ, pow_mul]; ring]
            generalize (1 / ((q : ℝ) * q)) ^ s = g
            field_simp
          have e1 : ∑ s ∈ range n, uY (2 / (q : ℝ)) (1 / (q : ℝ)) (s + 1 + 1)
                * ((tval f R (j + (s + 1) + 1) : ℝ) - tval f R (j + (s + 1)))
              = 2 / (q : ℝ) / (2 * ((q : ℝ) - 1)) * ∑ s ∈ range n, (1 / ((q : ℝ) * q)) ^ s
                * ((tval f R (j + 1 + s + 1) : ℝ) - tval f R (j + 1 + s)) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro s _
            rw [huY, show j + (s + 1) + 1 = j + 1 + s + 1 by omega,
              show j + (s + 1) = j + 1 + s by omega]
            ring
          rw [e1]
          have h4 := mul_le_mul_of_nonneg_left (ih4 n) hb
          have h5 : uY (2 / (q : ℝ)) (1 / (q : ℝ)) (0 + 1)
              * ((tval f R (j + 0 + 1) : ℝ) - tval f R (j + 0))
              ≤ 2 / (q : ℝ) * ((fj1 - fj : ℕ) : ℝ) := by
            show 2 / (q : ℝ) * _ ≤ _
            exact mul_le_mul_of_nonneg_left (by simpa using hDj) ha
          linarith
        have hg : (tval f R j : ℝ) + (2 / (q : ℝ) * ((fj1 - fj : ℕ) : ℝ)
              + 2 / (q : ℝ) / (2 * ((q : ℝ) - 1)) * d)
            ≤ ((fj + cdiv (2 * (2 * (q - 1) * (fj1 - fj) + d)) (q * (2 * (q - 1))) : ℕ) : ℝ) := by
          rw [tval, if_pos (by omega), ← hfj]
          push_cast
          have hpos : 0 < q * (2 * (q - 1)) := Nat.mul_pos (by omega) (by omega)
          have := le_cdiv (2 * (2 * (q - 1) * (fj1 - fj) + d)) (q * (2 * (q - 1))) hpos
          push_cast at this
          rw [cast_pred hq] at this
          have e : (2 * (2 * ((q : ℝ) - 1) * ((fj1 - fj : ℕ) : ℝ) + d)) / (q * (2 * ((q : ℝ) - 1)))
              = 2 / (q : ℝ) * ((fj1 - fj : ℕ) : ℝ) + 2 / (q : ℝ) / (2 * ((q : ℝ) - 1)) * d := by
            have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
            have h3 : (q : ℝ) ≠ 0 := by linarith
            field_simp
          rw [e] at this
          linarith
        push_cast at hg ⊢
        linarith
    · intro n
      rcases n with _ | n
      · simp only [range_zero, sum_empty]; positivity
      rw [sum_range_succ']
      have e1 : ∑ s ∈ range n, (1 / ((q : ℝ) * q)) ^ (s + 1)
            * ((tval f R (j + (s + 1) + 1) : ℝ) - tval f R (j + (s + 1)))
          = 1 / ((q : ℝ) * q) * ∑ s ∈ range n, (1 / ((q : ℝ) * q)) ^ s
            * ((tval f R (j + 1 + s + 1) : ℝ) - tval f R (j + 1 + s)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro s _
        rw [show j + (s + 1) + 1 = j + 1 + s + 1 by omega, show j + (s + 1) = j + 1 + s by omega,
          pow_succ]
        ring
      rw [e1]
      have hQ : (0 : ℝ) < 1 / ((q : ℝ) * q) := by positivity
      have h4 := mul_le_mul_of_nonneg_left (ih4 n) hQ.le
      have hQn : 0 < q * q := Nat.mul_pos (by omega) (by omega)
      have h5 := le_cdiv d (q * q) hQn
      push_cast at h5
      have h6 : 1 / ((q : ℝ) * q) * d = (d : ℝ) / (q * q) := by ring
      simp only [pow_zero, one_mul, Nat.add_zero]
      push_cast
      linarith

include hW hq inv in
/-- **Soundness of one backward stage.** -/
theorem kstep_inv : KInv W T (q :: qs) R (kstep W q f) := by
  have hne : f ≠ [] := by intro h; have := inv.len; simp [h] at this
  obtain ⟨h1, h2, h3, _⟩ := kgo_spec hq inv f 0 hne (by rw [inv.len]; omega)
    (fun i _ => by simp)
  rw [inv.len, Nat.add_sub_cancel] at h2
  have hq2 := two_le_q hq
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hprop : ∀ x : ℝ, 0 ≤ x → (W : ℝ) * cost T (q :: qs) x ≤ (kstep W q f).getD R 0 * x / 2 ^ R := by
    intro x hx
    unfold kstep
    rw [h2]
    simp only [cost]
    rw [mul_add]
    have hp : (W : ℝ) * phiq q x ≤ x / 2 ^ R * (cdiv (2 ^ (R + 1) * W) (q - 1) : ℕ) := by
      have hc := le_cdiv (2 ^ (R + 1) * W) (q - 1) (by omega)
      push_cast at hc
      rw [cast_pred hq] at hc
      have := mul_le_mul_of_nonneg_left (phiq_le_lin hq hx) hWR.le
      have hxR : (0 : ℝ) ≤ x / 2 ^ R := by positivity
      have h4 := mul_le_mul_of_nonneg_left hc hxR
      have e : x / 2 ^ R * (2 ^ (R + 1) * W / ((q : ℝ) - 1)) = W * (2 * x / ((q : ℝ) - 1)) := by
        field_simp; ring
      linarith
    have he : (W : ℝ) * EY q (T q) (fun y => cost T qs (x * 2 ^ y))
        ≤ x / 2 ^ R * (cdiv (f.getD R 0 * mass1 W q) W : ℕ) := by
      rw [← EY_smul]
      refine (EY_mono hq _ (G' := fun y => (f.getD R 0 : ℝ) * x / 2 ^ R * (2 : ℝ) ^ y)
        fun y _ => ?_).trans ?_
      · have := inv.prop (x * 2 ^ y) (by positivity)
        refine this.trans (le_of_eq ?_); ring
      · rw [EY_smul]
        have hc := le_cdiv (f.getD R 0 * mass1 W q) W hW
        push_cast at hc
        have hm := EY_two_le_mass1 hW hq (T q)
        have hfx : (0 : ℝ) ≤ (f.getD R 0 : ℝ) * x / 2 ^ R := by positivity
        have h4 := mul_le_mul_of_nonneg_left hm hfx
        have hxR : (0 : ℝ) ≤ x / 2 ^ R := by positivity
        have h5 := mul_le_mul_of_nonneg_left hc hxR
        have e : (f.getD R 0 : ℝ) * x / 2 ^ R * ((mass1 W q : ℝ) / W)
            = x / 2 ^ R * ((f.getD R 0 : ℝ) * mass1 W q / W) := by ring
        linarith
    push_cast
    have e : (x / 2 ^ R * ((cdiv (2 ^ (R + 1) * W) (q - 1) : ℕ) : ℝ)
        + x / 2 ^ R * ((cdiv (f.getD R 0 * mass1 W q) W : ℕ) : ℝ))
        = (((cdiv (2 ^ (R + 1) * W) (q - 1) : ℕ) : ℝ) + ((cdiv (f.getD R 0 * mass1 W q) W : ℕ) : ℝ))
          * x / 2 ^ R := by ring
    linarith
  refine ⟨by unfold kstep; rw [h1, inv.len], fun j hj => ?_, hprop⟩
  rcases lt_or_eq_of_le hj with hj | hj
  · have := h3 j (by rw [inv.len]; omega) (by omega)
    simpa using this
  · subst hj
    have := hprop (2 ^ j) (by positivity)
    rwa [mul_div_cancel_right₀ _ (by positivity)] at this

end kstep

/-- **Soundness of the backward kernel** over any list of stages `q ≥ 2`. -/
theorem krun_inv {W : ℕ} (hW : 0 < W) {T : ℕ → ℕ} {R : ℕ} :
    ∀ (qs : List ℕ), Stages qs → ∀ {qs' : List ℕ} {f : List ℕ}, KInv W T qs' R f →
      KInv W T (qs ++ qs') R (krun W qs f)
  | [], _, _, _, inv => inv
  | q :: qs, hl, _, _, inv => by
    have hq := hl q (by simp)
    have hqs : Stages qs := fun p hp => hl p (by simp [hp])
    exact kstep_inv hW hq (krun_inv hW qs hqs inv)

/-- `kernel()` from the zero table. -/
theorem krun_zero_inv {W : ℕ} (hW : 0 < W) (T : ℕ → ℕ) (R : ℕ) (qs : List ℕ) (hl : Stages qs) :
    KInv W T qs R (krun W qs (List.replicate (R + 1) 0)) := by
  simpa using krun_inv hW qs hl (KInv.zero W T R)

/-! ## Interpolation for non-dyadic inputs -/

/-- `tail_value(h, j, f)` of `verify_general.py`: the chord between `2^a` and `2^{a+1}`,
`a = j + ⌊log₂ h⌋`, at `h 2^j`, using the upper endpoints. -/
def tailValue (f : List ℕ) (R h j : ℕ) : ℕ :=
  tval f R (j + h.log2) + cdiv ((h - 2 ^ h.log2) * (tval f R (j + h.log2 + 1) - tval f R (j + h.log2)))
    (2 ^ h.log2)

/-- **Soundness of the interpolation.** -/
theorem tailValue_sound {W : ℕ} {T : ℕ → ℕ} {qs : List ℕ} {R : ℕ} {f : List ℕ}
    (inv : KInv W T qs R f) (hl : Stages qs) (h j : ℕ) (hh : 1 ≤ h) :
    (W : ℝ) * cost T qs (h * 2 ^ j) ≤ tailValue f R h j := by
  set b := h.log2
  have hb1 : 2 ^ b ≤ h := Nat.log2_self_le (by omega)
  have hb2 : h < 2 ^ (b + 1) := Nat.lt_log2_self
  set θ : ℝ := ((h : ℝ) - 2 ^ b) / 2 ^ b
  have hpb : (0 : ℝ) < 2 ^ b := by positivity
  have hb1R : (2 : ℝ) ^ b ≤ h := by exact_mod_cast hb1
  have hb2R : (h : ℝ) ≤ 2 * 2 ^ b := by
    have : (h : ℝ) < 2 ^ (b + 1) := by exact_mod_cast hb2
    rw [pow_succ] at this; linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpb.le
  have hθ1 : θ ≤ 1 := by rw [div_le_one hpb]; linarith
  have hx : (h : ℝ) * 2 ^ j = (1 + θ) * 2 ^ (j + b) := by
    simp only [θ]; rw [pow_add]; field_simp; ring
  rw [hx]
  have hc := cost_chord T qs hl (j + b) θ hθ0 hθ1
  have hWR : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have h1 := inv.all (j + b)
  have h2 := inv.all (j + b + 1)
  have hcW := mul_le_mul_of_nonneg_left hc hWR
  have hA : (W : ℝ) * ((1 - θ) * cost T qs (2 ^ (j + b)) + θ * cost T qs (2 ^ (j + b + 1)))
      ≤ (1 - θ) * tval f R (j + b) + θ * tval f R (j + b + 1) := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - θ)
    have := mul_le_mul_of_nonneg_left h2 hθ0
    nlinarith
  have hB : (1 - θ) * (tval f R (j + b) : ℝ) + θ * tval f R (j + b + 1)
      ≤ tval f R (j + b) + θ * ((tval f R (j + b + 1) - tval f R (j + b) : ℕ) : ℝ) := by
    have := sub_le_cast (tval f R (j + b + 1)) (tval f R (j + b))
    nlinarith
  have hC : θ * ((tval f R (j + b + 1) - tval f R (j + b) : ℕ) : ℝ)
      ≤ (cdiv ((h - 2 ^ b) * (tval f R (j + b + 1) - tval f R (j + b))) (2 ^ b) : ℕ) := by
    refine le_trans (le_of_eq ?_) (le_cdiv _ _ (by positivity))
    simp only [θ]
    push_cast [Nat.cast_sub hb1]
    ring
  unfold tailValue
  push_cast
  linarith

/-! ## The third moment -/

/-- The one-prime third moment `E 8^{Y_q}` (law truncated at `T q`). -/
noncomputable def E8 (T : ℕ → ℕ) (q : ℕ) : ℝ := EY q (T q) (fun y => (8 : ℝ) ^ y)

/-- The third moment of `2^{∑ Y}` over the stages of a list, `∏ E 8^{Y_q}`. -/
noncomputable def mom (T : ℕ → ℕ) : List ℕ → ℝ
  | [] => 1
  | q :: qs => E8 T q * mom T qs

/-- The third-moment cost constant of a list of stages:
`K(q :: qs) = 32 / (27 (q-1)^3) + E 8^{Y_q} K(qs)`, i.e.
`K = ∑_k 32 / (27 (q_k - 1)^3) ∏_{s<k} E 8^{Y_{q_s}}`. -/
noncomputable def Kc (T : ℕ → ℕ) : List ℕ → ℝ
  | [] => 0
  | q :: qs => 32 / (27 * ((q : ℝ) - 1) ^ 3) + E8 T q * Kc T qs

theorem E8_ge_one (T : ℕ → ℕ) {q : ℕ} (hq : 2 ≤ q) : 1 ≤ E8 T q := by
  have := two_le_q hq
  unfold E8 EY
  rw [piY_moment]
  have : 0 ≤ ∑ r ∈ range (T q), (8 : ℝ) ^ r * uY (2 / (q : ℝ)) (1 / (q : ℝ)) (r + 1) :=
    sum_nonneg fun r _ => mul_nonneg (by positivity)
      (uY_nonneg _ _ (by positivity) (by positivity) (x_le_half hq) _)
  linarith

theorem mom_ge_one (T : ℕ → ℕ) : ∀ (l : List ℕ), Stages l → 1 ≤ mom T l
  | [], _ => le_rfl
  | q :: qs, hl => by
    have hq := hl q (by simp)
    have hqs : Stages qs := fun p hp => hl p (by simp [hp])
    have := E8_ge_one T hq
    have := mom_ge_one T qs hqs
    simp only [mom]; nlinarith

theorem Kc_nonneg (T : ℕ → ℕ) : ∀ (l : List ℕ), Stages l → 0 ≤ Kc T l
  | [], _ => le_rfl
  | q :: qs, hl => by
    have hq := hl q (by simp)
    have hqs : Stages qs := fun p hp => hl p (by simp [hp])
    have := two_le_q hq
    have h1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    have := E8_ge_one T hq
    have := Kc_nonneg T qs hqs
    simp only [Kc]
    have : 0 ≤ 32 / (27 * ((q : ℝ) - 1) ^ 3) := by positivity
    nlinarith

theorem mom_append (T : ℕ → ℕ) (l₁ l₂ : List ℕ) : mom T (l₁ ++ l₂) = mom T l₁ * mom T l₂ := by
  induction l₁ with
  | nil => simp [mom]
  | cons q l ih => simp only [List.cons_append, mom, ih]; ring

theorem Kc_append (T : ℕ → ℕ) (l₁ l₂ : List ℕ) :
    Kc T (l₁ ++ l₂) = Kc T l₁ + mom T l₁ * Kc T l₂ := by
  induction l₁ with
  | nil => simp [Kc, mom]
  | cons q l ih => simp only [List.cons_append, Kc, mom, ih]; ring

/-- **The third-moment bound of the cost**: `F(x) ≤ K x³` for `x ≥ 0`. It uses
`max φ_q(x)/x³ = 32 / (27 (q-1)³)` (`NDCS.pos_div_le_cube`) and `E (x 2^Y)³ = x³ E 8^Y`. -/
theorem cost_le_cube (T : ℕ → ℕ) : ∀ (l : List ℕ), Stages l → ∀ x : ℝ, 0 ≤ x →
    cost T l x ≤ x ^ 3 * Kc T l
  | [], _, _, _ => by simp [cost, Kc]
  | q :: qs, hl, x, hx => by
    have hq := hl q (by simp)
    have hqs : Stages qs := fun p hp => hl p (by simp [hp])
    have := two_le_q hq
    simp only [cost, Kc]
    have h1 : phiq q x ≤ 32 * x ^ 3 / (27 * ((q : ℝ) - 1) ^ 3) := by
      rw [phiq_eq]; exact pos_div_le_cube _ x (by linarith) hx
    have h2 : EY q (T q) (fun y => cost T qs (x * 2 ^ y)) ≤ x ^ 3 * Kc T qs * E8 T q := by
      unfold E8
      rw [← EY_smul]
      apply EY_mono hq
      intro y _
      refine (cost_le_cube T qs hqs (x * 2 ^ y) (by positivity)).trans (le_of_eq ?_)
      rw [mul_pow, ← pow_mul, mul_comm y 3, pow_mul]; norm_num; ring
    have e : 32 * x ^ 3 / (27 * ((q : ℝ) - 1) ^ 3) = x ^ 3 * (32 / (27 * ((q : ℝ) - 1) ^ 3)) := by
      ring
    nlinarith

/-- **Splitting off later stages**: `F_{l₁ ++ l₂}(x) ≤ F_{l₁}(x) + K(l₂) x³ ∏_{l₁} E 8^Y`. -/
theorem cost_append_le (T : ℕ → ℕ) (l₂ : List ℕ) (h₂ : Stages l₂) :
    ∀ (l₁ : List ℕ), Stages l₁ → ∀ x : ℝ, 0 ≤ x →
      cost T (l₁ ++ l₂) x ≤ cost T l₁ x + Kc T l₂ * x ^ 3 * mom T l₁
  | [], _, x, hx => by
    simp only [List.nil_append, cost, mom, mul_one, zero_add]
    rw [mul_comm]; exact cost_le_cube T l₂ h₂ x hx
  | q :: qs, hl, x, hx => by
    have hq := hl q (by simp)
    have hqs : Stages qs := fun p hp => hl p (by simp [hp])
    simp only [List.cons_append, cost, mom]
    have h : EY q (T q) (fun y => cost T (qs ++ l₂) (x * 2 ^ y))
        ≤ EY q (T q) (fun y => cost T qs (x * 2 ^ y))
          + Kc T l₂ * x ^ 3 * mom T qs * E8 T q := by
      unfold E8
      rw [← EY_smul, ← EY_add]
      apply EY_mono hq
      intro y _
      refine (cost_append_le T l₂ h₂ qs hqs (x * 2 ^ y) (by positivity)).trans (le_of_eq ?_)
      rw [mul_pow, ← pow_mul, mul_comm y 3, pow_mul]; norm_num; ring
    linarith

/-! ## Extra stages only increase the bounds -/

/-- **Monotonicity of the cost in the list of stages.** If the true stages form a sublist of
`l₂`, the cost over `l₂` bounds the true cost. -/
theorem cost_sublist (T : ℕ → ℕ) {l₁ l₂ : List ℕ} (hs : l₁.Sublist l₂) (h₂ : Stages l₂) :
    ∀ x : ℝ, 0 ≤ x → cost T l₁ x ≤ cost T l₂ x := by
  induction hs with
  | slnil => intro x _; exact le_rfl
  | @cons l₁ l₂ a _ ih =>
    intro x hx
    have hq := h₂ a (by simp)
    have hqs : Stages l₂ := fun p hp => h₂ p (by simp [hp])
    refine (ih hqs x hx).trans ?_
    simp only [cost]
    have h1 : cost T l₂ x ≤ EY a (T a) (fun y => cost T l₂ (x * 2 ^ y)) := by
      conv_lhs => rw [← EY_const a (T a) (cost T l₂ x)]
      apply EY_mono hq
      intro y _
      apply cost_mono T l₂ hqs
      have : (1 : ℝ) ≤ 2 ^ y := one_le_pow₀ (by norm_num)
      nlinarith
    have h2 := phiq_nonneg hq x
    linarith
  | @cons_cons l₁ l₂ a _ ih =>
    intro x hx
    have hq := h₂ a (by simp)
    have hqs : Stages l₂ := fun p hp => h₂ p (by simp [hp])
    simp only [cost]
    exact add_le_add le_rfl (EY_mono hq _ fun y _ => ih hqs _ (by positivity))

theorem mom_sublist (T : ℕ → ℕ) {l₁ l₂ : List ℕ} (hs : l₁.Sublist l₂) (h₂ : Stages l₂) :
    mom T l₁ ≤ mom T l₂ := by
  induction hs with
  | slnil => exact le_rfl
  | @cons l₁ l₂ a _ ih =>
    have hq := h₂ a (by simp)
    have hqs : Stages l₂ := fun p hp => h₂ p (by simp [hp])
    have := ih hqs
    have := E8_ge_one T hq
    have := mom_ge_one T l₂ hqs
    simp only [mom]; nlinarith
  | @cons_cons l₁ l₂ a _ ih =>
    have hq := h₂ a (by simp)
    have hqs : Stages l₂ := fun p hp => h₂ p (by simp [hp])
    have := ih hqs
    have := E8_ge_one T hq
    simp only [mom]; nlinarith

theorem Kc_sublist (T : ℕ → ℕ) {l₁ l₂ : List ℕ} (hs : l₁.Sublist l₂) (h₂ : Stages l₂) :
    Kc T l₁ ≤ Kc T l₂ := by
  induction hs with
  | slnil => exact le_rfl
  | @cons l₁ l₂ a _ ih =>
    have hq := h₂ a (by simp)
    have hqs : Stages l₂ := fun p hp => h₂ p (by simp [hp])
    have := ih hqs
    have := E8_ge_one T hq
    have := Kc_nonneg T l₂ hqs
    have := two_le_q hq
    have : 0 ≤ 32 / (27 * ((a : ℝ) - 1) ^ 3) := by
      have : (0 : ℝ) ≤ (a : ℝ) - 1 := by linarith
      positivity
    simp only [Kc]; nlinarith
  | @cons_cons l₁ l₂ a _ ih =>
    have hq := h₂ a (by simp)
    have hqs : Stages l₂ := fun p hp => h₂ p (by simp [hp])
    have := ih hqs
    have := E8_ge_one T hq
    simp only [Kc]; nlinarith

/-! ## The third-moment programs -/

/-- `mass(q, q-1, q-1)[3]` of `verify_general.py`: `W + ⌈7 W · 2P (z + 4q²) / (q P z)⌉` with
`P = q - 1`, `z = (q-1)(q²-8)`, an upper bound for `W · E 8^{Y_q}` (for `q ≥ 3`). -/
def mass3 (W q : ℕ) : ℕ :=
  W + cdiv (7 * W * (2 * (q - 1)) * ((q - 1) * (q * q - 8) + 4 * (q * q)))
    (q * (q - 1) * ((q - 1) * (q * q - 8)))

/-- The scaled third moment after the stages of a list: `m ← ⌈m · mass3 / W⌉`. -/
def momRun (W : ℕ) : List ℕ → ℕ → ℕ
  | [], m => m
  | q :: qs, m => force (cdiv (m * mass3 W q) W) fun m' => momRun W qs m'

/-- The third-moment tail over a list of stages: at each stage add `⌈32 m / (27 (q-1)^3)⌉` to `s`,
then update the moment `m`. Returns `(m, s)`. -/
def tailRun (W : ℕ) : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], m, s => (m, s)
  | q :: qs, m, s =>
    force (s + cdiv (32 * m) (27 * (q - 1) ^ 3)) fun s' =>
    force (cdiv (m * mass3 W q) W) fun m' => tailRun W qs m' s'

/-- `E 8^{Y_q} ≤ mass3 / W` for `q ≥ 3` (`NDCS.piY_moment_le` with `a = 2/q`, `x = 1/q`). -/
theorem E8_le_mass3 (T : ℕ → ℕ) {W q : ℕ} (hW : 0 < W) (hq : 3 ≤ q) :
    E8 T q ≤ (mass3 W q : ℝ) / W := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : 2 ≤ q := by omega
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hx0 : (0 : ℝ) < 1 / q := by positivity
  have hx1 : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hx8 : 8 * (1 / (q : ℝ)) ^ 2 < 1 := by
    rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]; nlinarith
  have h := piY_moment_le (2 / (q : ℝ)) (1 / q) (by positivity) hx0 hx1 hx8 (T q)
  unfold E8 EY
  refine h.trans ?_
  have h8 : 8 < q * q := by nlinarith
  have hz : 0 < q * (q - 1) * ((q - 1) * (q * q - 8)) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt h8))
  have hc := le_cdiv (7 * W * (2 * (q - 1)) * ((q - 1) * (q * q - 8) + 4 * (q * q)))
    (q * (q - 1) * ((q - 1) * (q * q - 8))) hz
  have hqq : ((q * q - 8 : ℕ) : ℝ) = (q : ℝ) * q - 8 := by
    rw [Nat.cast_sub h8.le]; push_cast; ring
  unfold mass3
  push_cast [cast_pred hq2, hqq] at hc ⊢
  rw [add_div, div_self hWR.ne']
  have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (q : ℝ) * q - 8 ≠ 0 := by nlinarith
  have h3 : (q : ℝ) ≠ 0 := by linarith
  have e : 7 * (W : ℝ) * (2 * ((q : ℝ) - 1)) * (((q : ℝ) - 1) * ((q : ℝ) * q - 8) + 4 * (q * q))
      / (q * ((q : ℝ) - 1) * (((q : ℝ) - 1) * ((q : ℝ) * q - 8)))
      = W * (7 * (2 / (q : ℝ)) * (1 + 4 * (1 / (q : ℝ)) / ((1 - 1 / q) * (1 - 8 * (1 / (q : ℝ)) ^ 2)))) := by
    have h2' : (q : ℝ) ^ 2 - 8 ≠ 0 := by nlinarith
    field_simp
  rw [e] at hc
  have := div_le_div_of_nonneg_right hc hWR.le
  rw [mul_div_cancel_left₀ _ hWR.ne'] at this
  linarith

/-- Stages for the third moment: `q ≥ 3`. -/
def Stages3 (l : List ℕ) : Prop := ∀ q ∈ l, 3 ≤ q

theorem Stages3.stages {l : List ℕ} (h : Stages3 l) : Stages l := fun q hq => by
  have := h q hq; omega

/-- **Soundness of `momRun`.** If `W M ≤ m`, then `W M ∏ E 8^{Y_q} ≤ momRun l m`. -/
theorem momRun_sound (T : ℕ → ℕ) {W : ℕ} (hW : 0 < W) :
    ∀ (l : List ℕ), Stages3 l → ∀ (M : ℝ) (m : ℕ), 0 ≤ M → (W : ℝ) * M ≤ m →
      (W : ℝ) * (M * mom T l) ≤ momRun W l m
  | [], _, M, m, _, hm => by simpa [mom, momRun] using hm
  | q :: qs, hl, M, m, hM, hm => by
    have hq := hl q (by simp)
    have hqs : Stages3 qs := fun p hp => hl p (by simp [hp])
    simp only [momRun, force_eq, mom]
    have hWR : (0 : ℝ) < W := by exact_mod_cast hW
    have hE := E8_le_mass3 T hW hq
    have hE1 := E8_ge_one T (by omega : 2 ≤ q)
    have hstep : (W : ℝ) * (M * E8 T q) ≤ (cdiv (m * mass3 W q) W : ℕ) := by
      refine le_trans ?_ (le_cdiv _ _ hW)
      push_cast
      rw [le_div_iff₀ hWR]
      have h1 : E8 T q * W ≤ mass3 W q := by rwa [le_div_iff₀ hWR] at hE
      have h0 : (0 : ℝ) ≤ W * M := by positivity
      nlinarith
    have := momRun_sound T hW qs hqs (M * E8 T q) _ (by positivity) hstep
    rw [show M * (E8 T q * mom T qs) = M * E8 T q * mom T qs by ring]
    exact this

/-- **Soundness of `tailRun`.** If `W M ≤ m`, then `W M ∏ E 8^{Y_q} ≤ (tailRun l m s).1` and
`s + W M K(l) ≤ (tailRun l m s).2`. -/
theorem tailRun_sound (T : ℕ → ℕ) {W : ℕ} (hW : 0 < W) :
    ∀ (l : List ℕ), Stages3 l → ∀ (M : ℝ) (m s : ℕ), 0 ≤ M → (W : ℝ) * M ≤ m →
      (W : ℝ) * (M * mom T l) ≤ (tailRun W l m s).1 ∧
        (s : ℝ) + W * (M * Kc T l) ≤ (tailRun W l m s).2
  | [], _, M, m, s, _, hm => by simpa [mom, Kc, tailRun] using hm
  | q :: qs, hl, M, m, s, hM, hm => by
    have hq := hl q (by simp)
    have hqs : Stages3 qs := fun p hp => hl p (by simp [hp])
    simp only [tailRun, force_eq, mom, Kc]
    have hWR : (0 : ℝ) < W := by exact_mod_cast hW
    have hE := E8_le_mass3 T hW hq
    have hE1 := E8_ge_one T (by omega : 2 ≤ q)
    have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hstep : (W : ℝ) * (M * E8 T q) ≤ (cdiv (m * mass3 W q) W : ℕ) := by
      refine le_trans ?_ (le_cdiv _ _ hW)
      push_cast
      rw [le_div_iff₀ hWR]
      have h1 : E8 T q * W ≤ mass3 W q := by rwa [le_div_iff₀ hWR] at hE
      have h0 : (0 : ℝ) ≤ W * M := by positivity
      nlinarith
    have hc : (W : ℝ) * M * (32 / (27 * ((q : ℝ) - 1) ^ 3))
        ≤ (cdiv (32 * m) (27 * (q - 1) ^ 3) : ℕ) := by
      have hpos : 0 < 27 * (q - 1) ^ 3 := Nat.mul_pos (by norm_num) (pow_pos (by omega) 3)
      refine le_trans ?_ (le_cdiv _ _ hpos)
      push_cast [cast_pred (by omega : 2 ≤ q)]
      have hd : (0 : ℝ) < 27 * ((q : ℝ) - 1) ^ 3 := by
        have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        positivity
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hd]
      linarith
    obtain ⟨h1, h2⟩ := tailRun_sound T hW qs hqs (M * E8 T q) _ _ (by positivity) hstep
    constructor
    · rw [show M * (E8 T q * mom T qs) = M * E8 T q * mom T qs by ring]; exact h1
    · push_cast at h2
      have e : (W : ℝ) * (M * (32 / (27 * ((q : ℝ) - 1) ^ 3) + E8 T q * Kc T qs))
          = W * M * (32 / (27 * ((q : ℝ) - 1) ^ 3)) + W * (M * E8 T q * Kc T qs) := by ring
      rw [e]
      linarith

/-! ## Beyond `2^25` -/

theorem one_le_prod_factors (S : Finset ℕ) :
    1 ≤ ∏ p ∈ S, (1 + 15 / (p : ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha]
    have := one_le_factor 15 (by norm_num) a
    nlinarith

/-- `growth(p) (1 + 15/p) ≤ growth(q)` for a prime `2^25 < p < q`. -/
theorem growth_step {p q : ℕ} (hp : p.Prime) (hp25 : 2 ^ 25 < p) (hpq : p < q) :
    growth 15 25 p * (1 + 15 / (p : ℝ)) ≤ growth 15 25 q := by
  unfold growth
  set Sp := (Ioo (2 ^ 25) p).filter Nat.Prime
  set Sq := (Ioo (2 ^ 25) q).filter Nat.Prime
  have hnot : p ∉ Sp := by simp [Sp]
  have hsub : insert p Sp ⊆ Sq := by
    intro r hr
    rw [mem_insert] at hr
    simp only [Sq, Sp, mem_filter, mem_Ioo] at hr ⊢
    rcases hr with rfl | ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨⟨hp25, hpq⟩, hp⟩
    · exact ⟨⟨h1, by omega⟩, h3⟩
  rw [← prod_sdiff hsub, prod_insert hnot]
  have h1 := one_le_prod_factors (Sq \ insert p Sp)
  have h2 := one_le_prod_factors Sp
  have h3 := one_le_factor 15 (by norm_num) p
  have h4 := mul_le_mul_of_nonneg_right h1
    (mul_nonneg (by linarith) (by linarith) : (0 : ℝ) ≤ (1 + 15 / (p : ℝ)) * ∏ x ∈ Sp, (1 + 15 / (x : ℝ)))
  linarith

theorem one_le_growth (q : ℕ) : 1 ≤ growth 15 25 q := one_le_prod_factors _

/-- The weighted third-moment constant of increasing primes beyond `2^25`. -/
theorem Kc_beyond_aux (T : ℕ → ℕ) : ∀ (l : List ℕ), l.Pairwise (· < ·) →
    (∀ q ∈ l, q.Prime ∧ 2 ^ 25 < q) → ∀ G : ℝ, 0 ≤ G → (∀ q ∈ l, G ≤ growth 15 25 q) →
      G * Kc T l ≤ ∑ q ∈ l.toFinset, 32 / 27 * growth 15 25 q / ((q : ℝ) - 1) ^ 3
  | [], _, _, G, _, _ => by simp [Kc]
  | q :: qs, hs, hp, G, hG, hGq => by
    rw [List.pairwise_cons] at hs
    have hq := hp q (by simp)
    have hqs : ∀ p ∈ qs, p.Prime ∧ 2 ^ 25 < p := fun p h => hp p (by simp [h])
    have hq2 : 2 ≤ q := by have := hq.2; omega
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    have hE := piY_moment_le_15_of_ge q hq.2 (T q)
    have hE0 : 0 ≤ E8 T q := le_trans zero_le_one (E8_ge_one T hq2)
    have hG' : ∀ p ∈ qs, G * E8 T q ≤ growth 15 25 p := by
      intro p hpm
      have h1 := growth_step hq.1 hq.2 (hs.1 p hpm)
      have h2 := hGq q (by simp)
      have h3 : 0 ≤ growth 15 25 q := le_trans zero_le_one (one_le_growth q)
      have h4 : E8 T q ≤ 1 + 15 / (q : ℝ) := hE
      nlinarith
    have ih := Kc_beyond_aux T qs hs.2 hqs (G * E8 T q) (mul_nonneg hG hE0) hG'
    have hnot : q ∉ qs.toFinset := by
      rw [List.mem_toFinset]; intro h; exact lt_irrefl q (hs.1 q h)
    rw [List.toFinset_cons, sum_insert hnot]
    simp only [Kc]
    have hd : (0 : ℝ) < ((q : ℝ) - 1) ^ 3 := by
      have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity
    have h5 : G * (32 / (27 * ((q : ℝ) - 1) ^ 3)) ≤ 32 / 27 * growth 15 25 q / ((q : ℝ) - 1) ^ 3 := by
      have h2 := hGq q (by simp)
      have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
      rw [show G * (32 / (27 * ((q : ℝ) - 1) ^ 3)) = 32 / 27 * G / ((q : ℝ) - 1) ^ 3 by
        field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hd.le
    have e : G * (32 / (27 * ((q : ℝ) - 1) ^ 3) + E8 T q * Kc T qs)
        = G * (32 / (27 * ((q : ℝ) - 1) ^ 3)) + G * E8 T q * Kc T qs := by ring
    rw [e]
    linarith

/-- **The third-moment constant beyond `2^25`**: for every strictly increasing list of primes
larger than `2^25`, `K(l) ≤ 1349 / 10^18` (from `NDCS.tail_beyond`). -/
theorem Kc_beyond (T : ℕ → ℕ) (l : List ℕ) (hs : l.Pairwise (· < ·))
    (hp : ∀ q ∈ l, q.Prime ∧ 2 ^ 25 < q) : Kc T l ≤ 1349 / 10 ^ 18 := by
  have h := Kc_beyond_aux T l hs hp 1 zero_le_one fun q _ => one_le_growth q
  have ht := tail_beyond l.toFinset (fun q hq => hp q (List.mem_toFinset.mp hq)) 1 1
    (by norm_num) (by norm_num)
  simp only [one_pow, mul_one, one_mul] at ht h
  linarith

/-! ## Assembly of the continuation beyond the kernel -/

/-- **The tail beyond the kernel stages.** Let `l₁` be the kernel stages (`p_{N+1}, …, p_J`),
`l₂` any list of numbers `≥ 3` containing the true stages `l₂'` between `p_J` and `2^25` as a
sublist, and `l₃` the stages beyond `2^25` (increasing primes). For an input law with weights `w`
on values `x ≥ 0` (in the certificate `x = h 2^{J'}`) whose third moment is at most `h³ M₀`, and an
integer `m₀ ≥ W M₀`, the expected cost of all stages is at most the expected kernel cost plus
`h³ (s + m · 1349/10^18)`, with `(m, s) = tailRun W l₂ (momRun W l₁ m₀) 0`. -/
theorem continuation_tail (T : ℕ → ℕ) {W : ℕ} (hW : 0 < W) (l₁ l₂ l₂' l₃ : List ℕ)
    (h₁ : Stages3 l₁) (h₂ : Stages3 l₂) (hsub : l₂'.Sublist l₂)
    (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    {ι : Type*} (S : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (hx : ∀ i ∈ S, 0 ≤ x i)
    (h M₀ : ℝ) (hh : 0 ≤ h) (hM₀ : 0 ≤ M₀) (hmom : ∑ i ∈ S, w i * x i ^ 3 ≤ h ^ 3 * M₀)
    (m₀ : ℕ) (hm₀ : (W : ℝ) * M₀ ≤ m₀) :
    (W : ℝ) * ∑ i ∈ S, w i * cost T (l₁ ++ (l₂' ++ l₃)) (x i)
      ≤ (W : ℝ) * ∑ i ∈ S, w i * cost T l₁ (x i)
        + h ^ 3 * ((tailRun W l₂ (momRun W l₁ m₀) 0).2
          + (tailRun W l₂ (momRun W l₁ m₀) 0).1 * (1349 / 10 ^ 18)) := by
  have hs₂ : Stages l₂ := h₂.stages
  have hs₂' : Stages l₂' := fun q hq => hs₂ q (hsub.subset hq)
  have hs₃ : Stages l₃ := fun q hq => by have := (h₃p q hq).2; omega
  have hsr : Stages (l₂' ++ l₃) := by
    intro q hq; rw [List.mem_append] at hq; rcases hq with hq | hq
    · exact hs₂' q hq
    · exact hs₃ q hq
  set C := Kc T l₂ + mom T l₂ * (1349 / 10 ^ 18) with hC
  have hK : Kc T (l₂' ++ l₃) ≤ C := by
    rw [Kc_append]
    have h1 := Kc_sublist T hsub hs₂
    have h2 := mom_sublist T hsub hs₂
    have h3 := Kc_beyond T l₃ h₃ h₃p
    have h4 := Kc_nonneg T l₃ hs₃
    have h5 := mom_ge_one T l₂' hs₂'
    nlinarith
  have hKn : 0 ≤ Kc T (l₂' ++ l₃) := Kc_nonneg T _ hsr
  have hm1 := mom_ge_one T l₁ h₁.stages
  -- pointwise bound
  have hpt : ∀ i ∈ S, w i * cost T (l₁ ++ (l₂' ++ l₃)) (x i)
      ≤ w i * cost T l₁ (x i) + C * mom T l₁ * (w i * x i ^ 3) := by
    intro i hi
    have h1 := cost_append_le T (l₂' ++ l₃) hsr l₁ h₁.stages (x i) (hx i hi)
    have hx3 : 0 ≤ x i ^ 3 := pow_nonneg (hx i hi) 3
    have h2 : Kc T (l₂' ++ l₃) * x i ^ 3 * mom T l₁ ≤ C * mom T l₁ * x i ^ 3 := by
      have := mul_le_mul_of_nonneg_right hK (mul_nonneg hx3 (by linarith : (0 : ℝ) ≤ mom T l₁))
      nlinarith
    have := mul_le_mul_of_nonneg_left (h1.trans (by linarith : _ ≤ cost T l₁ (x i)
      + C * mom T l₁ * x i ^ 3)) (hw i hi)
    nlinarith
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum] at hsum
  -- the programs
  set M₁ := M₀ * mom T l₁
  have hM₁ : 0 ≤ M₁ := by positivity
  have hmJ := momRun_sound T hW l₁ h₁ M₀ m₀ hM₀ hm₀
  obtain ⟨hA, hB⟩ := tailRun_sound T hW l₂ h₂ M₁ (momRun W l₁ m₀) 0 hM₁ hmJ
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hCn : 0 ≤ C := le_trans hKn hK
  have hfinal : (W : ℝ) * (C * mom T l₁ * (h ^ 3 * M₀))
      ≤ h ^ 3 * ((tailRun W l₂ (momRun W l₁ m₀) 0).2
          + (tailRun W l₂ (momRun W l₁ m₀) 0).1 * (1349 / 10 ^ 18)) := by
    have e : (W : ℝ) * (C * mom T l₁ * (h ^ 3 * M₀))
        = h ^ 3 * (W * (M₁ * Kc T l₂) + W * (M₁ * mom T l₂) * (1349 / 10 ^ 18)) := by
      simp only [hC, M₁]; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast at hB
    nlinarith
  have hmid : (W : ℝ) * (C * mom T l₁ * ∑ i ∈ S, w i * x i ^ 3)
      ≤ (W : ℝ) * (C * mom T l₁ * (h ^ 3 * M₀)) := by
    apply mul_le_mul_of_nonneg_left _ hWR.le
    exact mul_le_mul_of_nonneg_left hmom (by positivity)
  have := mul_le_mul_of_nonneg_left hsum hWR.le
  nlinarith

/-! ## Kernel evaluation of short prefixes

The values come from `verify_general.py`. The first three are the loop of `kernel()` over the last
1, 3 and 10 stages `p_{J-n+1}, …, p_J` (`J = 200000`, `p_J = 2750159`, `W = 10^42`). The fourth is the
`m3` update with the cost `⌈32 m/(27(q-1)^3)⌉` on the five primes after `p_J`. The last is
`tail_value(5, 16, f)` on the table after three stages.

Measured kernel time, with the module compiled and imported, grows roughly linearly at about 5.5 ms
per stage of `krun`: 10 ms for 1 stage, 31 ms for 3, 57 ms for 10 and 223 ms for 40. At that rate
the 197 500 stages of the continuation take about 18 minutes, split into lemmas with
`krun_append`. -/

example : krun (10 ^ 42) [2750159] (List.replicate 25 0) =
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,525113829823595589780659874814465205271843,2050227659647191179561319749628930410543686,5100455319294382359122639499257860821087371,12200910638588764718245278998515721642174741] := by decide +kernel

example : krun (10 ^ 42) [2750123,2750131,2750159] (List.replicate 25 0) =
    [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2429,9180015286263238,100984693018858480301258,486013408682607394104790020578,1145662974870894247372324315598943195,1575380308791626622457385486348941394962279,6150760617584178779213716036171819123237907,15301523416884461511129151420427796080704930,36603042470333012978120603498598576098931451] := by decide +kernel

example : krun (10 ^ 42) [2749919,2749921,2749991,2750021,2750029,2750053,2750071,2750123,2750131,2750159] (List.replicate 25 0) =
    [9,9,9,9,9,9,9,9,9,9,9,9,9,9,29,37318082,53566857822821,61260434785991322107,54540520081744606145800705,36455909784993455890679937912253,17186891766430782064854665760630127610,5251838191204043681116929618920319527174103,20503676382477508253057362551172165649109902,51007385492118275563427994448915285000454838,122014705529632348618053743879296412556757022] := by decide +kernel

example : tailRun (10 ^ 42) [2750161,2750171,2750177,2750197,2750201] (10 ^ 42) 0 = (1000025453162653064905308587442175408455741, 284889925941985777005803) := by decide +kernel

example : tailValue [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2429,9180015286263238,100984693018858480301258,486013408682607394104790020578,1145662974870894247372324315598943195,1575380308791626622457385486348941394962279,6150760617584178779213716036171819123237907,15301523416884461511129151420427796080704930,36603042470333012978120603498598576098931451] 24 5 16 = 121503427909171612670057731088 := by decide +kernel

end Continuation

end NDCS
