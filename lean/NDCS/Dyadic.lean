/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 4.2: the one-dimensional dyadic comparison

Let `F` lie below its chords and be nondecreasing on `[1, 2^R]`. Between consecutive powers of two, `F`
lies below the chord, so
`F v ≤ F 1 + ∑_{r<R} (F(2^{r+1}) - F(2^r)) θ_r(v)`, where `θ_r(v) = min(1, (v - 2^r)₊ / 2^r)` is the
fraction of `[2^r, 2^{r+1}]` lying below `v`. For `v = 2^y` this is an equality with
`θ_r(2^y) = 1[r < y]`. Since the increments are nonnegative, the expectation of `F(1 + X)` is at most
that of `F(2^Y)` as soon as `E θ_r(1 + X) ≤ Pr(Y ≥ r + 1)` for every `r < R`. This is the comparison
that the paper obtains by rounding `1 + X` to adjacent powers of two and enlarging the result.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import NDCS.Alignment
import NDCS.Majorize

namespace NDCS

open Finset

/-- The fraction of `[2^r, 2^{r+1}]` lying below `v`. -/
noncomputable def theta (r : ℕ) (v : ℝ) : ℝ := min 1 (pos (v - 2 ^ r) / 2 ^ r)

theorem theta_nonneg (r : ℕ) (v : ℝ) : 0 ≤ theta r v :=
  le_min zero_le_one (div_nonneg (pos_nonneg _) (by positivity))

theorem theta_le_one (r : ℕ) (v : ℝ) : theta r v ≤ 1 := min_le_left _ _

theorem theta_of_le {r : ℕ} {v : ℝ} (h : v ≤ 2 ^ r) : theta r v = 0 := by
  simp [theta, pos, max_eq_right (by linarith : v - 2 ^ r ≤ 0)]

theorem theta_of_ge {r : ℕ} {v : ℝ} (h : 2 ^ (r + 1) ≤ v) : theta r v = 1 := by
  have h2 : (2 : ℝ) ^ (r + 1) = 2 * 2 ^ r := by ring
  have hp : (0 : ℝ) < 2 ^ r := by positivity
  apply min_eq_left
  rw [pos, max_eq_left (by linarith), le_div_iff₀ hp]
  linarith

theorem theta_mid {r : ℕ} {v : ℝ} (h1 : 2 ^ r ≤ v) (h2 : v ≤ 2 ^ (r + 1)) :
    theta r v = (v - 2 ^ r) / 2 ^ r := by
  have h2' : (2 : ℝ) ^ (r + 1) = 2 * 2 ^ r := by ring
  have hp : (0 : ℝ) < 2 ^ r := by positivity
  rw [theta, pos, max_eq_left (by linarith)]
  apply min_eq_right
  rw [div_le_iff₀ hp]
  linarith

theorem theta_pow (r y : ℕ) : theta r ((2 : ℝ) ^ y) = if r < y then 1 else 0 := by
  split_ifs with h
  · exact theta_of_ge (pow_le_pow_right₀ (by norm_num) h)
  · exact theta_of_le (pow_le_pow_right₀ (by norm_num) (not_lt.mp h))

section interp

variable (F : ℝ → ℝ)

/-- The increments of `F` along the powers of two. -/
def incr (r : ℕ) : ℝ := F (2 ^ (r + 1)) - F (2 ^ r)

theorem sum_incr (n : ℕ) : ∑ r ∈ range n, incr F r = F (2 ^ n) - F 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, incr]; ring

/-- **Dyadic interpolation.** -/
theorem le_interp (R : ℕ) (hF : ChordMono F 1 (2 ^ R)) :
    ∀ n, n ≤ R → ∀ v, 1 ≤ v → v ≤ 2 ^ n →
      F v ≤ F 1 + ∑ r ∈ range n, incr F r * theta r v := by
  intro n
  induction n with
  | zero =>
    intro _ v h1 h2
    simp only [pow_zero] at h2
    rw [le_antisymm h2 h1]
    simp
  | succ n ih =>
    intro hn v h1 h2
    rw [sum_range_succ]
    by_cases hv : v ≤ 2 ^ n
    · rw [theta_of_le hv, mul_zero, add_zero]
      exact ih (by omega) v h1 hv
    · push Not at hv
      have hlt : ∀ r ∈ range n, theta r v = 1 := by
        intro r hr
        rw [mem_range] at hr
        exact theta_of_ge (le_trans (pow_le_pow_right₀ (by norm_num) hr) hv.le)
      rw [sum_congr rfl (fun r hr => by rw [hlt r hr, mul_one]), sum_incr, theta_mid hv.le h2]
      have hp : (0 : ℝ) < 2 ^ n := by positivity
      have h1n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hR : (2 : ℝ) ^ (n + 1) ≤ 2 ^ R := pow_le_pow_right₀ (by norm_num) hn
      have hch := hF.1 (2 ^ n) v (2 ^ (n + 1)) h1n hv.le h2 hR
        (by rw [pow_succ]; linarith)
      have hd : (2 : ℝ) ^ (n + 1) - 2 ^ n = 2 ^ n := by ring
      rw [hd] at hch
      simp only [incr]
      linarith

theorem pow_eq_interp (R y : ℕ) (hy : y ≤ R) :
    F (2 ^ y) = F 1 + ∑ r ∈ range R, incr F r * (if r < y then 1 else 0) := by
  have : ∑ r ∈ range R, incr F r * (if r < y then 1 else 0) = ∑ r ∈ range y, incr F r := by
    rw [← sum_range_add_sum_Ico _ hy]
    have h0 : ∑ r ∈ Ico y R, incr F r * (if r < y then 1 else 0) = 0 :=
      sum_eq_zero (fun r hr => by rw [mem_Ico] at hr; simp [not_lt.mpr hr.1])
    rw [h0, add_zero]
    exact sum_congr rfl (fun r hr => by rw [mem_range] at hr; simp [hr])
  rw [this, sum_incr]
  ring

end interp

/-- **The one-dimensional dyadic comparison.** -/
theorem dyadic_compare (R : ℕ) (πX : ℕ → ℝ) (BX : ℕ) (πY : ℕ → ℝ) (BY : ℕ)
    (hπX : ∀ b ∈ range BX, 0 ≤ πX b)
    (hX1 : ∑ b ∈ range BX, πX b = 1) (hY1 : ∑ b ∈ range BY, πY b = 1)
    (hXR : ∀ b ∈ range BX, (1 : ℝ) + b ≤ 2 ^ R) (hYR : BY ≤ R + 1)
    (htail : ∀ r < R, ∑ b ∈ range BX, πX b * theta r (1 + b)
      ≤ ∑ y ∈ range BY, πY y * (if r < y then 1 else 0))
    (F : ℝ → ℝ) (hF : ChordMono F 1 (2 ^ R)) :
    ∑ b ∈ range BX, πX b * F (1 + b) ≤ ∑ y ∈ range BY, πY y * F (2 ^ y) := by
  have hinc : ∀ r ∈ range R, 0 ≤ incr F r := by
    intro r hr
    rw [mem_range] at hr
    have h1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ r ≤ 2 ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ r)
    have h3 : (2 : ℝ) ^ (r + 1) ≤ 2 ^ R := pow_le_pow_right₀ (by norm_num) hr
    simp only [incr]
    linarith [hF.2 _ _ h1 h2 h3]
  calc ∑ b ∈ range BX, πX b * F (1 + b)
      ≤ ∑ b ∈ range BX, πX b * (F 1 + ∑ r ∈ range R, incr F r * theta r (1 + b)) := by
        apply sum_le_sum
        intro b hb
        apply mul_le_mul_of_nonneg_left _ (hπX b hb)
        exact le_interp F R hF R le_rfl _ (by linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)])
          (hXR b hb)
    _ = F 1 + ∑ r ∈ range R, incr F r * ∑ b ∈ range BX, πX b * theta r (1 + b) := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hX1, one_mul, mul_sum]
        rw [sum_comm]
        apply congrArg
        apply sum_congr rfl; intro r _; apply sum_congr rfl; intro b _; ring
    _ ≤ F 1 + ∑ r ∈ range R, incr F r * ∑ y ∈ range BY, πY y * (if r < y then 1 else 0) := by
        apply add_le_add le_rfl
        apply sum_le_sum
        intro r hr
        exact mul_le_mul_of_nonneg_left (htail r (mem_range.mp hr)) (hinc r hr)
    _ = ∑ y ∈ range BY, πY y * (F 1 + ∑ r ∈ range R, incr F r * (if r < y then 1 else 0)) := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hY1, one_mul, mul_sum]
        rw [sum_comm (s := range R)]
        apply congrArg
        apply sum_congr rfl; intro y _; apply sum_congr rfl; intro r _; ring
    _ = ∑ y ∈ range BY, πY y * F (2 ^ y) := by
        apply sum_congr rfl
        intro y hy
        rw [pow_eq_interp F R y (by rw [mem_range] at hy; omega)]

/-! ## The laws of the paper

The replacement variable `X` at a prime `i` has tail `Pr(X ≥ c) ≤ a x^{c-1}` for `c ≥ 1`, where
`x = 1/i`. The dominating variable `Y` has `Pr(Y ≥ 1) = a` and
`Pr(Y ≥ s + 2) = a x^{2s+1} / (2(1 - x))`, which is the paper's `a / (2(i-1)) i^{-2s}`. We truncate `Y`
at `R`, which is harmless because `1 + X ≤ 2^R`. -/

section laws

variable (uX : ℕ → ℝ) (BX : ℕ)

/-- `E (1 + X - m)₊` is the sum of the tail from `m` on. -/
theorem pos_expect (hanti : Antitone uX) (hnn : ∀ b, 0 ≤ uX b) (hB : uX BX = 0) (m : ℕ) :
    ∑ b ∈ range BX, (uX b - uX (b + 1)) * pos (1 + b - m) = ∑ c ∈ Ico m BX, uX c := by
  have hcount : ∀ b ∈ range BX, pos (1 + b - m) = ∑ c ∈ Ico m BX, (if c ≤ b then (1 : ℝ) else 0) := by
    intro b hb
    rw [mem_range] at hb
    by_cases hmb : m ≤ b + 1
    · rw [← sum_Ico_consecutive _ hmb (show b + 1 ≤ BX by omega)]
      have h1 : ∑ c ∈ Ico m (b + 1), (if c ≤ b then (1 : ℝ) else 0) = ((b + 1 - m : ℕ) : ℝ) := by
        rw [sum_congr rfl (fun c hc => if_pos (by rw [mem_Ico] at hc; omega)), sum_const,
          Nat.card_Ico, nsmul_eq_mul, mul_one]
      have h2 : ∑ c ∈ Ico (b + 1) BX, (if c ≤ b then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero (fun c hc => by rw [mem_Ico] at hc; rw [if_neg (by omega)])
      rw [h1, h2, add_zero, Nat.cast_sub hmb, pos, max_eq_left (by
        have : (m : ℝ) ≤ b + 1 := by exact_mod_cast hmb
        linarith)]
      push_cast; ring
    · rw [sum_eq_zero (fun c hc => by rw [mem_Ico] at hc; rw [if_neg (by omega)])]
      rw [pos, max_eq_right]
      have : (b : ℝ) + 1 < m := by exact_mod_cast (not_le.mp hmb)
      linarith
  rw [sum_congr rfl (fun b hb => by rw [hcount b hb])]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [← tail_sum uX hanti hnn BX hB c]
  apply sum_congr rfl
  intro b _
  split_ifs <;> ring

/-- `θ_r(v) ≤ (v - 2^r)₊ / 2^r`. -/
theorem theta_le (r : ℕ) (v : ℝ) : theta r v ≤ pos (v - 2 ^ r) / 2 ^ r := min_le_right _ _

theorem theta_zero_nat (b : ℕ) : theta 0 (1 + b) = if 1 ≤ b then 1 else 0 := by
  split_ifs with h
  · apply theta_of_ge
    have : (1 : ℝ) ≤ b := by exact_mod_cast h
    norm_num; linarith
  · apply theta_of_le
    have : b = 0 := by omega
    subst this; norm_num

variable (hanti : Antitone uX) (hnn : ∀ b, 0 ≤ uX b) (hB : uX BX = 0)
include hanti hnn hB

/-- `E θ_0(1 + X) = Pr(X ≥ 1)`. -/
theorem expect_theta_zero :
    ∑ b ∈ range BX, (uX b - uX (b + 1)) * theta 0 (1 + b) = uX 1 := by
  rw [← tail_sum uX hanti hnn BX hB 1]
  apply sum_congr rfl
  intro b _
  rw [theta_zero_nat]
  split_ifs <;> ring

/-- `E θ_r(1 + X)` for `r = s + 1` is at most `a x^{2s+1} / (2(1 - x))`. -/
theorem expect_theta_succ (a x : ℝ) (ha : 0 ≤ a) (hx0 : 0 < x) (hx1 : x < 1)
    (htail : ∀ c, 1 ≤ c → x * uX c ≤ a * x ^ c) (s : ℕ) :
    ∑ b ∈ range BX, (uX b - uX (b + 1)) * theta (s + 1) (1 + b)
      ≤ a * x ^ (2 * s + 1) / (2 * (1 - x)) := by
  have hπ : ∀ b, 0 ≤ uX b - uX (b + 1) := fun b => by linarith [hanti (Nat.le_succ b)]
  have hm : (1 : ℕ) ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
  have hp : (0 : ℝ) < 2 ^ (s + 1) := by positivity
  have h1x : 0 < 1 - x := by linarith
  calc ∑ b ∈ range BX, (uX b - uX (b + 1)) * theta (s + 1) (1 + b)
      ≤ ∑ b ∈ range BX, (uX b - uX (b + 1)) * (pos (1 + b - ((2 ^ (s + 1) : ℕ) : ℝ)) / 2 ^ (s + 1)) := by
        apply sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_left _ (hπ b)
        have := theta_le (s + 1) (1 + b)
        push_cast
        exact this
    _ = (∑ c ∈ Ico (2 ^ (s + 1)) BX, uX c) / 2 ^ (s + 1) := by
        rw [← pos_expect uX BX hanti hnn hB, sum_div]
        apply sum_congr rfl
        intro b _
        ring
    _ ≤ (a / x * (x ^ (2 ^ (s + 1)) / (1 - x))) / 2 ^ (s + 1) := by
        apply div_le_div_of_nonneg_right _ hp.le
        calc ∑ c ∈ Ico (2 ^ (s + 1)) BX, uX c
            ≤ ∑ c ∈ Ico (2 ^ (s + 1)) BX, a / x * x ^ c := by
              apply sum_le_sum
              intro c hc
              rw [mem_Ico] at hc
              rw [div_mul_eq_mul_div, le_div_iff₀ hx0, mul_comm]
              exact htail c (le_trans hm hc.1)
          _ = a / x * ∑ c ∈ Ico (2 ^ (s + 1)) BX, x ^ c := by rw [mul_sum]
          _ ≤ a / x * (x ^ (2 ^ (s + 1)) / (1 - x)) :=
              mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hx0.le hx1)
                (div_nonneg ha hx0.le)
    _ ≤ a * x ^ (2 * s + 1) / (2 * (1 - x)) := by
        have hexp : 2 * s + 2 ≤ 2 ^ (s + 1) := by
          have := Nat.lt_two_pow_self (n := s)
          rw [pow_succ]; omega
        have hpow : x ^ (2 ^ (s + 1)) ≤ x ^ (2 * s + 1) * x := by
          rw [← pow_succ]
          exact pow_le_pow_of_le_one hx0.le hx1.le hexp
        have h2 : (2 : ℝ) ≤ 2 ^ (s + 1) := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (s + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [div_le_div_iff₀ hp (by positivity)]
        have key : a / x * (x ^ (2 ^ (s + 1)) / (1 - x)) ≤ a * x ^ (2 * s + 1) / (1 - x) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hx0 h1x) h1x]
          have := mul_le_mul_of_nonneg_left hpow ha
          nlinarith [mul_nonneg ha (pow_nonneg hx0.le (2 * s + 1)), h1x]
        have hq : 0 ≤ a * x ^ (2 * s + 1) / (1 - x) := by positivity
        calc a / x * (x ^ (2 ^ (s + 1)) / (1 - x)) * (2 * (1 - x))
            ≤ a * x ^ (2 * s + 1) / (1 - x) * (2 * (1 - x)) :=
              mul_le_mul_of_nonneg_right key (by positivity)
          _ = a * x ^ (2 * s + 1) * 2 := by field_simp
          _ ≤ a * x ^ (2 * s + 1) * 2 ^ (s + 1) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg ha (pow_nonneg hx0.le _))

end laws

/-- The tail of the dominating variable `Y`. -/
noncomputable def uY (a x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | s + 2 => a * x ^ (2 * s + 1) / (2 * (1 - x))

/-- The law of `Y` truncated at `R`. -/
noncomputable def piY (a x : ℝ) (R y : ℕ) : ℝ :=
  if y < R then uY a x y - uY a x (y + 1) else uY a x y

theorem uY_anti (a x : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Antitone (uY a x) := by
  apply antitone_nat_of_succ_le
  intro n
  have h1x : 0 < 1 - x := by linarith
  match n with
  | 0 => simpa [uY] using ha1
  | 1 =>
    simp only [uY]
    rw [div_le_iff₀ (by positivity)]
    have : x ^ (2 * 0 + 1) = x := by ring
    rw [this]
    nlinarith
  | s + 2 =>
    simp only [uY]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ ha0
    exact pow_le_pow_of_le_one hx0 (by linarith) (by omega)

theorem uY_nonneg (a x : ℝ) (ha0 : 0 ≤ a) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : ∀ n, 0 ≤ uY a x n
  | 0 => by simp [uY]
  | 1 => by simpa [uY] using ha0
  | s + 2 => by simp only [uY]; have : 0 < 1 - x := by linarith
                positivity

theorem piY_tail (a x : ℝ) (R r : ℕ) (hr : r < R) :
    ∑ y ∈ range (R + 1), piY a x R y * (if r < y then 1 else 0) = uY a x (r + 1) := by
  rw [sum_range_succ]
  simp only [piY, lt_irrefl, if_false, if_pos hr, mul_one]
  have : ∑ y ∈ range R, (if y < R then uY a x y - uY a x (y + 1) else uY a x y)
        * (if r < y then (1 : ℝ) else 0)
      = ∑ y ∈ range R, (if r + 1 ≤ y then uY a x y - uY a x (y + 1) else 0) := by
    apply sum_congr rfl
    intro y hy
    rw [mem_range] at hy
    rw [if_pos hy]
    by_cases h : r < y
    · rw [if_pos h, if_pos (by omega), mul_one]
    · rw [if_neg h, if_neg (by omega), mul_zero]
  rw [this, tail_sum_aux, if_pos (by omega)]
  ring

theorem piY_sum (a x : ℝ) (R : ℕ) : ∑ y ∈ range (R + 1), piY a x R y = 1 := by
  rw [sum_range_succ]
  simp only [piY, lt_irrefl, if_false]
  have : ∑ y ∈ range R, (if y < R then uY a x y - uY a x (y + 1) else uY a x y)
      = ∑ y ∈ range R, (if 0 ≤ y then uY a x y - uY a x (y + 1) else 0) :=
    sum_congr rfl (fun y hy => by rw [mem_range] at hy; rw [if_pos hy, if_pos (Nat.zero_le y)])
  rw [this, tail_sum_aux, if_pos (Nat.zero_le R)]
  simp [uY]

theorem piY_nonneg (a x : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (R y : ℕ) :
    0 ≤ piY a x R y := by
  unfold piY
  split_ifs
  · linarith [uY_anti a x ha0 ha1 hx0 hx (Nat.le_succ y)]
  · exact uY_nonneg a x ha0 hx0 hx y

/-- **Dyadic majorization at one prime `i ≥ 3`.** If `Pr(X ≥ c) ≤ a x^{c-1}` with `x ≤ 1/2`, then for
every function below its chords and nondecreasing on `[1, 2^R]`, the expectation of `F(1 + X)` is at
most that of `F(2^Y)`, `Y` truncated at `R`. -/
theorem paper_dyadic (uX : ℕ → ℝ) (BX : ℕ) (hanti : Antitone uX) (hnn : ∀ b, 0 ≤ uX b)
    (h0 : uX 0 = 1) (hB : uX BX = 0)
    (a x : ℝ) (ha0 : 0 ≤ a) (hx0 : 0 < x) (hx : x ≤ 1 / 2)
    (htail : ∀ c, 1 ≤ c → x * uX c ≤ a * x ^ c)
    (R : ℕ) (hXR : ∀ b ∈ range BX, (1 : ℝ) + b ≤ 2 ^ R)
    (F : ℝ → ℝ) (hF : ChordMono F 1 (2 ^ R)) :
    ∑ b ∈ range BX, (uX b - uX (b + 1)) * F (1 + b)
      ≤ ∑ y ∈ range (R + 1), piY a x R y * F (2 ^ y) := by
  have hx1 : x < 1 := by linarith
  apply dyadic_compare R _ BX _ (R + 1)
    (fun b _ => by linarith [hanti (Nat.le_succ b)])
    (by rw [sum_range_sub', h0, hB]; ring)
    (piY_sum a x R) hXR le_rfl _ F hF
  intro r hr
  rw [piY_tail a x R r hr]
  match r with
  | 0 =>
    rw [expect_theta_zero uX BX hanti hnn hB]
    have := htail 1 le_rfl
    simp only [pow_one] at this
    show uX 1 ≤ a
    nlinarith
  | s + 1 =>
    exact expect_theta_succ uX BX hanti hnn hB a x ha0 hx0 hx1 htail s

/-! ## The third moment of `2^Y` -/

/-- `E 8^Y = 1 + 7 ∑_{r<R} 8^r Pr(Y ≥ r + 1)` for `Y` truncated at `R`. -/
theorem piY_moment (a x : ℝ) (R : ℕ) :
    ∑ y ∈ range (R + 1), piY a x R y * (8 : ℝ) ^ y
      = 1 + 7 * ∑ r ∈ range R, (8 : ℝ) ^ r * uY a x (r + 1) := by
  have hF : ∀ y ∈ range (R + 1), (8 : ℝ) ^ y
      = (fun v : ℝ => v ^ 3) 1 + ∑ r ∈ range R, incr (fun v : ℝ => v ^ 3) r * (if r < y then 1 else 0) := by
    intro y hy
    rw [← pow_eq_interp (fun v : ℝ => v ^ 3) R y (by rw [mem_range] at hy; omega)]
    show (8 : ℝ) ^ y = ((2 : ℝ) ^ y) ^ 3
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [sum_congr rfl (fun y hy => by rw [hF y hy])]
  simp only [mul_add, sum_add_distrib, mul_sum]
  rw [← sum_mul, piY_sum, sum_comm]
  simp only [one_pow, one_mul]
  congr 1
  apply sum_congr rfl
  intro r hr
  have := piY_tail a x R r (mem_range.mp hr)
  have hinc : incr (fun v : ℝ => v ^ 3) r = 7 * 8 ^ r := by
    simp only [incr]
    rw [← pow_mul, ← pow_mul, show (r + 1) * 3 = r * 3 + 3 by ring, pow_add,
      show (2 : ℝ) ^ (r * 3) = 8 ^ r by rw [mul_comm, pow_mul]; norm_num]
    ring
  calc ∑ y ∈ range (R + 1), piY a x R y * (incr (fun v : ℝ => v ^ 3) r * (if r < y then 1 else 0))
      = incr (fun v : ℝ => v ^ 3) r * ∑ y ∈ range (R + 1), piY a x R y * (if r < y then 1 else 0) := by
        rw [mul_sum]; apply sum_congr rfl; intro y _; ring
    _ = 7 * (8 ^ r * uY a x (r + 1)) := by rw [this, hinc]; ring

/-- **The third moment of the paper's `Y`.** With `0 ≤ a`, `0 < x` and `8x² < 1`,
`E 8^Y ≤ 1 + 7a (1 + 4x / ((1 - x)(1 - 8x²)))`. -/
theorem piY_moment_le (a x : ℝ) (ha : 0 ≤ a) (hx0 : 0 < x) (hx1 : x < 1) (hx8 : 8 * x ^ 2 < 1)
    (R : ℕ) :
    ∑ y ∈ range (R + 1), piY a x R y * (8 : ℝ) ^ y
      ≤ 1 + 7 * a * (1 + 4 * x / ((1 - x) * (1 - 8 * x ^ 2))) := by
  rw [piY_moment]
  have h1x : 0 < 1 - x := by linarith
  have h8 : 0 < 1 - 8 * x ^ 2 := by linarith
  suffices h : ∑ r ∈ range R, (8 : ℝ) ^ r * uY a x (r + 1)
      ≤ a * (1 + 4 * x / ((1 - x) * (1 - 8 * x ^ 2))) by nlinarith
  rcases R with _ | R
  · simp only [range_zero, sum_empty]; positivity
  rw [sum_range_succ']
  simp only [pow_zero, one_mul, zero_add]
  have hterm : ∀ r, (8 : ℝ) ^ (r + 1) * uY a x (r + 1 + 1)
      = a * x / (2 * (1 - x)) * 8 * (8 * x ^ 2) ^ r := by
    intro r
    simp only [uY]
    field_simp
    ring
  rw [sum_congr rfl (fun r _ => hterm r), ← mul_sum]
  have hg : ∑ i ∈ range R, (8 * x ^ 2) ^ i ≤ 1 / (1 - 8 * x ^ 2) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := R) (by positivity) hx8
    rw [← range_eq_Ico, pow_zero] at this
    exact this
  have huY1 : uY a x 1 = a := rfl
  rw [huY1]
  have hc : 0 ≤ a * x / (2 * (1 - x)) * 8 := by positivity
  calc a * x / (2 * (1 - x)) * 8 * ∑ i ∈ range R, (8 * x ^ 2) ^ i + a
      ≤ a * x / (2 * (1 - x)) * 8 * (1 / (1 - 8 * x ^ 2)) + a := by
        have := mul_le_mul_of_nonneg_left hg hc
        linarith
    _ = a * (1 + 4 * x / ((1 - x) * (1 - 8 * x ^ 2))) := by
        field_simp
        ring

end NDCS
