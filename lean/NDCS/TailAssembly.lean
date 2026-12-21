/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Assembling the analytic tail beyond `2^25`

This file puts together the pieces of the analytic tail (ROADMAP item 5) for the primes beyond `2^25`.

* `piY_moment_le_15`, `piY_moment_le_15_of_ge`: for the paper's dominating variable `Y_q` at a prime
  `q` (`a = 2/q`, `x = 1/q`, `NDCS/Dyadic.lean`) we have `E 8^{Y_q} ≤ 1 + 15/q` as soon as `q ≥ 64`,
  in particular for `q > 2^25`. This is the factor `1 + c/p` with `c = 15` of `NDCS/BlockTail.lean`.
* `Ex_prod`, `Ex_prod_cube`: multiplicativity of the expectation `Ex` of `NDCS/Majorize.lean` over
  independent coordinates: the expectation of `∏_i g_i(v_i)` is `∏_i E g_i`. With `g_i(t) = t^3` and
  `val i y = 2^y` this gives `E 8^{∑ Y_i} = ∏ E 8^{Y_i}` for independent `Y_i`, i.e. the third moment
  of the dyadic majorant at a stage is the product of the one-prime moments. `prod_le_growth` then
  bounds the product over the primes in `(2^25, q)` by `M₀ · growth 15 25 q` once each one-prime
  factor is at most `1 + 15/p`.
* `ratio_lt_one`, `blockTerm_div_le`: explicit numerics for `c = 15`, `m₀ = 25`:
  `ρ = exp(30/26)/4 < 0.7926 < 1` and `blockTerm 15 25 25 / (1 - ρ) ≤ 1.138 · 10^{-15}`.
* `tail_beyond`: **the tail.** For every finite set `S` of primes `q > 2^25`,
  `∑_{q ∈ S} (32/27) h³ M₀ growth(15, 25, q) / (q - 1)^3 ≤ h³ M₀ · 1349/10^18`.
  Here `(32/27) x³/(q-1)³` is the third-moment bound of the cost at stage `q`
  (`NDCS.pos_div_le_cube` with `d = q - 1`), `h³ M₀` is the third moment carried into `2^25`, and
  `growth 15 25 q` its growth from `2^25` to `q`. The final glue will apply this theorem to the set of
  primes beyond `2^25` that occur as stages.

For comparison, the paper bounds the tail beyond `J = 200000` (using Dusart's bound) by
`h³ M₃(J) / (1000 J²) = 2.5 · 10^{-14} h³ M₃(J)`. The constant here, `1.349 · 10^{-15}`, is about
`0.054` of `2.5 · 10^{-14}`; the remaining part between `p_J` and `2^25` is handled by the exact primes.
-/
import NDCS.BlockTail
import NDCS.Dyadic
import NDCS.Majorize
import Mathlib.Analysis.Complex.ExponentialBounds

namespace NDCS

open Finset Real

/-! ## The one-prime third moment -/

/-- **`E 8^{Y_q} ≤ 1 + 15/q` for `q ≥ 64`.** The paper's law `Y_q` with `a = 2/q`, `x = 1/q`. -/
theorem piY_moment_le_15 (q : ℝ) (hq : 64 ≤ q) (R : ℕ) :
    ∑ y ∈ range (R + 1), piY (2 / q) (1 / q) R y * (8 : ℝ) ^ y ≤ 1 + 15 / q := by
  have hq0 : 0 < q := by linarith
  have hx0 : 0 < 1 / q := by positivity
  have hx64 : 1 / q ≤ 1 / 64 := by
    rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith
  have hx1 : 1 / q < 1 := by linarith
  have hx8 : 8 * (1 / q) ^ 2 < 1 := by nlinarith
  refine (piY_moment_le (2 / q) (1 / q) (by positivity) hx0 hx1 hx8 R).trans ?_
  set x := 1 / q with hxdef
  have hT : 4 * x / ((1 - x) * (1 - 8 * x ^ 2)) ≤ 1 / 14 := by
    have hden : 0 < (1 - x) * (1 - 8 * x ^ 2) := mul_pos (by linarith) (by linarith)
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg x, mul_pos hx0 hx0]
  have h2q : 7 * (2 / q) = 14 / q := by ring
  rw [h2q]
  have h14 : 0 ≤ 14 / q := by positivity
  have := mul_le_mul_of_nonneg_left (add_le_add_left hT 1) h14
  have heq : 14 / q * (1 + 1 / 14) = 15 / q := by ring
  linarith

/-- The same bound for the primes beyond `2^25`. -/
theorem piY_moment_le_15_of_ge (q : ℕ) (hq : 2 ^ 25 < q) (R : ℕ) :
    ∑ y ∈ range (R + 1), piY (2 / (q : ℝ)) (1 / (q : ℝ)) R y * (8 : ℝ) ^ y ≤ 1 + 15 / (q : ℝ) := by
  apply piY_moment_le_15
  have : (64 : ℕ) ≤ q := by
    have : (64 : ℕ) ≤ 2 ^ 25 := by norm_num
    omega
  exact_mod_cast this

/-! ## Multiplicativity over independent coordinates -/

section ex

variable (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ) (g : ℕ → ℝ → ℝ)

/-- The one-dimensional expectation of `g i` under the law of coordinate `i`. -/
def Ex1 (i : ℕ) : ℝ := ∑ b ∈ range (B i), π i b * g i (val i b)

/-- Integrating the first `K` coordinates of `∏_{i<N} g_i(v_i)` (`K ≤ N`) replaces the first `K`
factors by their expectations. -/
theorem Ex_prod_aux (N : ℕ) :
    ∀ K, K ≤ N → ∀ v, Ex π B val K (fun v' => ∏ i ∈ range N, g i (v' i)) v
      = (∏ i ∈ range K, Ex1 π B val g i) * ∏ i ∈ Ico K N, g i (v i)
  | 0, _, v => by
    show (∏ i ∈ range N, g i (v i)) = _
    rw [range_zero, prod_empty, one_mul, range_eq_Ico]
  | K + 1, hK, v => by
    simp only [Ex]
    have hupd : ∀ b, ∏ i ∈ Ico K N, g i (Function.update v K (val K b) i)
        = g K (val K b) * ∏ i ∈ Ico (K + 1) N, g i (v i) := by
      intro b
      rw [prod_eq_prod_Ico_succ_bot (by omega), Function.update_self]
      congr 1
      apply prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (by rw [mem_Ico] at hi; omega)]
    simp only [Ex_prod_aux N K (by omega), hupd]
    rw [prod_range_succ, Ex1, mul_sum, sum_mul]
    apply sum_congr rfl
    intro b _
    ring

/-- **Multiplicativity.** The expectation over the independent coordinates `0, …, K-1` of
`∏_{i<K} g_i(v_i)` is the product of the one-dimensional expectations. -/
theorem Ex_prod (K : ℕ) (v : ℕ → ℝ) :
    Ex π B val K (fun v' => ∏ i ∈ range K, g i (v' i)) v = ∏ i ∈ range K, Ex1 π B val g i := by
  rw [Ex_prod_aux π B val g K K le_rfl v, Ico_self, prod_empty, mul_one]

/-- **The third moment of a product.** For dyadic values `val i y = 2^y`,
`E ∏_{i<K} v_i^3 = ∏_{i<K} E 8^{Y_i}`, that is `E 8^{∑ Y_i} = ∏ E 8^{Y_i}`. -/
theorem Ex_prod_cube (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (K : ℕ) (v : ℕ → ℝ) :
    Ex π B (fun _ y => (2 : ℝ) ^ y) K (fun v' => ∏ i ∈ range K, v' i ^ 3) v
      = ∏ i ∈ range K, ∑ y ∈ range (B i), π i y * (8 : ℝ) ^ y := by
  rw [Ex_prod π B (fun _ y => (2 : ℝ) ^ y) (fun _ t => t ^ 3) K v]
  apply prod_congr rfl
  intro i _
  apply sum_congr rfl
  intro y _
  show π i y * ((2 : ℝ) ^ y) ^ 3 = _
  rw [← pow_mul, mul_comm y 3, pow_mul]
  norm_num

end ex

/-- If each one-prime moment `f p` lies in `[0, 1 + 15/p]`, the product over the primes in
`(2^25, q)` is at most `growth 15 25 q`. -/
theorem prod_le_growth (q : ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ (Ioo (2 ^ 25) q).filter Nat.Prime, 0 ≤ f p ∧ f p ≤ 1 + 15 / (p : ℝ)) :
    ∏ p ∈ (Ioo (2 ^ 25) q).filter Nat.Prime, f p ≤ growth 15 25 q :=
  prod_le_prod (fun p hp => (hf p hp).1) (fun p hp => (hf p hp).2)

/-! ## Numerics for `c = 15`, `m₀ = 25` -/

/-- `exp (1/5) ≤ 1.22140334`. -/
theorem exp_fifth_le : exp (1 / 5) ≤ 1.22140334 := by
  have h := Real.exp_bound' (x := 1 / 5) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  refine h.trans ?_
  simp only [sum_range_succ, sum_range_zero, Nat.factorial]
  norm_num

/-- `exp (2/13) ≤ 1.16632` (true value `1.166311…`). -/
theorem exp_two_thirteenth_le : exp (2 / 13) ≤ 1.16632 := by
  have h := Real.exp_bound' (x := 2 / 13) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  refine h.trans ?_
  simp only [sum_range_succ, sum_range_zero, Nat.factorial]
  norm_num

/-- `exp (6/5) ≤ 3.3202`. -/
theorem exp_six_fifths_le : exp (6 / 5) ≤ 3.3202 := by
  have : exp (6 / 5) = exp 1 * exp (1 / 5) := by rw [← exp_add]; norm_num
  rw [this]
  have h1 := exp_one_lt_d9
  have h2 := exp_fifth_le
  have := mul_le_mul h1.le h2 (exp_pos _).le (by norm_num)
  linarith

/-- `exp (30/26) ≤ 3.1704` (true value `3.17036…`). -/
theorem exp_thirty_twentysixth_le : exp (2 * 15 / ((25 : ℕ) + 1 : ℝ)) ≤ 3.1704 := by
  have : exp (2 * 15 / ((25 : ℕ) + 1 : ℝ)) = exp 1 * exp (2 / 13) := by rw [← exp_add]; norm_num
  rw [this]
  have := mul_le_mul exp_one_lt_d9.le exp_two_thirteenth_le (exp_pos _).le (by norm_num)
  linarith

/-- **The ratio is below one**: `ρ = exp(30/26)/4 ≤ 0.7926 < 1`, the hypothesis of
`NDCS.sum_blockTerm_le` for `c = 15`, `m₀ = 25`. -/
theorem ratio_lt_one : exp (2 * 15 / ((25 : ℕ) + 1 : ℝ)) / 4 < 1 := by
  have := exp_thirty_twentysixth_le
  linarith

/-- The first block term: `blockTerm 15 25 25 = exp(6/5) / (25 · 2^49)`. -/
theorem blockTerm_first : blockTerm 15 25 25 = 2 ^ 26 / 25 * exp (6 / 5) / 8 ^ 25 := by
  rw [blockTerm, expo, Icc_self, sum_singleton]
  norm_num

/-- **Explicit geometric bound**: `blockTerm 15 25 25 / (1 - ρ) ≤ 11380 / 10^19`. -/
theorem blockTerm_div_le :
    blockTerm 15 25 25 / (1 - exp (2 * 15 / ((25 : ℕ) + 1 : ℝ)) / 4) ≤ 11380 / 10 ^ 19 := by
  rw [blockTerm_first]
  have h1 := exp_six_fifths_le
  have h2 := exp_thirty_twentysixth_le
  have hpos : 0 < 1 - exp (2 * 15 / ((25 : ℕ) + 1 : ℝ)) / 4 := by linarith
  rw [div_le_iff₀ hpos]
  norm_num at h1 h2 ⊢
  nlinarith [exp_pos (6 / 5)]

/-! ## The tail -/

/-- **The analytic tail beyond `2^25`.** For every finite set `S` of primes larger than `2^25`, every
`h ≥ 0` and every `M₀ ≥ 0`,
`∑_{q ∈ S} (32/27) h³ M₀ growth(15, 25, q) / (q - 1)^3 ≤ h³ M₀ · 1349 / 10^18`. -/
theorem tail_beyond (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ 2 ^ 25 < q) (h M₀ : ℝ) (hh : 0 ≤ h)
    (hM : 0 ≤ M₀) :
    ∑ q ∈ S, 32 / 27 * h ^ 3 * M₀ * growth 15 25 q / ((q : ℝ) - 1) ^ 3
      ≤ h ^ 3 * M₀ * (1349 / 10 ^ 18) := by
  set M := S.sup id
  have hsub : S ⊆ (Ioc (2 ^ 25) (2 ^ M)).filter Nat.Prime := by
    intro q hq
    rw [mem_filter, mem_Ioc]
    have hle : q ≤ M := le_sup (f := id) hq
    have : M < 2 ^ M := Nat.lt_two_pow_self
    exact ⟨⟨(hS q hq).2, by omega⟩, (hS q hq).1⟩
  have hK : 0 ≤ 32 / 27 * h ^ 3 * M₀ := by positivity
  have hterm : ∀ q, 32 / 27 * h ^ 3 * M₀ * growth 15 25 q / ((q : ℝ) - 1) ^ 3
      = 32 / 27 * h ^ 3 * M₀ * (growth 15 25 q / ((q : ℝ) - 1) ^ 3) := fun q => by ring
  have hnn : ∀ q ∈ (Ioc (2 ^ 25) (2 ^ M)).filter Nat.Prime, 0 ≤ growth 15 25 q / ((q : ℝ) - 1) ^ 3 := by
    intro q hq
    have hq1 : (2 : ℝ) ≤ q := by
      have := (mem_Ioc.mp (mem_filter.mp hq).1).1
      have : (2 : ℕ) ≤ q := by have : (2 : ℕ) ≤ 2 ^ 25 := by norm_num
                               omega
      exact_mod_cast this
    have hg : 0 ≤ growth 15 25 q :=
      prod_nonneg (fun p _ => le_trans zero_le_one (one_le_factor 15 (by norm_num) p))
    have : 0 ≤ (q : ℝ) - 1 := by linarith
    exact div_nonneg hg (pow_nonneg this 3)
  calc ∑ q ∈ S, 32 / 27 * h ^ 3 * M₀ * growth 15 25 q / ((q : ℝ) - 1) ^ 3
      = 32 / 27 * h ^ 3 * M₀ * ∑ q ∈ S, growth 15 25 q / ((q : ℝ) - 1) ^ 3 := by
        rw [mul_sum]; exact sum_congr rfl (fun q _ => hterm q)
    _ ≤ 32 / 27 * h ^ 3 * M₀
          * ∑ q ∈ (Ioc (2 ^ 25) (2 ^ M)).filter Nat.Prime, growth 15 25 q / ((q : ℝ) - 1) ^ 3 :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => hnn q hq)) hK
    _ ≤ 32 / 27 * h ^ 3 * M₀ * ∑ m ∈ Ico 25 M, blockTerm 15 25 m :=
        mul_le_mul_of_nonneg_left (tail_le_blocks 15 (by norm_num) 25 M (by norm_num)) hK
    _ ≤ 32 / 27 * h ^ 3 * M₀
          * (blockTerm 15 25 25 / (1 - exp (2 * 15 / ((25 : ℕ) + 1 : ℝ)) / 4)) :=
        mul_le_mul_of_nonneg_left
          (sum_blockTerm_le 15 (by norm_num) 25 M (by norm_num) ratio_lt_one) hK
    _ ≤ 32 / 27 * h ^ 3 * M₀ * (11380 / 10 ^ 19) := mul_le_mul_of_nonneg_left blockTerm_div_le hK
    _ ≤ h ^ 3 * M₀ * (1349 / 10 ^ 18) := by
        have : 0 ≤ h ^ 3 * M₀ := by positivity
        nlinarith

end NDCS
