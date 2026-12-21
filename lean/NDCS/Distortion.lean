/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 4: the distortion construction

Start with a probability `μ₀` on a finite "core" space `Ω₀` and expose further coordinates
`Y 0, Y 1, …` one at a time (in the paper: the primes `q` in increasing order). At stage `k`, for a past
point `x`, let `C k x ⊆ Y k` be the part of the new coordinate covered at this stage and
`α = |C k x| / |Y k|` its fraction. Given `0 ≤ δ_k < 1`, the paper samples the new coordinate:

* if `α ≤ δ_k`, uniformly on the uncovered part;
* otherwise with density `1 / (1 - δ_k)` relative to uniform on the uncovered part, spreading the
  remaining mass uniformly on the covered part.

Then the past marginals are unchanged, every point of the new coordinate has conditional probability
at most `a_k = 1 / (|Y k| (1 - δ_k))`, and the covered part has probability exactly
`hit = (α - δ_k)₊ / (1 - δ_k)`.

**Criterion.** If after `K` stages every point is covered (initially or at some stage), then the
initial uncovered mass is at most the sum over the stages of the expected `hit`. This is how a total
below one rules out coverage.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NDCS

open Finset

/-! ## One stage -/

section stage

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The covered fraction `α = |C| / |Y|`. -/
noncomputable def frac (C : Finset Y) : ℝ := (C.card : ℝ) / (Fintype.card Y : ℝ)

/-- The probability of hitting the covered part: `(α - δ)₊ / (1 - δ)`. -/
noncomputable def hit (δ : ℝ) (C : Finset Y) : ℝ := max (frac C - δ) 0 / (1 - δ)

/-- The stage weights on the new coordinate. -/
noncomputable def weight (δ : ℝ) (C : Finset Y) (y : Y) : ℝ :=
  if frac C ≤ δ then (if y ∈ C then 0 else 1 / ((Fintype.card Y : ℝ) - C.card))
  else (if y ∈ C then (frac C - δ) / ((1 - δ) * C.card) else 1 / ((Fintype.card Y : ℝ) * (1 - δ)))

variable [Nonempty Y] (δ : ℝ) (C : Finset Y)

omit [DecidableEq Y] in
theorem card_pos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos

omit [DecidableEq Y] in
/-- `α ≤ δ < 1` leaves an uncovered point. -/
theorem card_lt_of_frac_le (hδ1 : δ < 1) (h : frac C ≤ δ) : (C.card : ℝ) < Fintype.card Y := by
  have hq := card_pos (Y := Y)
  unfold frac at h
  rw [div_le_iff₀ hq] at h
  nlinarith

omit [DecidableEq Y] [Nonempty Y] in
/-- `α > δ ≥ 0` forces a covered point. -/
theorem card_pos_of_lt_frac (hδ0 : 0 ≤ δ) (h : δ < frac C) : (0 : ℝ) < C.card := by
  rcases Nat.eq_zero_or_pos C.card with h0 | h0
  · exfalso; unfold frac at h; rw [h0] at h; simp at h; linarith
  · exact_mod_cast h0

omit [Nonempty Y] in
theorem weight_mem_low (h : frac C ≤ δ) {y : Y} (hy : y ∈ C) : weight δ C y = 0 := by
  simp [weight, h, hy]

omit [Nonempty Y] in
theorem weight_out_low (h : frac C ≤ δ) {y : Y} (hy : y ∉ C) :
    weight δ C y = 1 / ((Fintype.card Y : ℝ) - C.card) := by
  simp [weight, h, hy]

omit [Nonempty Y] in
theorem weight_mem_high (h : δ < frac C) {y : Y} (hy : y ∈ C) :
    weight δ C y = (frac C - δ) / ((1 - δ) * C.card) := by
  simp [weight, not_le.2 h, hy]

omit [Nonempty Y] in
theorem weight_out_high (h : δ < frac C) {y : Y} (hy : y ∉ C) :
    weight δ C y = 1 / ((Fintype.card Y : ℝ) * (1 - δ)) := by
  simp [weight, not_le.2 h, hy]

omit [Nonempty Y] in
theorem card_compl_real : (Cᶜ.card : ℝ) = Fintype.card Y - C.card := by
  rw [card_compl, Nat.cast_sub (card_le_univ C)]

variable (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
include hδ0 hδ1

theorem weight_nonneg (y : Y) : 0 ≤ weight δ C y := by
  have hq := card_pos (Y := Y)
  rcases le_or_gt (frac C) δ with h | h
  · by_cases hy : y ∈ C
    · rw [weight_mem_low δ C h hy]
    · rw [weight_out_low δ C h hy]
      have := card_lt_of_frac_le δ C hδ1 h
      exact div_nonneg zero_le_one (by linarith)
  · by_cases hy : y ∈ C
    · rw [weight_mem_high δ C h hy]
      have := card_pos_of_lt_frac δ C hδ0 h
      exact div_nonneg (by linarith) (by nlinarith)
    · rw [weight_out_high δ C h hy]
      exact div_nonneg zero_le_one (by nlinarith)

/-- The weights form a probability on the new coordinate. -/
theorem sum_weight : ∑ y, weight δ C y = 1 := by
  have hq := card_pos (Y := Y)
  rw [← sum_add_sum_compl C (weight δ C)]
  have hcc := card_compl_real C
  rcases le_or_gt (frac C) δ with h | h
  · rw [sum_congr rfl (fun y hy => weight_mem_low δ C h hy), sum_const_zero, zero_add,
      sum_congr rfl (fun y hy => weight_out_low δ C h (mem_compl.1 hy)), sum_const, nsmul_eq_mul,
      hcc]
    have := card_lt_of_frac_le δ C hδ1 h
    field_simp [sub_ne_zero.2 (ne_of_gt this)]
  · have hpos := card_pos_of_lt_frac δ C hδ0 h
    rw [sum_congr rfl (fun y hy => weight_mem_high δ C h hy), sum_const, nsmul_eq_mul,
      sum_congr rfl (fun y hy => weight_out_high δ C h (mem_compl.1 hy)), sum_const,
      nsmul_eq_mul, hcc]
    unfold frac
    have h1' : (1 : ℝ) - δ ≠ 0 := by linarith
    field_simp
    ring

omit [Nonempty Y] in
/-- The covered part has probability exactly `hit`. -/
theorem sum_weight_covered : ∑ y ∈ C, weight δ C y = hit δ C := by
  unfold hit
  rcases le_or_gt (frac C) δ with h | h
  · rw [sum_congr rfl (fun y hy => weight_mem_low δ C h hy), sum_const_zero,
      max_eq_right (by linarith), zero_div]
  · have hpos := card_pos_of_lt_frac δ C hδ0 h
    rw [sum_congr rfl (fun y hy => weight_mem_high δ C h hy), sum_const, nsmul_eq_mul,
      max_eq_left (by linarith)]
    have h1' : (1 : ℝ) - δ ≠ 0 := by linarith
    field_simp

/-- The uncovered part has probability `1 - hit`. -/
theorem sum_weight_uncovered : ∑ y ∈ Cᶜ, weight δ C y = 1 - hit δ C := by
  have h := sum_weight δ C hδ0 hδ1
  rw [← sum_add_sum_compl C (weight δ C), sum_weight_covered δ C hδ0 hδ1] at h
  linarith

/-- Every point of the new coordinate has probability at most `1 / (|Y| (1 - δ))`. -/
theorem weight_le (y : Y) : weight δ C y ≤ 1 / ((Fintype.card Y : ℝ) * (1 - δ)) := by
  have hq := card_pos (Y := Y)
  have h1d : (0 : ℝ) < 1 - δ := by linarith
  rcases le_or_gt (frac C) δ with h | h
  · by_cases hy : y ∈ C
    · rw [weight_mem_low δ C h hy]; positivity
    · rw [weight_out_low δ C h hy]
      have hlt := card_lt_of_frac_le δ C hδ1 h
      unfold frac at h
      rw [div_le_iff₀ hq] at h
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
  · by_cases hy : y ∈ C
    · rw [weight_mem_high δ C h hy]
      have hpos := card_pos_of_lt_frac δ C hδ0 h
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hfr : frac C * Fintype.card Y = C.card := by unfold frac; field_simp
      have hle : (frac C - δ) * Fintype.card Y ≤ C.card := by nlinarith
      calc (frac C - δ) * ((Fintype.card Y : ℝ) * (1 - δ))
          = ((frac C - δ) * Fintype.card Y) * (1 - δ) := by ring
        _ ≤ C.card * (1 - δ) := mul_le_mul_of_nonneg_right hle h1d.le
        _ = (1 - δ) * C.card := by ring
    · rw [weight_out_high δ C h hy]

omit [DecidableEq Y] [Nonempty Y] hδ0 in
theorem hit_nonneg : 0 ≤ hit δ C := by
  unfold hit; exact div_nonneg (le_max_right _ _) (by linarith)

end stage

/-! ## Iterating the stages -/

section chain

variable (Ω₀ : Type) [Fintype Ω₀] (Y : ℕ → Type) [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)]

/-- The space after `k` stages: the core times the first `k` new coordinates. -/
def Space : ℕ → Type
  | 0 => Ω₀
  | k + 1 => Space k × Y k

/-- `Space` is finite. -/
@[reducible] def spaceFintype : (k : ℕ) → Fintype (Space Ω₀ Y k)
  | 0 => (inferInstance : Fintype Ω₀)
  | k + 1 => @instFintypeProd (Space Ω₀ Y k) (Y k) (spaceFintype k) _

instance (k : ℕ) : Fintype (Space Ω₀ Y k) := spaceFintype Ω₀ Y k

variable {Ω₀ Y}
variable (μ₀ : Ω₀ → ℝ) (U₀ : Ω₀ → Prop) (C : (k : ℕ) → Space Ω₀ Y k → Finset (Y k)) (δ : ℕ → ℝ)

/-- The distorted measure after `k` stages. -/
noncomputable def mu : (k : ℕ) → Space Ω₀ Y k → ℝ
  | 0 => μ₀
  | k + 1 => fun p => mu k p.1 * weight (δ k) (C k p.1) p.2

/-- The points not yet covered after `k` stages. -/
def Unc : (k : ℕ) → Space Ω₀ Y k → Prop
  | 0 => U₀
  | k + 1 => fun p => Unc k p.1 ∧ p.2 ∉ C k p.1

open Classical in
/-- The mass of the uncovered points after `k` stages. -/
noncomputable def uncMass (k : ℕ) : ℝ :=
  ∑ x, if Unc U₀ C k x then mu μ₀ C δ k x else 0

/-- The expected hit at stage `k`. -/
noncomputable def stageHit (k : ℕ) : ℝ := ∑ x, mu μ₀ C δ k x * hit (δ k) (C k x)

variable [∀ k, Nonempty (Y k)] (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hδ : ∀ k, 0 ≤ δ k ∧ δ k < 1)
include hμ₀ hδ

omit [Fintype Ω₀] in
theorem mu_nonneg : ∀ k x, 0 ≤ mu μ₀ C δ k x
  | 0, x => hμ₀ x
  | k + 1, p => mul_nonneg (mu_nonneg k p.1) (weight_nonneg _ _ (hδ k).1 (hδ k).2 _)

omit [Fintype Ω₀] hμ₀ in
/-- Past marginals are unchanged. -/
theorem mu_marginal (k : ℕ) (x : Space Ω₀ Y k) : ∑ y, mu μ₀ C δ (k + 1) (x, y) = mu μ₀ C δ k x := by
  show ∑ y, mu μ₀ C δ k x * weight (δ k) (C k x) y = _
  rw [← mul_sum, sum_weight _ _ (hδ k).1 (hδ k).2, mul_one]

omit [Fintype Ω₀] in
/-- The conditional probability of any point of the new coordinate is at most `a_k`. -/
theorem mu_le (k : ℕ) (x : Space Ω₀ Y k) (y : Y k) :
    mu μ₀ C δ (k + 1) (x, y) ≤ mu μ₀ C δ k x * (1 / ((Fintype.card (Y k) : ℝ) * (1 - δ k))) :=
  mul_le_mul_of_nonneg_left (weight_le _ _ (hδ k).1 (hδ k).2 y) (mu_nonneg μ₀ C δ hμ₀ hδ k x)

/-- One stage loses at most the expected hit. -/
theorem uncMass_succ (k : ℕ) :
    uncMass μ₀ U₀ C δ k - stageHit μ₀ C δ k ≤ uncMass μ₀ U₀ C δ (k + 1) := by
  classical
  unfold uncMass stageHit
  -- Rewrite the new mass fibre by fibre.
  have hfib : (∑ p : Space Ω₀ Y (k + 1), if Unc U₀ C (k + 1) p then mu μ₀ C δ (k + 1) p else 0) =
      ∑ x : Space Ω₀ Y k, if Unc U₀ C k x then mu μ₀ C δ k x * (1 - hit (δ k) (C k x)) else 0 := by
    show (∑ p : Space Ω₀ Y k × Y k, _) = _
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : Unc U₀ C k x
    · rw [if_pos hx, ← sum_weight_uncovered _ _ (hδ k).1 (hδ k).2, mul_sum,
        ← sum_add_sum_compl (C k x)]
      have h1 : ∑ y ∈ C k x, (if Unc U₀ C (k + 1) (x, y) then mu μ₀ C δ (k + 1) (x, y) else 0)
          = 0 := sum_eq_zero fun y hy => if_neg fun h => h.2 hy
      have h2 : ∑ y ∈ (C k x)ᶜ, (if Unc U₀ C (k + 1) (x, y) then mu μ₀ C δ (k + 1) (x, y) else 0)
          = ∑ y ∈ (C k x)ᶜ, mu μ₀ C δ k x * weight (δ k) (C k x) y :=
        sum_congr rfl fun y hy => if_pos ⟨hx, mem_compl.1 hy⟩
      rw [h1, h2, zero_add]
    · rw [if_neg hx]
      exact sum_eq_zero fun y _ => if_neg fun h => hx h.1
  rw [hfib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have hm := mu_nonneg μ₀ C δ hμ₀ hδ k x
  have hh := hit_nonneg (δ k) (C k x) (hδ k).2
  split_ifs <;> nlinarith

/-- **The distortion criterion.** If every point is covered after `K` stages, the initial uncovered
mass is at most the sum of the expected hits. -/
theorem distortion_criterion (K : ℕ) (hcov : ∀ x, ¬ Unc U₀ C K x) :
    uncMass μ₀ U₀ C δ 0 ≤ ∑ k ∈ Finset.range K, stageHit μ₀ C δ k := by
  classical
  have hK : uncMass μ₀ U₀ C δ K = 0 := by
    unfold uncMass; exact sum_eq_zero fun x _ => if_neg (hcov x)
  have key : ∀ n, uncMass μ₀ U₀ C δ 0 - ∑ k ∈ Finset.range n, stageHit μ₀ C δ k ≤
      uncMass μ₀ U₀ C δ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := uncMass_succ μ₀ U₀ C δ hμ₀ hδ n
      linarith
  have := key K
  rw [hK] at this
  linarith

end chain

end NDCS
