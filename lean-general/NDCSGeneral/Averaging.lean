/- Two-slice comparison and mixed-star estimates from the weak-structure note. -/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace NDCSGeneral
open Finset

/-- The stage charge before multiplication by the nonnegative atom bound. -/
def hinge (t x : ℝ) : ℝ := max (x-t) 0

theorem hinge_mono (t : ℝ) : Monotone (hinge t) := by
  intro x y h
  unfold hinge
  exact max_le_max (sub_le_sub_right h t) le_rfl

/-- The sum of two hinge charges is bounded by the charges of two extreme
    endpoints, even when the total is strictly smaller than their sum.
    This is the scalar comparison needed for the two-ternary-slice case. -/
theorem hinge_two_endpoint {t lo hi x y : ℝ} (hlh : lo ≤ hi)
    (hx : x ≤ hi) (hy : y ≤ hi) (hs : x+y ≤ lo+hi) :
    hinge t x + hinge t y ≤ hinge t lo + hinge t hi := by
  unfold hinge
  rcases le_total x t with hxt | htx <;> rcases le_total y t with hyt | hty
  · rw [max_eq_right (sub_nonpos.mpr hxt), max_eq_right (sub_nonpos.mpr hyt)]
    simpa only [zero_add] using add_nonneg (le_max_right (lo-t) 0) (le_max_right (hi-t) 0)
  · rw [max_eq_right (sub_nonpos.mpr hxt), max_eq_left (sub_nonneg.mpr hty)]
    have h1 := le_max_right (lo-t) 0
    have h2 := le_max_left (hi-t) 0
    linarith
  · rw [max_eq_left (sub_nonneg.mpr htx), max_eq_right (sub_nonpos.mpr hyt)]
    have h1 := le_max_right (lo-t) 0
    have h2 := le_max_left (hi-t) 0
    linarith
  · rw [max_eq_left (sub_nonneg.mpr htx), max_eq_left (sub_nonneg.mpr hty)]
    have h1 := le_max_left (lo-t) 0
    have h2 := le_max_left (hi-t) 0
    linarith

/-- Nonnegative weighted averaging of the pointwise bound, on a common
    finite probability space. No independence between the two slices is needed. -/
theorem hinge_average_two {Ω : Type*} (S : Finset Ω) (μ : Ω → ℝ)
    (hμ : ∀ w ∈ S, 0 ≤ μ w) (a t : ℝ) (ha : 0 ≤ a)
    (f₁ f₂ F₂ F₄ : Ω → ℝ)
    (h : ∀ w ∈ S, F₂ w ≤ F₄ w ∧ f₁ w ≤ F₄ w ∧ f₂ w ≤ F₄ w ∧
      f₁ w+f₂ w ≤ F₂ w+F₄ w) :
    (∑ w ∈ S, μ w * (a * hinge t (f₁ w))) +
      (∑ w ∈ S, μ w * (a * hinge t (f₂ w))) ≤
    (∑ w ∈ S, μ w * (a * hinge t (F₂ w))) +
      (∑ w ∈ S, μ w * (a * hinge t (F₄ w))) := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro w hw
  obtain ⟨hlo, h1, h2, hsum⟩ := h w hw
  have hh := hinge_two_endpoint (t := t) hlo h1 h2 hsum
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh ha) (hμ w hw)
  simpa only [mul_add] using hm

/-- The Jensen inequality for three extra lists, written directly for the
    positive-part stage charge. -/
theorem hinge_jensen_three (t base b₁ b₂ b₃ : ℝ) :
    3 * hinge t (base+b₁+b₂+b₃) ≤
    hinge t (base+3*b₁) + hinge t (base+3*b₂) + hinge t (base+3*b₃) := by
  unfold hinge
  by_cases h : base+b₁+b₂+b₃-t ≤ 0
  · rw [max_eq_right h, mul_zero]
    exact add_nonneg (add_nonneg (le_max_right (base+3*b₁-t) 0) (le_max_right (base+3*b₂-t) 0)) (le_max_right (base+3*b₃-t) 0)
  · rw [max_eq_left (le_of_lt (lt_of_not_ge h))]
    have h1 := le_max_left (base+3*b₁-t) 0
    have h2 := le_max_left (base+3*b₂-t) 0
    have h3 := le_max_left (base+3*b₃-t) 0
    linarith

/-- Adding exceptional aligned supports costs at most their count times a,
    since the positive-part charge is 1-Lipschitz on nonnegative increments. -/
theorem hinge_add_le (t x z : ℝ) (hz : 0 ≤ z) :
    hinge t (x+z) ≤ hinge t x + z := by
  unfold hinge
  apply max_le
  · have h := le_max_left (x-t) 0
    linarith
  · have h := le_max_right (x-t) 0
    linarith

/-- Four pairs in the C-list force any K-support avoiding the centre to
    contain all four leaves (indeed this holds for any leaf family). -/
theorem forced_leaves {α : Type*} [DecidableEq α] (L T : Finset α) (c : α)
    (hc : c ∉ T) (h : ∀ q ∈ L, ({c,q} ∩ T).Nonempty) : L ⊆ T := by
  intro q hq
  obtain ⟨v,hv⟩ := h q hq
  rw [mem_inter, mem_insert, mem_singleton] at hv
  rcases hv with ⟨rfl | rfl, ht⟩
  · exact False.elim (hc ht)
  · exact ht

end NDCSGeneral
