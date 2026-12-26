/- Scalar alignment for squarefree coordinates: replace all digit events
   at an exposed coordinate by one common Bernoulli event. This is the
   direct convex comparison used by the weak-local manuscript. -/
import NDCSGeneral.Averaging
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace NDCSGeneral
open Finset

/-- Increasing increments of the positive-part function. -/
theorem hinge_increment_mono (t z z' b : ℝ) (hz : z ≤ z') (hb : 0 ≤ b) :
    hinge t (z+b)-hinge t z ≤ hinge t (z'+b)-hinge t z' := by
  unfold hinge
  rcases le_total z t with hz1 | hz1 <;> rcases le_total z' t with hz2 | hz2 <;>
    rcases le_total (z+b) t with hz3 | hz3 <;> rcases le_total (z'+b) t with hz4 | hz4 <;>
    simp only [max_def] <;> split_ifs <;> linarith

/-- The total increments at a coordinate dominate the sum of separately
    applied increments. No independence assumption is required here. -/
theorem hinge_increment_sum {α : Type*} (S : Finset α) (b : α → ℝ)
    (hb : ∀ v ∈ S, 0 ≤ b v) (t z : ℝ) :
    (∑ v ∈ S, (hinge t (z+b v)-hinge t z)) ≤ hinge t (z+∑ v ∈ S,b v)-hinge t z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert v S hv ih =>
    have hbS : ∀ w ∈ S, 0 ≤ b w := fun w hw => hb w (mem_insert_of_mem hw)
    have hbv : 0 ≤ b v := hb v (mem_insert_self _ _)
    have hsum : 0 ≤ ∑ w ∈ S,b w := sum_nonneg hbS
    have h := hinge_increment_mono t z (z+∑ w ∈ S,b w) (b v) (by linarith) hbv
    rw [sum_insert hv,sum_insert hv]
    have hh := ih hbS
    rw [show z+(b v+∑ w ∈ S,b w) = z+∑ w ∈ S,b w+b v by ring]
    linarith

/-- One-coordinate alignment. The old digit weights have total one and
    each is bounded by a; their contribution is no more than replacing all
    digit-specific successes by a single Bernoulli success of probability a. -/
theorem hinge_align_coordinate {α : Type*} (S : Finset α) (μ b : α → ℝ)
    (t z a : ℝ) (ha : 0 ≤ a)
    (hμ0 : ∀ v ∈ S, 0 ≤ μ v) (hμa : ∀ v ∈ S, μ v ≤ a)
    (hμ1 : ∑ v ∈ S, μ v = 1) (hb : ∀ v ∈ S, 0 ≤ b v) :
    ∑ v ∈ S, μ v * hinge t (z+b v) ≤
      (1-a)*hinge t z + a*hinge t (z+∑ v ∈ S,b v) := by
  have he : (∑ v ∈ S, μ v * hinge t (z+b v)) =
      hinge t z + ∑ v ∈ S, μ v*(hinge t (z+b v)-hinge t z) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ1, one_mul]
    ring
  rw [he]
  have h1 : (∑ v ∈ S, μ v*(hinge t (z+b v)-hinge t z)) ≤
      ∑ v ∈ S, a*(hinge t (z+b v)-hinge t z) := by
    apply sum_le_sum
    intro v hv
    exact mul_le_mul_of_nonneg_right (hμa v hv)
      (sub_nonneg.mpr (hinge_mono t (by have := hb v hv; linarith)))
  rw [← mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left (hinge_increment_sum S b hb t z) ha
  linarith

end NDCSGeneral
