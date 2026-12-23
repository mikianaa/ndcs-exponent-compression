import NDCS.GridCaseVector
import NDCS.GridCaseCap
import NDCS.ListMathCount

namespace NDCS.GridCase
open Finset
set_option maxHeartbeats 2000000

/-- Real multilinear version of the weighted list envelope. -/
noncomputable def listPoly (w : Finset ℕ → ℕ) (S : Finset ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, (w T : ℝ) * ∏ i ∈ T, (v i - 1)

theorem listPoly_congr (w : Finset ℕ → ℕ) (S : Finset ℕ) (v v' : ℕ → ℝ)
    (h : ∀ i ∈ S, v i = v' i) : listPoly w S v = listPoly w S v' := by
  unfold listPoly
  apply sum_congr rfl
  intro T hT
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [h i (mem_powerset.1 hT hi)]

theorem listPoly_nat (w : Finset ℕ → ℕ) (S : Finset ℕ) (β : ℕ → ℕ) :
    listPoly w S (fun i => 1 + (β i : ℝ)) =
      ((∑ T ∈ S.powerset, w T * ∏ i ∈ T, β i : ℕ) : ℝ) := by
  simp only [listPoly, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod, add_sub_cancel_left]

theorem listPoly_pow (w : Finset ℕ → ℕ) (S : Finset ℕ) (y : ℕ → ℕ) :
    listPoly w S (fun i => (2 : ℝ) ^ y i) = (ListMath.nFull w S y : ℝ) := by
  unfold listPoly ListMath.nFull
  push_cast [Nat.cast_sub Nat.one_le_two_pow]
  rfl

theorem listPoly_chord (w : Finset ℕ → ℕ) (S : Finset ℕ) (P t : ℝ)
    (hd : 0 < 2 * P - t) (i : ℕ) (v : ℕ → ℝ) (hv : ∀ j, 1 ≤ v j)
    (hi : ℝ) :
    ChordMono (fun x => phi P t (listPoly w S (Function.update v i x))) 1 hi := by
  classical
  let A : ℝ := ∑ T ∈ S.powerset, if i ∈ T then (w T : ℝ) * ∏ j ∈ T.erase i, (v j - 1) else 0
  let B : ℝ := ∑ T ∈ S.powerset, if i ∈ T then 0 else (w T : ℝ) * ∏ j ∈ T, (v j - 1)
  have hA : 0 ≤ A := by
    apply sum_nonneg
    intro T _
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun j _ => sub_nonneg.2 (hv j))
    · exact le_rfl
  have hp : ∀ x, listPoly w S (Function.update v i x) = A * x + (B - A) := by
    intro x
    have hq : listPoly w S (Function.update v i x) = A * (x - 1) + B := by
      unfold listPoly A B
      rw [sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro T _
      by_cases h : i ∈ T
      · rw [if_pos h, if_pos h, add_zero, ← mul_prod_erase T (fun j => Function.update v i x j - 1) h]
        rw [Function.update_self]
        have he : ∏ j ∈ T.erase i, (Function.update v i x j - 1) = ∏ j ∈ T.erase i, (v j - 1) := by
          apply prod_congr rfl
          intro j hj
          rw [Function.update_of_ne (ne_of_mem_erase hj)]
        rw [he]
        ring
      · rw [if_neg h, if_neg h, zero_mul, zero_add]
        congr 1
        apply prod_congr rfl
        intro j hj
        have hji : j ≠ i := fun he => h (he ▸ hj)
        rw [Function.update_of_ne hji]
    rw [hq]
    ring
  simpa only [hp] using chordMono_phi_affine P t A (B - A) hd hA 1 hi

end NDCS.GridCase

