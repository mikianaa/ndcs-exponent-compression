import NDCS.ListPoly

namespace NDCS.GridCase
open Finset
set_option maxHeartbeats 2000000

open Classical in
noncomputable def supportWeight {τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : Finset (τ × (ℕ → ℕ))) (S T : Finset ℕ) : ℕ :=
  (univ.filter fun t : τ => ∃ e, (t,e) ∈ A ∧ S.filter (fun i => e i ≠ 0) = T).card

open Classical in
theorem tagged_keys_count {τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : Finset (τ × (ℕ → ℕ))) (S : Finset ℕ) (β : ℕ → ℕ)
    (hzero : ∀ z ∈ A, ∀ i ∉ S, z.2 i = 0) :
    (A.filter fun z => ∀ i ∈ S, z.2 i ≤ β i).card ≤
      ∑ T ∈ S.powerset, supportWeight A S T * ∏ i ∈ T, β i := by
  let E := A.filter fun z => ∀ i ∈ S, z.2 i ≤ β i
  let Etag := fun t : τ => E.filter fun z => z.1 = t
  let Atag := fun t : τ => (A.filter fun z => z.1 = t).image Prod.snd
  let permits := fun (t : τ) (T : Finset ℕ) => ∃ e, (t,e) ∈ A ∧ S.filter (fun i => e i ≠ 0) = T
  have hcover : E ⊆ univ.biUnion Etag := by
    intro z hz
    exact mem_biUnion.2 ⟨z.1, mem_univ _, mem_filter.2 ⟨hz,rfl⟩⟩
  have htag : ∀ t : τ, (Etag t).card ≤
      ∑ T ∈ S.powerset.filter (permits t), ∏ i ∈ T, β i := by
    intro t
    have hz : ∀ e ∈ Atag t, (∀ i ∉ S, e i = 0) ∧ permits t (S.filter fun i => e i ≠ 0) := by
      intro e he
      obtain ⟨z,hz,rfl⟩ := mem_image.1 he
      obtain ⟨hzA,hzt⟩ := mem_filter.1 hz
      refine ⟨hzero z hzA, z.2, ?_, rfl⟩
      rcases z with ⟨u,f⟩
      simp only at hzt
      subst u
      exact hzA
    refine le_trans ?_ (ListMath.keys_count_le (Atag t) S β (permits t) hz)
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      obtain ⟨hzE,hzt⟩ := mem_filter.1 hz
      obtain ⟨hzA,hzβ⟩ := mem_filter.1 hzE
      exact mem_filter.2 ⟨mem_image.2 ⟨z,mem_filter.2 ⟨hzA,hzt⟩,rfl⟩,hzβ⟩
    · intro z hz z' hz' he
      have hzt := (mem_filter.1 (mem_coe.1 hz)).2
      have hzt' := (mem_filter.1 (mem_coe.1 hz')).2
      exact Prod.ext (hzt.trans hzt'.symm) he
  refine (card_le_card hcover).trans (card_biUnion_le.trans ((sum_le_sum fun t _ => htag t).trans ?_))
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro T _
  rw [supportWeight, card_eq_sum_ones, sum_filter, sum_mul]
  apply sum_le_sum
  intro t _
  change (if permits t T then ∏ i ∈ T, β i else 0) ≤
    (if permits t T then 1 else 0) * ∏ i ∈ T, β i
  split_ifs <;> simp

end NDCS.GridCase

