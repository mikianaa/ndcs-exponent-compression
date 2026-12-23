import NDCS.ListMixed7Support

namespace NDCS.ListInst
open Finset GridCase GridBridge CaseInst Slice SatInst
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem listPoly_singleton (k c : ℕ) (v : ℕ→ℝ) (hc : c<k) :
    listPoly (fun S=>if S={c} then 1 else 0) (range k) v=v c-1 := by
  classical
  unfold listPoly
  rw [sum_eq_single {c}]
  · simp
  · intro S _ hS; simp [hS]
  · simp [mem_powerset,mem_range.2 hc]

theorem listPoly_contains_subset (k c : ℕ) (U : Finset ℕ) (hU : U⊆range k) (hcU : c∉U)
    (hc : c<k) (v : ℕ→ℝ) :
    listPoly (fun S=>if c∈S∧S⊆insert c U then 1 else 0) (range k) v =
      (v c-1)*∏ i∈U,v i := by
  classical
  unfold listPoly
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul]
  rw [← sum_filter]
  have he : ((range k).powerset.filter fun S=>c∈S∧S⊆insert c U)=U.powerset.image (insert c) := by
    ext S
    constructor
    · intro hS
      obtain ⟨_,hcS,hsub⟩ := mem_filter.1 hS
      refine mem_image.2 ⟨S.erase c,mem_powerset.2 ?_,insert_erase hcS⟩
      intro i hi
      have hh := hsub (mem_of_mem_erase hi)
      exact (mem_insert.1 hh).resolve_left (ne_of_mem_erase hi)
    · intro hS
      obtain ⟨T,hT,rfl⟩ := mem_image.1 hS
      exact mem_filter.2 ⟨mem_powerset.2 (insert_subset (mem_range.2 hc) ((mem_powerset.1 hT).trans hU)),
        mem_insert_self _ _,insert_subset (mem_insert_self _ _) ((mem_powerset.1 hT).trans (subset_insert _ _))⟩
  rw [he,sum_image (fun A hA B hB hh=>by
    have hAn : c∉A := fun h=>hcU ((mem_powerset.1 hA) h)
    have hBn : c∉B := fun h=>hcU ((mem_powerset.1 hB) h)
    have he := congrArg (erase · c) hh
    simpa [hAn,hBn] using he)]
  have hprod : ∑ S∈U.powerset,∏ i∈S,(v i-1)=∏ i∈U,v i := by
    rw [← prod_one_add]
    apply prod_congr rfl
    intro i _; ring
  rw [← hprod,mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [prod_insert (fun h=>hcU ((mem_powerset.1 hT) h))]

theorem tripled_envelope_ordinary (w : Finset ℕ→ℕ) (c k : ℕ) (hc : c<k)
    (hw : ∀ S⊆range k,w S≤1+3*(if c∈S then 1 else 0)) (v : ℕ→ℝ) (hv : ∀ i<k,1≤v i) :
    listPoly w (range k) v≤(1+4*(v c-1))*∏ i∈(range k).erase c,v i := by
  refine (listPoly_le_weight w _ k v hw hv).trans (le_of_eq ?_)
  rw [listPoly_add,listPoly_mul,listPoly_one,listPoly_contains c k v hc]
  rw [← mul_prod_erase (range k) v (mem_range.2 hc)]
  ring

theorem tripled_envelope_cap (w : Finset ℕ→ℕ) (c k : ℕ) (hc : c<k)
    (hw : ∀ S⊆range k,w S≤1+3*(if c∈S then 1 else 0))
    (habs : w {c}=0) (v : ℕ→ℝ) (hv : ∀ i<k,1≤v i) :
    listPoly w (range k) v≤(1+4*(v c-1))*∏ i∈(range k).erase c,v i-4*(v c-1) := by
  classical
  let w' := fun S=>w S+4*(if S={c} then 1 else 0)
  have h : ∀ S⊆range k,w' S≤1+3*(if c∈S then 1 else 0) := by
    intro S hS
    by_cases he : S={c}
    · subst S; simp [w',habs]
    · simpa [w',he] using hw S hS
  have hh := tripled_envelope_ordinary w' c k hc h v hv
  unfold w' at hh
  rw [listPoly_add,listPoly_mul,listPoly_singleton k c v hc] at hh
  norm_num at hh
  apply (le_sub_iff_add_le).2
  convert hh using 1 <;> ring

theorem tripled_envelope_sat (w : Finset ℕ→ℕ) (c k : ℕ) (hc : c<k) (U : Finset ℕ) (hU : U⊆range k)
    (hcU : c∉U) (hw : ∀ S⊆range k,w S≤1+3*(if c∈S then 1 else 0))
    (habs : ∀ S,c∈S→S⊆insert c U→w S=0) (v : ℕ→ℝ) (hv : ∀ i<k,1≤v i) :
    listPoly w (range k) v≤(1+4*(v c-1))*∏ i∈(range k).erase c,v i-4*(v c-1)*∏ i∈U,v i := by
  classical
  let w' := fun S=>w S+4*(if c∈S∧S⊆insert c U then 1 else 0)
  have h : ∀ S⊆range k,w' S≤1+3*(if c∈S then 1 else 0) := by
    intro S hS
    by_cases he : c∈S∧S⊆insert c U
    · simp [w',he,habs S he.1 he.2,he.1]
    · simpa [w',he] using hw S hS
  have hh := tripled_envelope_ordinary w' c k hc h v hv
  unfold w' at hh
  rw [listPoly_add,listPoly_mul,listPoly_contains_subset k c U hU hcU hc v] at hh
  norm_num at hh
  apply (le_sub_iff_add_le).2
  convert hh using 1 <;> ring

end NDCS.ListInst


