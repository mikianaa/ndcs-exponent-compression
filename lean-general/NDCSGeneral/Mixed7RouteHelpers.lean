import NDCSGeneral.Mixed7Distortion
import NDCSGeneral.Mixed7Numerical
import NDCSGeneral.RuleArithmetic
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid BinaryRuleCheck
open NDCS.ListProg
set_option maxHeartbeats 0
attribute [local irreducible] bStages ruleSchedule Average7Prefix.stages

theorem roleProb_eq (ss : List Stage) (a : ℕ→ℝ) (k : ℕ)
    (h : ∀ i<k, a i=2/(ss.getD i (0,2)).2) (role : ℕ→Role) :
    (List.range k).map (fun i=>(a i,role i)) =
      (List.range k).map (fun i=>((2:ℝ)/(ss.getD i (0,2)).2,role i)) := by
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.mp hi)]

theorem list_prod_getD (ss : List Stage) :
    (∏ k∈range ss.length,(1+(2:ℝ)/(ss.getD k (0,2)).2)) =
      (ss.map fun s=>1+(2:ℝ)/s.2).prod := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.length_cons,prod_range_succ',List.getD_cons_zero,List.getD_cons_succ,List.map_cons,List.prod_cons]
    rw [ih,mul_comm]

theorem ruleSchedule_prob_prod (hi : ℕ) (a : ℕ→ℝ)
    (ha : ∀ k<(ruleSchedule hi).length,a k=2/( (ruleSchedule hi).getD k (0,2)).2) :
    (∏ k∈range bStages.length,(1+a k))≤50 := by
  have he : ∀ k<bStages.length,(ruleSchedule hi).getD k (0,2)=bStages.getD k (0,2) := by
    intro k hk
    unfold ruleSchedule
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hk]
  have hp : bStages.length≤(ruleSchedule hi).length := by simp [ruleSchedule]
  calc
    _ = ∏ k∈range bStages.length,(1+(2:ℝ)/(bStages.getD k (0,2)).2) := by
      apply prod_congr rfl
      intro k hk
      rw [ha k ((mem_range.mp hk).trans_le hp),he k (mem_range.mp hk)]
    _ = momentProduct 1 bStages := by
      unfold momentProduct
      norm_num
      simpa using list_prod_getD bStages
    _ ≤ 50 := mixed7_prefix_product

theorem ruleSchedule_prefix_tail (hi : ℕ) (hhi : 33554432≤hi) (r : Rule ℕ) :
    (∑ k∈range (ruleTail hi).length,ruleCharge (ruleSchedule hi) r (bStages.length+k))<(13:ℝ)/1000 := by
  unfold ruleSchedule
  have h := ruleCharge_tail_le bStages (ruleTail hi) (ruleTail_good hi) r
  have ht := BinomialTail.ordinary_tail_numerical (bStages.length+(ruleTail hi).length+1) hi hhi
    (by rw [←bStages_eq_gStages]; simp [ruleTail,List.length_map])
  change exactRun uniformRuleRows (bStages.length+(ruleTail hi).length+1) (ruleTail hi)
    (lawAfter LargeCentreGe13.gStages GridCert.delta0)<_ at ht
  rw [←bStages_eq_gStages] at ht
  linarith

theorem ruleSchedule_d_ge14 (hi : ℕ) (k : ℕ) (hk : 2≤k) (hk' : k<(ruleSchedule hi).length) :
    14≤((ruleSchedule hi).getD k (0,2)).2 := by
  classical
  by_cases hb : k<bStages.length
  · have he : (ruleSchedule hi).getD k (0,2)=bStages.getD k (0,2) := by
      unfold ruleSchedule
      rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hb]
    rw [he]
    have hall : ∀ s∈Centre7No5.stagesNo5,14≤s.2 := by decide +kernel
    rw [bStages_eq_gStages,LargeCentreGe13.stage_relation] at hb ⊢
    have hlt : k-2<Centre7No5.stagesNo5.length := by simp only [List.length_cons] at hb; omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 2+j=j+2 by omega]
    simp only [List.getD_cons_succ]
    apply hall
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : j<Centre7No5.stagesNo5.length)]
    exact List.getElem_mem _
  · have hle : bStages.length≤k := by omega
    unfold ruleSchedule at hk' ⊢
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right hle]
    have hh : k-bStages.length<(ruleTail hi).length := by simp only [List.length_append] at hk'; omega
    have hm : ((ruleTail hi)[k-bStages.length]?.getD (0,2))∈ruleTail hi := by
      rw [List.getElem?_eq_getElem hh]; exact List.getElem_mem _
    unfold ruleTail at hm ⊢
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
    rw [←he]
    have hp' := (mem_filter.mp ((Finset.mem_sort _).mp hp)).1
    have hp'' := (mem_Ioc.mp hp').1
    omega

end NDCSGeneral
