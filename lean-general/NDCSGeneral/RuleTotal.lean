import NDCSGeneral.RuleRank4
import NDCSGeneral.BinomialTailComplete
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
open NDCS.ListProg BinaryRuleCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] bStages LargeCentreGe13.gStages

noncomputable def ruleCharge (ss : List Stage) (r : Rule ℕ) (k : ℕ) : ℝ :=
  bexp ((List.range k).map fun i=>((2:ℝ)/(ss.getD i (0,2)).2,ruleRole r i))
    (fullRuleCost r k (ss.getD k (0,2)).1 (ss.getD k (0,2)).2)

theorem ruleCharge_append_left (xs ys : List Stage) (r : Rule ℕ) (k : ℕ) (hk : k<xs.length) :
    ruleCharge (xs++ys) r k=ruleCharge xs r k := by
  unfold ruleCharge
  have hh : (xs++ys).getD k (0,2)=xs.getD k (0,2) := by
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hk]
  rw [hh]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' : i<xs.length := (List.mem_range.mp hi).trans hk
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hi']

theorem ruleCharge_uniform (ss : List Stage) (hq : GoodB ss) (r : Rule ℕ) (k M : ℕ)
    (hk : k<ss.length) (hM : k+1≤M) :
    ruleCharge ss r k≤rowsExactOn uniformRuleRows (ss.getD k (0,2)).1 (ss.getD k (0,2)).2
      (range M) (lawAfter (ss.take k) GridCert.delta0) := by
  let a := fun i => (2:ℝ)/(ss.getD i (0,2)).2
  have ha : ∀ i,0≤a i ∧ a i≤1 := by
    intro i
    have h := probAtB_mem ss hq (i+3)
    simpa [a,probAtB,dAtB] using h
  unfold ruleCharge
  have h := fullRuleCost_expect_le a ha r k (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (ruleRole r)
    (roleSuccess_centre_le_one r k)
  rw [rowsExact_extend _ _ _ _ _ hM _ (countLaw_support a k),countLaw_eq_stages ss k hk.le] at h
  exact h

theorem ruleCharge_tail_le (xs ys : List Stage) (hq : GoodB (xs++ys)) (r : Rule ℕ) :
    (∑ k∈range ys.length,ruleCharge (xs++ys) r (xs.length+k))≤
      exactRun uniformRuleRows (xs.length+ys.length+1) ys (lawAfter xs GridCert.delta0) := by
  rw [exactRun_sum_prefix]
  apply sum_le_sum
  intro k hk
  have h := ruleCharge_uniform (xs++ys) hq r (xs.length+k) (xs.length+ys.length+1)
    (by rw [List.length_append]; have := mem_range.mp hk; omega) (by have := mem_range.mp hk; omega)
  have he : (xs++ys).getD (xs.length+k) (0,2)=ys.getD k (0,2) := by
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
    rw [show xs.length+k-xs.length=k by omega]
  rw [he,List.take_append,List.take_of_length_le (by omega : xs.length≤xs.length+k),
    show xs.length+k-xs.length=k by omega,lawAfter_append] at h
  exact h

def ruleTail (hi : ℕ) : List Stage :=
  ((primesBetween 48611 hi).sort (·≤·)).map (fun q => (q,q))

theorem ruleTail_good (hi : ℕ) : GoodB (bStages++ruleTail hi) := by
  intro s hs
  rcases List.mem_append.mp hs with h|h
  · exact bStages_den _ h
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact ((mem_filter.mp ((Finset.mem_sort _).mp hq)).2).two_le

theorem ruleTotal_le (hi : ℕ) (hhi : 33554432≤hi) (r : Rule ℕ) :
    (∑ k∈range (bStages++ruleTail hi).length,ruleCharge (bStages++ruleTail hi) r k)<
      rulePrefix r+(13:ℝ)/1000 := by
  rw [List.length_append,sum_range_add]
  have he : (∑ k∈range bStages.length,ruleCharge (bStages++ruleTail hi) r k)=rulePrefix r := by
    unfold rulePrefix
    apply sum_congr rfl
    intro k hk
    rw [ruleCharge_append_left _ _ _ _ (mem_range.mp hk)]
    rfl
  rw [he]
  have h := ruleCharge_tail_le bStages (ruleTail hi) (ruleTail_good hi) r
  have ht := BinomialTail.ordinary_tail_numerical (bStages.length+(ruleTail hi).length+1) hi hhi
    (by rw [← bStages_eq_gStages]; simp [ruleTail,List.length_map])
  change exactRun uniformRuleRows (bStages.length+(ruleTail hi).length+1) (ruleTail hi)
    (lawAfter LargeCentreGe13.gStages GridCert.delta0)<_ at ht
  rw [← bStages_eq_gStages] at ht
  linarith

theorem ruleTotal_rank4 (hi : ℕ) (hhi : 33554432≤hi) (r : Rule ℕ)
    (hr : r.Distinct) (hk : r.kind=.rank4) :
    (∑ k∈range (bStages++ruleTail hi).length,ruleCharge (bStages++ruleTail hi) r k)<
      (756:ℝ)/1000 := by
  have h := ruleTotal_le hi hhi r
  have hp := rulePrefix_rank4 r hr hk
  linarith

end NDCSGeneral
