import NDCSGeneral.RuleShift
import NDCSGeneral.RuleTruncation
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
open NDCS.ListProg BinaryRuleCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] bStages

noncomputable def rulePrefix (r : Rule ℕ) : ℝ :=
  ∑ k∈range bStages.length,
    bexp ((List.range k).map fun i=>((2:ℝ)/(bStages.getD i (0,2)).2,ruleRole r i))
      (fullRuleCost r k (bStages.getD k (0,2)).1 (bStages.getD k (0,2)).2)

theorem rulePrefix_le (r : Rule ℕ) (hr : r.Distinct) :
    rulePrefix r≤
      (∑ i∈Ico 3 (3+bStages.length),stageCostB r.kind bStages 48 (ruleShift r) i)
      +(1:ℝ)/10^12 := by
  unfold rulePrefix
  rw [sum_Ico_eq_sum_range,show 3+bStages.length-3=bStages.length by omega]
  let a := fun i => (2:ℝ)/(bStages.getD i (0,2)).2
  have ha : ∀ i, 0≤a i ∧ a i≤1 := by
    intro i
    have h := probAtB_mem bStages bStages_den (i+3)
    simpa [a,probAtB,dAtB] using h
  calc _ ≤ ∑ k∈range bStages.length, (stageCostB r.kind bStages 48 (ruleShift r) (3+k) +
         (26000000:ℝ)*4/4^48) := by
        apply sum_le_sum
        intro k hk
        have hd : 2≤(bStages.getD k (0,2)).2 := by
          simpa [dAtB] using dAtB_ge bStages bStages_den (k+3)
        have h := fullRuleCost_trunc_expect a ha r k (bStages.getD k (0,2)).1 (bStages.getD k (0,2)).2 48 (ruleRole r) hd
          (roleSuccess_centre_le_one r k)
        rw [show 3+k=k+3 by omega,ruleShift_stageCost r hr]
        refine h.trans (add_le_add le_rfl ?_)
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (rulePrefixMoment k (mem_range.mp hk).le) (by norm_num)
    _ = (∑ x∈range bStages.length, stageCostB r.kind bStages 48 (ruleShift r) (3+x))+
        (bStages.length:ℝ)*(26000000*4/4^48) := by
        rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    _ ≤ _ := by
      apply add_le_add le_rfl
      have hlen : bStages.length≤5001 := by decide +kernel
      have hlenR : (bStages.length:ℝ)≤5001 := by exact_mod_cast hlen
      have h := mul_le_mul_of_nonneg_right hlenR (by positivity : (0:ℝ)≤26000000*4/4^48)
      norm_num at h ⊢
      linarith

theorem rulePrefix_dp (r : Rule ℕ) (hr : r.Distinct) :
    rulePrefix r≤(dpValueB r.kind bStages (10^40) 48:ℝ)/10^40+(1:ℝ)/10^12 := by
  refine (rulePrefix_le r hr).trans (add_le_add ?_ le_rfl)
  have h := dpValueB_sound r.kind bStages bStages_den (10^40) 48 (by decide) (ruleShift r)
    bStages_topProb (fun k hk _ => ruleShift_cap r hr k hk)
  apply (le_div_iff₀ (by positivity)).mpr
  norm_num at h ⊢
  linarith

end NDCSGeneral
