import NDCSGeneral.RulePrefix
import NDCSGeneral.BinaryRuleFastRank4Assembly
import NDCSGeneral.CompactRuleRun
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
open NDCS.ListProg BinaryRuleCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] dpRunB bStages

theorem rank4_dp_bound : (dpValueB .rank4 bStages (10^40) 48:ℝ)/10^40 < (742252:ℝ)/1000000 := by
  unfold dpValueB
  rw [← fastrank4.tabData_eq]
  change (maxV (dpRunB .rank4 fastrank4.tabData bStages bStages 3 store0 fastrank4.states0).2:ℝ)/10^40 <_
  rw [fastrank4.checkAll]
  norm_num [fastrank4.states20,maxV]

theorem rulePrefix_rank4 (r : Rule ℕ) (hr : r.Distinct) (hk : r.kind=.rank4) :
    rulePrefix r<(743:ℝ)/1000 := by
  have h := rulePrefix_dp r hr
  rw [hk] at h
  have h' := rank4_dp_bound
  linarith

theorem rulePrefix_dp_compact (r : Rule ℕ) (hr : r.Distinct) :
    rulePrefix r≤(dpValueC r.kind bStages (10^40) 48:ℝ)/10^40+(1:ℝ)/10^12 := by
  refine (rulePrefix_le r hr).trans (add_le_add ?_ le_rfl)
  have h := dpValueC_sound r.kind bStages bStages_den (10^40) 48 (by decide) (ruleShift r)
    bStages_topProb (fun k hk _ => ruleShift_cap r hr k hk)
  apply (le_div_iff₀ (by positivity)).mpr
  norm_num at h ⊢
  linarith

end NDCSGeneral
