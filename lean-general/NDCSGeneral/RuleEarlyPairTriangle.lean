import NDCSGeneral.BinaryRuleShortPair
import NDCSGeneral.BinaryRuleShortTriangle
import NDCSGeneral.ShortUniform15
import NDCSGeneral.RulePrimeSchedule
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid BinaryRuleCheck ShortUniform
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] bStages run
theorem short_uniform_suff1 (M : ℕ) (hM : 48≤M) :
    exactRun uniformRuleRows M suff1 (lawAfter pref1 delta0)≤(118:ℝ)/1000 := by
  have h := early_uniform_suffix pref1 suff1 split1 uSt1.1 uSt1.2 uSt20.2
    (by decide +kernel) preRun1 (congrArg Prod.snd suffRun1) M hM
  norm_num [uSt1,uSt20] at h ⊢
  linarith

theorem short_uniform_suff2 (M : ℕ) (hM : 48≤M) :
    exactRun uniformRuleRows M suff2 (lawAfter pref2 delta0)≤(59:ℝ)/1000 := by
  have h := early_uniform_suffix pref2 suff2 split2 uSt2.1 uSt2.2 uSt20.2
    (by decide +kernel) preRun2 (congrArg Prod.snd suffRun2) M hM
  norm_num [uSt2,uSt20] at h ⊢
  linarith

theorem short_uniform_suff4 (M : ℕ) (hM : 48≤M) :
    exactRun uniformRuleRows M suff4 (lawAfter pref4 delta0)≤(294:ℝ)/10000 := by
  have h := early_uniform_suffix pref4 suff4 split4 uSt4.1 uSt4.2 uSt20.2
    (by decide +kernel) preRun4 (congrArg Prod.snd suffRun4) M hM
  norm_num [uSt4,uSt20] at h ⊢
  linarith

theorem short_uniform_suff15 (M : ℕ) (hM : 48≤M) :
    exactRun uniformRuleRows M suff15 (lawAfter pref15 delta0)≤(282:ℝ)/100000 := by
  have h := early_uniform_suffix pref15 suff15 split15 uSt15.1 uSt15.2 uSt20.2
    (by decide +kernel) preRun15 (congrArg Prod.snd suffRun15) M hM
  norm_num [uSt15,uSt20] at h ⊢
  linarith

theorem ruleTotal_pair (hi : ℕ) (hhi : 33554432≤hi) (r : Rule ℕ) (hr : r.Distinct) (hk : r.kind=.pair) :
    (∑ k∈range (ruleSchedule hi).length,ruleCharge (ruleSchedule hi) r k)<(99995:ℝ)/100000 := by
  have h := early_ruleTotal_le hi hhi r pref2 suff2 split2
    (by rw [preLen2]; decide) ((59:ℝ)/1000) short_uniform_suff2
  have hN : 501≤bStages.length := by rw [←preLen2,split2,List.length_append]; omega
  have hp := shortRulePrefix_dp 501 hN r hr
  rw [hk] at hp
  have hd := shortpair.shortDP_bound
  rw [preLen2] at h
  unfold ruleSchedule
  linarith

theorem ruleTotal_triangle (hi : ℕ) (hhi : 33554432≤hi) (r : Rule ℕ) (hr : r.Distinct) (hk : r.kind=.triangle) :
    (∑ k∈range (ruleSchedule hi).length,ruleCharge (ruleSchedule hi) r k)<(99995:ℝ)/100000 := by
  have h := early_ruleTotal_le hi hhi r pref1 suff1 split1
    (by rw [preLen1]; decide) ((118:ℝ)/1000) short_uniform_suff1
  have hN : 251≤bStages.length := by rw [←preLen1,split1,List.length_append]; omega
  have hp := shortRulePrefix_dp 251 hN r hr
  rw [hk] at hp
  have hd := shorttriangle.shortDP_bound
  rw [preLen1] at h
  unfold ruleSchedule
  linarith

end NDCSGeneral
