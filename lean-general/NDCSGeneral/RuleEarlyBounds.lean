import NDCSGeneral.RuleEarlyPairTriangle
import NDCSGeneral.BinaryRuleShortPair
import NDCSGeneral.BinaryRuleShortFork
import NDCSGeneral.BinaryRuleShortTriangle
import NDCSGeneral.BinaryRuleShortStar
import NDCSGeneral.BinaryRuleShortTriple
import NDCSGeneral.RulePrimeSchedule
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid BinaryRuleCheck ShortUniform
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] bStages run

theorem ruleTotal_fork (hi : ℕ) (hhi : 33554432≤hi) (r : Rule ℕ) (hr : r.Distinct) (hk : r.kind=.fork) :
    (∑ k∈range (ruleSchedule hi).length,ruleCharge (ruleSchedule hi) r k)<(99995:ℝ)/100000 := by
  have h := early_ruleTotal_le hi hhi r pref1 suff1 split1
    (by rw [preLen1]; decide) ((118:ℝ)/1000) short_uniform_suff1
  have hN : 251≤bStages.length := by rw [←preLen1,split1,List.length_append]; omega
  have hp := shortRulePrefix_dp 251 hN r hr
  rw [hk] at hp
  have hd := shortfork.shortDP_bound
  rw [preLen1] at h
  unfold ruleSchedule
  linarith

theorem ruleTotal_star (hi : ℕ) (hhi : 33554432≤hi) (r : Rule ℕ) (hr : r.Distinct) (hk : r.kind=.star) :
    (∑ k∈range (ruleSchedule hi).length,ruleCharge (ruleSchedule hi) r k)<(99995:ℝ)/100000 := by
  have h := early_ruleTotal_le hi hhi r pref4 suff4 split4
    (by rw [preLen4]; decide) ((294:ℝ)/10000) short_uniform_suff4
  have hN : 1001≤bStages.length := by rw [←preLen4,split4,List.length_append]; omega
  have hp := shortRulePrefix_dp 1001 hN r hr
  rw [hk] at hp
  have hd := shortstar.shortDP_bound
  rw [preLen4] at h
  unfold ruleSchedule
  linarith

theorem ruleTotal_triple (hi : ℕ) (hhi : 33554432≤hi) (r : Rule ℕ) (hr : r.Distinct) (hk : r.kind=.triple) :
    (∑ k∈range (ruleSchedule hi).length,ruleCharge (ruleSchedule hi) r k)<(99995:ℝ)/100000 := by
  have h := early_ruleTotal_le hi hhi r pref15 suff15 split15
    (by rw [preLen15]; decide) ((282:ℝ)/100000) short_uniform_suff15
  have hN : 3751≤bStages.length := by rw [←preLen15,split15,List.length_append]; omega
  have hp := shortRulePrefix_dp 3751 hN r hr
  rw [hk] at hp
  have hd := compacttriple.shortDP_bound
  rw [preLen15] at h
  unfold ruleSchedule
  linarith

theorem ruleTotal_all (hi : ℕ) (hhi : 33554432≤hi) (r : Rule ℕ) (hr : r.Distinct) :
    (∑ k∈range (ruleSchedule hi).length,ruleCharge (ruleSchedule hi) r k)<(99995:ℝ)/100000 := by
  cases hk : r.kind
  · have h := ruleTotal_rank4 hi hhi r hr hk
    unfold ruleSchedule
    linarith
  all_goals first | exact ruleTotal_triple hi hhi r hr hk | exact ruleTotal_pair hi hhi r hr hk |
    exact ruleTotal_fork hi hhi r hr hk | exact ruleTotal_triangle hi hhi r hr hk | exact ruleTotal_star hi hhi r hr hk

theorem ruleTotal_lt_one (hi : ℕ) (hhi : 33554432≤hi) (r : Rule ℕ) (hr : r.Distinct) :
    (∑ k∈range (ruleSchedule hi).length,ruleCharge (ruleSchedule hi) r k)<1 := by
  have h := ruleTotal_all hi hhi r hr
  linarith
end NDCSGeneral
