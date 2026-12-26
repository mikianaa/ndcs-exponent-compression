import NDCSGeneral.BinaryRuleShortPairC1
namespace NDCSGeneral
namespace BinaryRuleCheck
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace shortpair
theorem shortCheckAll : dpRunB .pair tabData bStages (bStages.take 501) 3 (store0.take 3) states0=(store2.take 3,states2) := by
  rw [ShortUniform.preTake2]
  unfold ShortUniform.pref2
  try simp only [List.append_assoc]
  rw [dpRunB_append,check0]
  have hlen0 : bChunk0.length=251 := by decide
  rw [hlen0,show 3+251=254 by decide]
  exact check1
theorem shortDP_bound : (dpValuePartialC .pair bStages (10^40) 48 501:ℝ)/10^40≤(918069:ℝ)/1000000 := by
  unfold dpValuePartialC
  rw [← tabData_eq]
  change (maxV (dpRunB .pair tabData bStages (bStages.take 501) 3 (store0.take 3) states0).2:ℝ)/10^40≤_
  rw [shortCheckAll]
  norm_num [states2,maxV]
end shortpair
end BinaryRuleCheck
end NDCSGeneral
