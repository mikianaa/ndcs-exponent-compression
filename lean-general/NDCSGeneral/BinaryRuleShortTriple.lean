import NDCSGeneral.BinaryRuleCompactTripleC14
import NDCSGeneral.ShortUniform15
import NDCSGeneral.RulePartialDP
namespace NDCSGeneral
namespace BinaryRuleCheck
namespace compacttriple
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
attribute [local irreducible] dpRunB

theorem shortCheckAll : dpRunB .triple tabData bStages (bStages.take 3751) 3 (store0.take 4) states0=((store15.take 4),states15) := by
  rw [ShortUniform.preTake15]
  unfold ShortUniform.pref15
  simp only [List.append_assoc]
  rw [dpRunB_append,check0]
  have hlen0 : bChunk0.length=251 := by decide
  rw [hlen0,show 3+251=254 by decide]
  rw [dpRunB_append,check1]
  have hlen1 : chunk1.length=250 := by decide
  rw [hlen1,show 254+250=504 by decide]
  rw [dpRunB_append,check2]
  have hlen2 : chunk2.length=250 := by decide
  rw [hlen2,show 504+250=754 by decide]
  rw [dpRunB_append,check3]
  have hlen3 : chunk3.length=250 := by decide
  rw [hlen3,show 754+250=1004 by decide]
  rw [dpRunB_append,check4]
  have hlen4 : chunk4.length=250 := by decide
  rw [hlen4,show 1004+250=1254 by decide]
  rw [dpRunB_append,check5]
  have hlen5 : chunk5.length=250 := by decide
  rw [hlen5,show 1254+250=1504 by decide]
  rw [dpRunB_append,check6]
  have hlen6 : chunk6.length=250 := by decide
  rw [hlen6,show 1504+250=1754 by decide]
  rw [dpRunB_append,check7]
  have hlen7 : chunk7.length=250 := by decide
  rw [hlen7,show 1754+250=2004 by decide]
  rw [dpRunB_append,check8]
  have hlen8 : chunk8.length=250 := by decide
  rw [hlen8,show 2004+250=2254 by decide]
  rw [dpRunB_append,check9]
  have hlen9 : chunk9.length=250 := by decide
  rw [hlen9,show 2254+250=2504 by decide]
  rw [dpRunB_append,check10]
  have hlen10 : chunk10.length=250 := by decide
  rw [hlen10,show 2504+250=2754 by decide]
  rw [dpRunB_append,check11]
  have hlen11 : chunk11.length=250 := by decide
  rw [hlen11,show 2754+250=3004 by decide]
  rw [dpRunB_append,check12]
  have hlen12 : chunk12.length=250 := by decide
  rw [hlen12,show 3004+250=3254 by decide]
  rw [dpRunB_append,check13]
  have hlen13 : chunk13.length=250 := by decide
  rw [hlen13,show 3254+250=3504 by decide]
  exact check14
theorem shortDP_bound : (dpValuePartialC .triple bStages (10^40) 48 3751:ℝ)/10^40≤(984210:ℝ)/1000000 := by
  unfold dpValuePartialC
  rw [← tabData_eq]
  change (maxV (dpRunB .triple tabData bStages (bStages.take 3751) 3 (store0.take 4) states0).2:ℝ)/10^40≤_
  rw [shortCheckAll]
  norm_num [states15,maxV]
end compacttriple
end BinaryRuleCheck
end NDCSGeneral
