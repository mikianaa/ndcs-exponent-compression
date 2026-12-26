import NDCSGeneral.BinaryRuleShortForkSmall4
namespace NDCSGeneral
namespace BinaryRuleCheck
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace shortfork
def smallPrefix : List Stage := smallChunk0 ++ smallChunk1 ++ smallChunk2 ++ smallChunk3 ++ smallChunk4
theorem smallPrefix_eq : bStages.take 251=smallPrefix := by decide +kernel
theorem shortCheckAll : dpRunB .fork tabData bStages (bStages.take 251) 3 (store0.take 4) states0=(smallStore5,smallStates5) := by
  rw [smallPrefix_eq]
  unfold smallPrefix
  simp only [List.append_assoc]
  rw [dpRunB_append,smallCheck0]
  have hl0 : smallChunk0.length=51 := by decide
  rw [hl0,show 3+51=54 by decide]
  rw [dpRunB_append,smallCheck1]
  have hl1 : smallChunk1.length=50 := by decide
  rw [hl1,show 54+50=104 by decide]
  rw [dpRunB_append,smallCheck2]
  have hl2 : smallChunk2.length=50 := by decide
  rw [hl2,show 104+50=154 by decide]
  rw [dpRunB_append,smallCheck3]
  have hl3 : smallChunk3.length=50 := by decide
  rw [hl3,show 154+50=204 by decide]
  exact smallCheck4
theorem shortDP_bound : (dpValuePartialC .fork bStages (10^40) 48 251:ℝ)/10^40≤(771634:ℝ)/1000000 := by
  unfold dpValuePartialC
  rw [← tabData_eq]
  change (maxV (dpRunB .fork tabData bStages (bStages.take 251) 3 (store0.take 4) states0).2:ℝ)/10^40≤_
  rw [shortCheckAll]
  norm_num [smallStates5,maxV]
end shortfork
end BinaryRuleCheck
end NDCSGeneral
