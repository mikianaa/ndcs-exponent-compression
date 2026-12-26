import NDCSGeneral.BinaryRuleShortStarSmall19
namespace NDCSGeneral
namespace BinaryRuleCheck
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace shortstar
def smallPrefix : List Stage := smallChunk0 ++ smallChunk1 ++ smallChunk2 ++ smallChunk3 ++ smallChunk4 ++ smallChunk5 ++ smallChunk6 ++ smallChunk7 ++ smallChunk8 ++ smallChunk9 ++ smallChunk10 ++ smallChunk11 ++ smallChunk12 ++ smallChunk13 ++ smallChunk14 ++ smallChunk15 ++ smallChunk16 ++ smallChunk17 ++ smallChunk18 ++ smallChunk19
theorem smallPrefix_eq : bStages.take 1001=smallPrefix := by decide +kernel
theorem shortCheckAll : dpRunB .star tabData bStages (bStages.take 1001) 3 (store0.take 5) states0=(smallStore20,smallStates20) := by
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
  rw [dpRunB_append,smallCheck4]
  have hl4 : smallChunk4.length=50 := by decide
  rw [hl4,show 204+50=254 by decide]
  rw [dpRunB_append,smallCheck5]
  have hl5 : smallChunk5.length=50 := by decide
  rw [hl5,show 254+50=304 by decide]
  rw [dpRunB_append,smallCheck6]
  have hl6 : smallChunk6.length=50 := by decide
  rw [hl6,show 304+50=354 by decide]
  rw [dpRunB_append,smallCheck7]
  have hl7 : smallChunk7.length=50 := by decide
  rw [hl7,show 354+50=404 by decide]
  rw [dpRunB_append,smallCheck8]
  have hl8 : smallChunk8.length=50 := by decide
  rw [hl8,show 404+50=454 by decide]
  rw [dpRunB_append,smallCheck9]
  have hl9 : smallChunk9.length=50 := by decide
  rw [hl9,show 454+50=504 by decide]
  rw [dpRunB_append,smallCheck10]
  have hl10 : smallChunk10.length=50 := by decide
  rw [hl10,show 504+50=554 by decide]
  rw [dpRunB_append,smallCheck11]
  have hl11 : smallChunk11.length=50 := by decide
  rw [hl11,show 554+50=604 by decide]
  rw [dpRunB_append,smallCheck12]
  have hl12 : smallChunk12.length=50 := by decide
  rw [hl12,show 604+50=654 by decide]
  rw [dpRunB_append,smallCheck13]
  have hl13 : smallChunk13.length=50 := by decide
  rw [hl13,show 654+50=704 by decide]
  rw [dpRunB_append,smallCheck14]
  have hl14 : smallChunk14.length=50 := by decide
  rw [hl14,show 704+50=754 by decide]
  rw [dpRunB_append,smallCheck15]
  have hl15 : smallChunk15.length=50 := by decide
  rw [hl15,show 754+50=804 by decide]
  rw [dpRunB_append,smallCheck16]
  have hl16 : smallChunk16.length=50 := by decide
  rw [hl16,show 804+50=854 by decide]
  rw [dpRunB_append,smallCheck17]
  have hl17 : smallChunk17.length=50 := by decide
  rw [hl17,show 854+50=904 by decide]
  rw [dpRunB_append,smallCheck18]
  have hl18 : smallChunk18.length=50 := by decide
  rw [hl18,show 904+50=954 by decide]
  exact smallCheck19
theorem shortDP_bound : (dpValuePartialC .star bStages (10^40) 48 1001:ℝ)/10^40≤(954198:ℝ)/1000000 := by
  unfold dpValuePartialC
  rw [← tabData_eq]
  change (maxV (dpRunB .star tabData bStages (bStages.take 1001) 3 (store0.take 5) states0).2:ℝ)/10^40≤_
  rw [shortCheckAll]
  norm_num [smallStates20,maxV]
end shortstar
end BinaryRuleCheck
end NDCSGeneral
