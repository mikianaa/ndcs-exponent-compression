import NDCSGeneral.BinaryRuleFastRank4G3
namespace NDCSGeneral
namespace BinaryRuleCheck
namespace fastrank4
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
attribute [local irreducible] dpRunB

theorem checkAll : dpRunB .rank4 tabData bStages bStages 3 store0 states0=(store20,states20) := by
  conv_lhs => arg 4; unfold bStages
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
  rw [dpRunB_append,check14]
  have hlen14 : chunk14.length=250 := by decide
  rw [hlen14,show 3504+250=3754 by decide]
  rw [dpRunB_append,check15]
  have hlen15 : chunk15.length=250 := by decide
  rw [hlen15,show 3754+250=4004 by decide]
  rw [dpRunB_append,check16]
  have hlen16 : chunk16.length=250 := by decide
  rw [hlen16,show 4004+250=4254 by decide]
  rw [dpRunB_append,check17]
  have hlen17 : chunk17.length=250 := by decide
  rw [hlen17,show 4254+250=4504 by decide]
  rw [dpRunB_append,check18]
  have hlen18 : chunk18.length=250 := by decide
  rw [hlen18,show 4504+250=4754 by decide]
  exact check19
end fastrank4
end BinaryRuleCheck
end NDCSGeneral
