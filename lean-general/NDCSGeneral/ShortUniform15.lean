import NDCSGeneral.ShortUniformTail
namespace NDCSGeneral
namespace ShortUniform
open NDCS Finset CertStep GridCert SquarefreeGrid Average7Prefix BinaryRuleCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] bStages run
def pref15 : List Stage := bChunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14
def suff15 : List Stage := chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19
theorem split15 : bStages=pref15++suff15 := by unfold bStages pref15 suff15; simp only [List.append_assoc]
theorem preLen15 : pref15.length=3751 := by decide +kernel
theorem preTake15 : bStages.take 3751=pref15 := by rw [split15,← preLen15,List.take_append_length]
theorem preRun15 : run uniformRuleRows pref15 uSt0.1 uSt0.2=uSt15 := by
  unfold pref15
  simp only [List.append_assoc]
  rw [run_append,uCheck0]
  rw [run_append,uCheck1]
  rw [run_append,uCheck2]
  rw [run_append,uCheck3]
  rw [run_append,uCheck4]
  rw [run_append,uCheck5]
  rw [run_append,uCheck6]
  rw [run_append,uCheck7]
  rw [run_append,uCheck8]
  rw [run_append,uCheck9]
  rw [run_append,uCheck10]
  rw [run_append,uCheck11]
  rw [run_append,uCheck12]
  rw [run_append,uCheck13]
  exact uCheck14
theorem suffRun15 : run uniformRuleRows suff15 uSt15.1 uSt15.2=uSt20 := by
  unfold suff15
  simp only [List.append_assoc]
  rw [run_append,uCheck15]
  rw [run_append,uCheck16]
  rw [run_append,uCheck17]
  rw [run_append,uCheck18]
  exact uCheck19
end ShortUniform
end NDCSGeneral
