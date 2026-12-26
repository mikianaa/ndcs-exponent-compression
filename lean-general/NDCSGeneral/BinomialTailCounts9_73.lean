import NDCSGeneral.BinomialTailCounts9_72
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard73_0 : (primesBetween 18874368 19398656).card≤31229 := by
  have hset : (fineBlock 18874368 65536 8).toFinset = primesBetween 18874368 19398656 := by
    exact fineBlock_set 18874368 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 18874368 65536 8).length≤31229 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard73_1 : (primesBetween 19398656 19922944).card≤31213 := by
  have hset : (fineBlock 19398656 65536 8).toFinset = primesBetween 19398656 19922944 := by
    exact fineBlock_set 19398656 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 19398656 65536 8).length≤31213 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard73_2 : (primesBetween 19922944 20447232).card≤31095 := by
  have hset : (fineBlock 19922944 65536 8).toFinset = primesBetween 19922944 20447232 := by
    exact fineBlock_set 19922944 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 19922944 65536 8).length≤31095 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard73_3 : (primesBetween 20447232 20971520).card≤31124 := by
  have hset : (fineBlock 20447232 65536 8).toFinset = primesBetween 20447232 20971520 := by
    exact fineBlock_set 20447232 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 20447232 65536 8).length≤31124 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard73 : (primesBetween 18874368 20971520).card≤124661 := by
  rw [primesBetween_split 18874368 19398656 20971520 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 18874368 19398656 20971520)]
  rw [primesBetween_split 19398656 19922944 20971520 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 19398656 19922944 20971520)]
  rw [primesBetween_split 19922944 20447232 20971520 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 19922944 20447232 20971520)]
  have h0 := binomialCard73_0
  have h1 := binomialCard73_1
  have h2 := binomialCard73_2
  have h3 := binomialCard73_3
  omega
end NDCSGeneral
