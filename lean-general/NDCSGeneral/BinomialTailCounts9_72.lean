import NDCSGeneral.BinomialTailCounts8
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard72_0 : (primesBetween 16777216 17301504).card≤31505 := by
  have hset : (fineBlock 16777216 65536 8).toFinset = primesBetween 16777216 17301504 := by
    exact fineBlock_set 16777216 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 16777216 65536 8).length≤31505 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard72_1 : (primesBetween 17301504 17825792).card≤31503 := by
  have hset : (fineBlock 17301504 65536 8).toFinset = primesBetween 17301504 17825792 := by
    exact fineBlock_set 17301504 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 17301504 65536 8).length≤31503 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard72_2 : (primesBetween 17825792 18350080).card≤31388 := by
  have hset : (fineBlock 17825792 65536 8).toFinset = primesBetween 17825792 18350080 := by
    exact fineBlock_set 17825792 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 17825792 65536 8).length≤31388 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard72_3 : (primesBetween 18350080 18874368).card≤31302 := by
  have hset : (fineBlock 18350080 65536 8).toFinset = primesBetween 18350080 18874368 := by
    exact fineBlock_set 18350080 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 18350080 65536 8).length≤31302 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard72 : (primesBetween 16777216 18874368).card≤125698 := by
  rw [primesBetween_split 16777216 17301504 18874368 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 16777216 17301504 18874368)]
  rw [primesBetween_split 17301504 17825792 18874368 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 17301504 17825792 18874368)]
  rw [primesBetween_split 17825792 18350080 18874368 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 17825792 18350080 18874368)]
  have h0 := binomialCard72_0
  have h1 := binomialCard72_1
  have h2 := binomialCard72_2
  have h3 := binomialCard72_3
  omega
end NDCSGeneral
