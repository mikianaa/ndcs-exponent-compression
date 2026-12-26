import NDCSGeneral.BinomialTailCounts3
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard32 : (primesBetween 524288 589824).card≤4950 := by
  have hset : (fineBlock 524288 65536 1).toFinset = primesBetween 524288 589824 := by
    exact fineBlock_set 524288 65536 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 524288 65536 1).length≤4950 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard33 : (primesBetween 589824 655360).card≤4888 := by
  have hset : (fineBlock 589824 65536 1).toFinset = primesBetween 589824 655360 := by
    exact fineBlock_set 589824 65536 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 589824 65536 1).length≤4888 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard34 : (primesBetween 655360 720896).card≤4868 := by
  have hset : (fineBlock 655360 65536 1).toFinset = primesBetween 655360 720896 := by
    exact fineBlock_set 655360 65536 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 655360 65536 1).length≤4868 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard35 : (primesBetween 720896 786432).card≤4850 := by
  have hset : (fineBlock 720896 65536 1).toFinset = primesBetween 720896 786432 := by
    exact fineBlock_set 720896 65536 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 720896 65536 1).length≤4850 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard36 : (primesBetween 786432 851968).card≤4817 := by
  have hset : (fineBlock 786432 65536 1).toFinset = primesBetween 786432 851968 := by
    exact fineBlock_set 786432 65536 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 786432 65536 1).length≤4817 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard37 : (primesBetween 851968 917504).card≤4784 := by
  have hset : (fineBlock 851968 65536 1).toFinset = primesBetween 851968 917504 := by
    exact fineBlock_set 851968 65536 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 851968 65536 1).length≤4784 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard38 : (primesBetween 917504 983040).card≤4732 := by
  have hset : (fineBlock 917504 65536 1).toFinset = primesBetween 917504 983040 := by
    exact fineBlock_set 917504 65536 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 917504 65536 1).length≤4732 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard39 : (primesBetween 983040 1048576).card≤4746 := by
  have hset : (fineBlock 983040 65536 1).toFinset = primesBetween 983040 1048576 := by
    exact fineBlock_set 983040 65536 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 983040 65536 1).length≤4746 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
end NDCSGeneral
