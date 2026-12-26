import NDCSGeneral.BinomialTailCounts0
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard8 : (primesBetween 65536 73728).card≤739 := by
  have hset : (fineBlock 65536 8192 1).toFinset = primesBetween 65536 73728 := by
    exact fineBlock_set 65536 8192 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 65536 8192 1).length≤739 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard9 : (primesBetween 73728 81920).card≤728 := by
  have hset : (fineBlock 73728 8192 1).toFinset = primesBetween 73728 81920 := by
    exact fineBlock_set 73728 8192 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 73728 8192 1).length≤728 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard10 : (primesBetween 81920 90112).card≤718 := by
  have hset : (fineBlock 81920 8192 1).toFinset = primesBetween 81920 90112 := by
    exact fineBlock_set 81920 8192 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 81920 8192 1).length≤718 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard11 : (primesBetween 90112 98304).card≤712 := by
  have hset : (fineBlock 90112 8192 1).toFinset = primesBetween 90112 98304 := by
    exact fineBlock_set 90112 8192 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 90112 8192 1).length≤712 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard12 : (primesBetween 98304 106496).card≤712 := by
  have hset : (fineBlock 98304 8192 1).toFinset = primesBetween 98304 106496 := by
    exact fineBlock_set 98304 8192 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 98304 8192 1).length≤712 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard13 : (primesBetween 106496 114688).card≤695 := by
  have hset : (fineBlock 106496 8192 1).toFinset = primesBetween 106496 114688 := by
    exact fineBlock_set 106496 8192 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 106496 8192 1).length≤695 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard14 : (primesBetween 114688 122880).card≤708 := by
  have hset : (fineBlock 114688 8192 1).toFinset = primesBetween 114688 122880 := by
    exact fineBlock_set 114688 8192 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 114688 8192 1).length≤708 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard15 : (primesBetween 122880 131072).card≤697 := by
  have hset : (fineBlock 122880 8192 1).toFinset = primesBetween 122880 131072 := by
    exact fineBlock_set 122880 8192 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 122880 8192 1).length≤697 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
end NDCSGeneral
