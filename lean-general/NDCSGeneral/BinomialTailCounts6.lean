import NDCSGeneral.BinomialTailCounts5
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard48 : (primesBetween 2097152 2359296).card≤17903 := by
  have hset : (fineBlock 2097152 65536 4).toFinset = primesBetween 2097152 2359296 := by
    exact fineBlock_set 2097152 65536 4 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 2097152 65536 4).length≤17903 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard49 : (primesBetween 2359296 2621440).card≤17794 := by
  have hset : (fineBlock 2359296 65536 4).toFinset = primesBetween 2359296 2621440 := by
    exact fineBlock_set 2359296 65536 4 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 2359296 65536 4).length≤17794 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard50 : (primesBetween 2621440 2883584).card≤17706 := by
  have hset : (fineBlock 2621440 65536 4).toFinset = primesBetween 2621440 2883584 := by
    exact fineBlock_set 2621440 65536 4 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 2621440 65536 4).length≤17706 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard51 : (primesBetween 2883584 3145728).card≤17535 := by
  have hset : (fineBlock 2883584 65536 4).toFinset = primesBetween 2883584 3145728 := by
    exact fineBlock_set 2883584 65536 4 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 2883584 65536 4).length≤17535 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard52 : (primesBetween 3145728 3407872).card≤17520 := by
  have hset : (fineBlock 3145728 65536 4).toFinset = primesBetween 3145728 3407872 := by
    exact fineBlock_set 3145728 65536 4 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 3145728 65536 4).length≤17520 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard53 : (primesBetween 3407872 3670016).card≤17309 := by
  have hset : (fineBlock 3407872 65536 4).toFinset = primesBetween 3407872 3670016 := by
    exact fineBlock_set 3407872 65536 4 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 3407872 65536 4).length≤17309 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard54 : (primesBetween 3670016 3932160).card≤17359 := by
  have hset : (fineBlock 3670016 65536 4).toFinset = primesBetween 3670016 3932160 := by
    exact fineBlock_set 3670016 65536 4 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 3670016 65536 4).length≤17359 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard55 : (primesBetween 3932160 4194304).card≤17210 := by
  have hset : (fineBlock 3932160 65536 4).toFinset = primesBetween 3932160 4194304 := by
    exact fineBlock_set 3932160 65536 4 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 3932160 65536 4).length≤17210 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
end NDCSGeneral
