import NDCSGeneral.BinomialTailCounts7
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard64 : (primesBetween 8388608 9437184).card≤65523 := by
  have hset : (fineBlock 8388608 65536 16).toFinset = primesBetween 8388608 9437184 := by
    exact fineBlock_set 8388608 65536 16 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 8388608 65536 16).length≤65523 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard65 : (primesBetween 9437184 10485760).card≤65030 := by
  have hset : (fineBlock 9437184 65536 16).toFinset = primesBetween 9437184 10485760 := by
    exact fineBlock_set 9437184 65536 16 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 9437184 65536 16).length≤65030 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard66 : (primesBetween 10485760 11534336).card≤64685 := by
  have hset : (fineBlock 10485760 65536 16).toFinset = primesBetween 10485760 11534336 := by
    exact fineBlock_set 10485760 65536 16 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 10485760 65536 16).length≤64685 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard67 : (primesBetween 11534336 12582912).card≤64348 := by
  have hset : (fineBlock 11534336 65536 16).toFinset = primesBetween 11534336 12582912 := by
    exact fineBlock_set 11534336 65536 16 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 11534336 65536 16).length≤64348 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard68 : (primesBetween 12582912 13631488).card≤63893 := by
  have hset : (fineBlock 12582912 65536 16).toFinset = primesBetween 12582912 13631488 := by
    exact fineBlock_set 12582912 65536 16 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 12582912 65536 16).length≤63893 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard69 : (primesBetween 13631488 14680064).card≤63709 := by
  have hset : (fineBlock 13631488 65536 16).toFinset = primesBetween 13631488 14680064 := by
    exact fineBlock_set 13631488 65536 16 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 13631488 65536 16).length≤63709 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard70 : (primesBetween 14680064 15728640).card≤63382 := by
  have hset : (fineBlock 14680064 65536 16).toFinset = primesBetween 14680064 15728640 := by
    exact fineBlock_set 14680064 65536 16 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 14680064 65536 16).length≤63382 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard71 : (primesBetween 15728640 16777216).card≤63138 := by
  have hset : (fineBlock 15728640 65536 16).toFinset = primesBetween 15728640 16777216 := by
    exact fineBlock_set 15728640 65536 16 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 15728640 65536 16).length≤63138 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
end NDCSGeneral
