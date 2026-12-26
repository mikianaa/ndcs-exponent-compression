import NDCSGeneral.BinomialTailCounts1
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard16 : (primesBetween 131072 147456).card≤1380 := by
  have hset : (fineBlock 131072 16384 1).toFinset = primesBetween 131072 147456 := by
    exact fineBlock_set 131072 16384 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 131072 16384 1).length≤1380 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard17 : (primesBetween 147456 163840).card≤1368 := by
  have hset : (fineBlock 147456 16384 1).toFinset = primesBetween 147456 163840 := by
    exact fineBlock_set 147456 16384 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 147456 16384 1).length≤1368 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard18 : (primesBetween 163840 180224).card≤1358 := by
  have hset : (fineBlock 163840 16384 1).toFinset = primesBetween 163840 180224 := by
    exact fineBlock_set 163840 16384 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 163840 16384 1).length≤1358 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard19 : (primesBetween 180224 196608).card≤1347 := by
  have hset : (fineBlock 180224 16384 1).toFinset = primesBetween 180224 196608 := by
    exact fineBlock_set 180224 16384 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 180224 16384 1).length≤1347 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard20 : (primesBetween 196608 212992).card≤1341 := by
  have hset : (fineBlock 196608 16384 1).toFinset = primesBetween 196608 212992 := by
    exact fineBlock_set 196608 16384 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 196608 16384 1).length≤1341 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard21 : (primesBetween 212992 229376).card≤1334 := by
  have hset : (fineBlock 212992 16384 1).toFinset = primesBetween 212992 229376 := by
    exact fineBlock_set 212992 16384 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 212992 16384 1).length≤1334 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard22 : (primesBetween 229376 245760).card≤1316 := by
  have hset : (fineBlock 229376 16384 1).toFinset = primesBetween 229376 245760 := by
    exact fineBlock_set 229376 16384 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 229376 16384 1).length≤1316 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard23 : (primesBetween 245760 262144).card≤1305 := by
  have hset : (fineBlock 245760 16384 1).toFinset = primesBetween 245760 262144 := by
    exact fineBlock_set 245760 16384 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 245760 16384 1).length≤1305 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
end NDCSGeneral
