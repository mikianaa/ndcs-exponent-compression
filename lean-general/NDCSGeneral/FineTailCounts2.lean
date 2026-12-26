import NDCSGeneral.FineTailCounts1
namespace NDCSGeneral
open NDCS Finset Real
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem fineCard16 : (primesBetween 524288 655360).card ≤ 9838 := by
  have hset : (fineBlock 524288 65536 2).toFinset = primesBetween 524288 655360 := by
    exact fineBlock_set 524288 65536 2 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 524288 65536 2).length ≤ 9838 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard17 : (primesBetween 655360 786432).card ≤ 9718 := by
  have hset : (fineBlock 655360 65536 2).toFinset = primesBetween 655360 786432 := by
    exact fineBlock_set 655360 65536 2 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 655360 65536 2).length ≤ 9718 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard18 : (primesBetween 786432 917504).card ≤ 9601 := by
  have hset : (fineBlock 786432 65536 2).toFinset = primesBetween 786432 917504 := by
    exact fineBlock_set 786432 65536 2 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 786432 65536 2).length ≤ 9601 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard19 : (primesBetween 917504 1048576).card ≤ 9478 := by
  have hset : (fineBlock 917504 65536 2).toFinset = primesBetween 917504 1048576 := by
    exact fineBlock_set 917504 65536 2 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 917504 65536 2).length ≤ 9478 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard20 : (primesBetween 1048576 1310720).card ≤ 18761 := by
  have hset : (fineBlock 1048576 65536 4).toFinset = primesBetween 1048576 1310720 := by
    exact fineBlock_set 1048576 65536 4 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 1048576 65536 4).length ≤ 18761 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard21 : (primesBetween 1310720 1572864).card ≤ 18482 := by
  have hset : (fineBlock 1310720 65536 4).toFinset = primesBetween 1310720 1572864 := by
    exact fineBlock_set 1310720 65536 4 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 1310720 65536 4).length ≤ 18482 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard22 : (primesBetween 1572864 1835008).card ≤ 18256 := by
  have hset : (fineBlock 1572864 65536 4).toFinset = primesBetween 1572864 1835008 := by
    exact fineBlock_set 1572864 65536 4 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 1572864 65536 4).length ≤ 18256 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard23 : (primesBetween 1835008 2097152).card ≤ 18087 := by
  have hset : (fineBlock 1835008 65536 4).toFinset = primesBetween 1835008 2097152 := by
    exact fineBlock_set 1835008 65536 4 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 1835008 65536 4).length ≤ 18087 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

end NDCSGeneral
