import NDCSGeneral.FineTailCounts0
namespace NDCSGeneral
open NDCS Finset Real
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem fineCard8 : (primesBetween 131072 163840).card ≤ 2748 := by
  have hset : (fineBlock 131072 32768 1).toFinset = primesBetween 131072 163840 := by
    exact fineBlock_set 131072 32768 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 131072 32768 1).length ≤ 2748 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard9 : (primesBetween 163840 196608).card ≤ 2705 := by
  have hset : (fineBlock 163840 32768 1).toFinset = primesBetween 163840 196608 := by
    exact fineBlock_set 163840 32768 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 163840 32768 1).length ≤ 2705 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard10 : (primesBetween 196608 229376).card ≤ 2675 := by
  have hset : (fineBlock 196608 32768 1).toFinset = primesBetween 196608 229376 := by
    exact fineBlock_set 196608 32768 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 196608 32768 1).length ≤ 2675 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard11 : (primesBetween 229376 262144).card ≤ 2621 := by
  have hset : (fineBlock 229376 32768 1).toFinset = primesBetween 229376 262144 := by
    exact fineBlock_set 229376 32768 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 229376 32768 1).length ≤ 2621 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard12 : (primesBetween 262144 327680).card ≤ 5223 := by
  have hset : (fineBlock 262144 65536 1).toFinset = primesBetween 262144 327680 := by
    exact fineBlock_set 262144 65536 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 262144 65536 1).length ≤ 5223 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard13 : (primesBetween 327680 393216).card ≤ 5112 := by
  have hset : (fineBlock 327680 65536 1).toFinset = primesBetween 327680 393216 := by
    exact fineBlock_set 327680 65536 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 327680 65536 1).length ≤ 5112 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard14 : (primesBetween 393216 458752).card ≤ 5033 := by
  have hset : (fineBlock 393216 65536 1).toFinset = primesBetween 393216 458752 := by
    exact fineBlock_set 393216 65536 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 393216 65536 1).length ≤ 5033 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard15 : (primesBetween 458752 524288).card ≤ 5022 := by
  have hset : (fineBlock 458752 65536 1).toFinset = primesBetween 458752 524288 := by
    exact fineBlock_set 458752 65536 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 458752 65536 1).length ≤ 5022 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

end NDCSGeneral
