import NDCSGeneral.FineTailCounts0
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard0 : (primesBetween 48611 50726).card≤198 := by
  have hset : (fineBlock 48611 2115 1).toFinset = primesBetween 48611 50726 := by
    exact fineBlock_set 48611 2115 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 48611 2115 1).length≤198 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard1 : (primesBetween 50726 52842).card≤194 := by
  have hset : (fineBlock 50726 2116 1).toFinset = primesBetween 50726 52842 := by
    exact fineBlock_set 50726 2116 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 50726 2116 1).length≤194 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard2 : (primesBetween 52842 54957).card≤194 := by
  have hset : (fineBlock 52842 2115 1).toFinset = primesBetween 52842 54957 := by
    exact fineBlock_set 52842 2115 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 52842 2115 1).length≤194 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard3 : (primesBetween 54957 57073).card≤201 := by
  have hset : (fineBlock 54957 2116 1).toFinset = primesBetween 54957 57073 := by
    exact fineBlock_set 54957 2116 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 54957 2116 1).length≤201 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard4 : (primesBetween 57073 59189).card≤197 := by
  have hset : (fineBlock 57073 2116 1).toFinset = primesBetween 57073 59189 := by
    exact fineBlock_set 57073 2116 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 57073 2116 1).length≤197 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard5 : (primesBetween 59189 61304).card≤184 := by
  have hset : (fineBlock 59189 2115 1).toFinset = primesBetween 59189 61304 := by
    exact fineBlock_set 59189 2115 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 59189 2115 1).length≤184 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard6 : (primesBetween 61304 63420).card≤188 := by
  have hset : (fineBlock 61304 2116 1).toFinset = primesBetween 61304 63420 := by
    exact fineBlock_set 61304 2116 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 61304 2116 1).length≤188 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard7 : (primesBetween 63420 65536).card≤186 := by
  have hset : (fineBlock 63420 2116 1).toFinset = primesBetween 63420 65536 := by
    exact fineBlock_set 63420 2116 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 63420 2116 1).length≤186 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
end NDCSGeneral
