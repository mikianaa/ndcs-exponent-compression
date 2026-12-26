import NDCSGeneral.FineTailCounts2
namespace NDCSGeneral
open NDCS Finset Real
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem fineCard24 : (primesBetween 2097152 2621440).card ≤ 35697 := by
  have hset : (fineBlock 2097152 65536 8).toFinset = primesBetween 2097152 2621440 := by
    exact fineBlock_set 2097152 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 2097152 65536 8).length ≤ 35697 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard25 : (primesBetween 2621440 3145728).card ≤ 35241 := by
  have hset : (fineBlock 2621440 65536 8).toFinset = primesBetween 2621440 3145728 := by
    exact fineBlock_set 2621440 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 2621440 65536 8).length ≤ 35241 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard26 : (primesBetween 3145728 3670016).card ≤ 34829 := by
  have hset : (fineBlock 3145728 65536 8).toFinset = primesBetween 3145728 3670016 := by
    exact fineBlock_set 3145728 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 3145728 65536 8).length ≤ 34829 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard27 : (primesBetween 3670016 4194304).card ≤ 34569 := by
  have hset : (fineBlock 3670016 65536 8).toFinset = primesBetween 3670016 4194304 := by
    exact fineBlock_set 3670016 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 3670016 65536 8).length ≤ 34569 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard28 : (primesBetween 4194304 5242880).card ≤ 68248 := by
  have hset : (fineBlock 4194304 65536 16).toFinset = primesBetween 4194304 5242880 := by
    exact fineBlock_set 4194304 65536 16 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 4194304 65536 16).length ≤ 68248 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard29 : (primesBetween 5242880 6291456).card ≤ 67307 := by
  have hset : (fineBlock 5242880 65536 16).toFinset = primesBetween 5242880 6291456 := by
    exact fineBlock_set 5242880 65536 16 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 5242880 65536 16).length ≤ 67307 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard30 : (primesBetween 6291456 7340032).card ≤ 66675 := by
  have hset : (fineBlock 6291456 65536 16).toFinset = primesBetween 6291456 7340032 := by
    exact fineBlock_set 6291456 65536 16 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 6291456 65536 16).length ≤ 66675 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

theorem fineCard31 : (primesBetween 7340032 8388608).card ≤ 65986 := by
  have hset : (fineBlock 7340032 65536 16).toFinset = primesBetween 7340032 8388608 := by
    exact fineBlock_set 7340032 65536 16 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 7340032 65536 16).length ≤ 65986 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc

end NDCSGeneral
