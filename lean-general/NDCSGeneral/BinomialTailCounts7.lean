import NDCSGeneral.BinomialTailCounts6
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard56 : (primesBetween 4194304 4718592).card≤34230 := by
  have hset : (fineBlock 4194304 65536 8).toFinset = primesBetween 4194304 4718592 := by
    exact fineBlock_set 4194304 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 4194304 65536 8).length≤34230 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard57 : (primesBetween 4718592 5242880).card≤34018 := by
  have hset : (fineBlock 4718592 65536 8).toFinset = primesBetween 4718592 5242880 := by
    exact fineBlock_set 4718592 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 4718592 65536 8).length≤34018 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard58 : (primesBetween 5242880 5767168).card≤33711 := by
  have hset : (fineBlock 5242880 65536 8).toFinset = primesBetween 5242880 5767168 := by
    exact fineBlock_set 5242880 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 5242880 65536 8).length≤33711 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard59 : (primesBetween 5767168 6291456).card≤33596 := by
  have hset : (fineBlock 5767168 65536 8).toFinset = primesBetween 5767168 6291456 := by
    exact fineBlock_set 5767168 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 5767168 65536 8).length≤33596 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard60 : (primesBetween 6291456 6815744).card≤33379 := by
  have hset : (fineBlock 6291456 65536 8).toFinset = primesBetween 6291456 6815744 := by
    exact fineBlock_set 6291456 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 6291456 65536 8).length≤33379 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard61 : (primesBetween 6815744 7340032).card≤33296 := by
  have hset : (fineBlock 6815744 65536 8).toFinset = primesBetween 6815744 7340032 := by
    exact fineBlock_set 6815744 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 6815744 65536 8).length≤33296 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard62 : (primesBetween 7340032 7864320).card≤33075 := by
  have hset : (fineBlock 7340032 65536 8).toFinset = primesBetween 7340032 7864320 := by
    exact fineBlock_set 7340032 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 7340032 65536 8).length≤33075 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard63 : (primesBetween 7864320 8388608).card≤32911 := by
  have hset : (fineBlock 7864320 65536 8).toFinset = primesBetween 7864320 8388608 := by
    exact fineBlock_set 7864320 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 7864320 65536 8).length≤32911 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
end NDCSGeneral
