import NDCSGeneral.BinomialTailCounts2
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard24 : (primesBetween 262144 294912).card≤2607 := by
  have hset : (fineBlock 262144 32768 1).toFinset = primesBetween 262144 294912 := by
    exact fineBlock_set 262144 32768 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 262144 32768 1).length≤2607 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard25 : (primesBetween 294912 327680).card≤2616 := by
  have hset : (fineBlock 294912 32768 1).toFinset = primesBetween 294912 327680 := by
    exact fineBlock_set 294912 32768 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 294912 32768 1).length≤2616 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard26 : (primesBetween 327680 360448).card≤2566 := by
  have hset : (fineBlock 327680 32768 1).toFinset = primesBetween 327680 360448 := by
    exact fineBlock_set 327680 32768 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 327680 32768 1).length≤2566 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard27 : (primesBetween 360448 393216).card≤2546 := by
  have hset : (fineBlock 360448 32768 1).toFinset = primesBetween 360448 393216 := by
    exact fineBlock_set 360448 32768 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 360448 32768 1).length≤2546 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard28 : (primesBetween 393216 425984).card≤2516 := by
  have hset : (fineBlock 393216 32768 1).toFinset = primesBetween 393216 425984 := by
    exact fineBlock_set 393216 32768 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 393216 32768 1).length≤2516 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard29 : (primesBetween 425984 458752).card≤2517 := by
  have hset : (fineBlock 425984 32768 1).toFinset = primesBetween 425984 458752 := by
    exact fineBlock_set 425984 32768 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 425984 32768 1).length≤2517 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard30 : (primesBetween 458752 491520).card≤2515 := by
  have hset : (fineBlock 458752 32768 1).toFinset = primesBetween 458752 491520 := by
    exact fineBlock_set 458752 32768 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 458752 32768 1).length≤2515 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard31 : (primesBetween 491520 524288).card≤2507 := by
  have hset : (fineBlock 491520 32768 1).toFinset = primesBetween 491520 524288 := by
    exact fineBlock_set 491520 32768 1 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 491520 32768 1).length≤2507 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
end NDCSGeneral
