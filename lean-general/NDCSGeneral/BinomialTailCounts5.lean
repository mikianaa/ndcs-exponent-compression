import NDCSGeneral.BinomialTailCounts4
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard40 : (primesBetween 1048576 1179648).card≤9440 := by
  have hset : (fineBlock 1048576 65536 2).toFinset = primesBetween 1048576 1179648 := by
    exact fineBlock_set 1048576 65536 2 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 1048576 65536 2).length≤9440 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard41 : (primesBetween 1179648 1310720).card≤9321 := by
  have hset : (fineBlock 1179648 65536 2).toFinset = primesBetween 1179648 1310720 := by
    exact fineBlock_set 1179648 65536 2 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 1179648 65536 2).length≤9321 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard42 : (primesBetween 1310720 1441792).card≤9270 := by
  have hset : (fineBlock 1310720 65536 2).toFinset = primesBetween 1310720 1441792 := by
    exact fineBlock_set 1310720 65536 2 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 1310720 65536 2).length≤9270 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard43 : (primesBetween 1441792 1572864).card≤9212 := by
  have hset : (fineBlock 1441792 65536 2).toFinset = primesBetween 1441792 1572864 := by
    exact fineBlock_set 1441792 65536 2 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 1441792 65536 2).length≤9212 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard44 : (primesBetween 1572864 1703936).card≤9145 := by
  have hset : (fineBlock 1572864 65536 2).toFinset = primesBetween 1572864 1703936 := by
    exact fineBlock_set 1572864 65536 2 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 1572864 65536 2).length≤9145 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard45 : (primesBetween 1703936 1835008).card≤9111 := by
  have hset : (fineBlock 1703936 65536 2).toFinset = primesBetween 1703936 1835008 := by
    exact fineBlock_set 1703936 65536 2 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 1703936 65536 2).length≤9111 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard46 : (primesBetween 1835008 1966080).card≤9081 := by
  have hset : (fineBlock 1835008 65536 2).toFinset = primesBetween 1835008 1966080 := by
    exact fineBlock_set 1835008 65536 2 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 1835008 65536 2).length≤9081 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard47 : (primesBetween 1966080 2097152).card≤9006 := by
  have hset : (fineBlock 1966080 65536 2).toFinset = primesBetween 1966080 2097152 := by
    exact fineBlock_set 1966080 65536 2 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 1966080 65536 2).length≤9006 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
end NDCSGeneral
