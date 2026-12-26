import NDCSGeneral.BinomialTailCounts9_74
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard75_0 : (primesBetween 23068672 23592960).card≤30860 := by
  have hset : (fineBlock 23068672 65536 8).toFinset = primesBetween 23068672 23592960 := by
    exact fineBlock_set 23068672 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 23068672 65536 8).length≤30860 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard75_1 : (primesBetween 23592960 24117248).card≤30849 := by
  have hset : (fineBlock 23592960 65536 8).toFinset = primesBetween 23592960 24117248 := by
    exact fineBlock_set 23592960 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 23592960 65536 8).length≤30849 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard75_2 : (primesBetween 24117248 24641536).card≤30856 := by
  have hset : (fineBlock 24117248 65536 8).toFinset = primesBetween 24117248 24641536 := by
    exact fineBlock_set 24117248 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 24117248 65536 8).length≤30856 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard75_3 : (primesBetween 24641536 25165824).card≤30783 := by
  have hset : (fineBlock 24641536 65536 8).toFinset = primesBetween 24641536 25165824 := by
    exact fineBlock_set 24641536 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 24641536 65536 8).length≤30783 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard75 : (primesBetween 23068672 25165824).card≤123348 := by
  rw [primesBetween_split 23068672 23592960 25165824 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 23068672 23592960 25165824)]
  rw [primesBetween_split 23592960 24117248 25165824 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 23592960 24117248 25165824)]
  rw [primesBetween_split 24117248 24641536 25165824 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 24117248 24641536 25165824)]
  have h0 := binomialCard75_0
  have h1 := binomialCard75_1
  have h2 := binomialCard75_2
  have h3 := binomialCard75_3
  omega
end NDCSGeneral
