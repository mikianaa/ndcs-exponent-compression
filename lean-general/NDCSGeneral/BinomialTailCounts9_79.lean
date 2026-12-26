import NDCSGeneral.BinomialTailCounts9_78
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard79_0 : (primesBetween 31457280 31981568).card≤30357 := by
  have hset : (fineBlock 31457280 65536 8).toFinset = primesBetween 31457280 31981568 := by
    exact fineBlock_set 31457280 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 31457280 65536 8).length≤30357 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard79_1 : (primesBetween 31981568 32505856).card≤30350 := by
  have hset : (fineBlock 31981568 65536 8).toFinset = primesBetween 31981568 32505856 := by
    exact fineBlock_set 31981568 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 31981568 65536 8).length≤30350 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard79_2 : (primesBetween 32505856 33030144).card≤30308 := by
  have hset : (fineBlock 32505856 65536 8).toFinset = primesBetween 32505856 33030144 := by
    exact fineBlock_set 32505856 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 32505856 65536 8).length≤30308 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard79_3 : (primesBetween 33030144 33554432).card≤30290 := by
  have hset : (fineBlock 33030144 65536 8).toFinset = primesBetween 33030144 33554432 := by
    exact fineBlock_set 33030144 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 33030144 65536 8).length≤30290 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard79 : (primesBetween 31457280 33554432).card≤121305 := by
  rw [primesBetween_split 31457280 31981568 33554432 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 31457280 31981568 33554432)]
  rw [primesBetween_split 31981568 32505856 33554432 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 31981568 32505856 33554432)]
  rw [primesBetween_split 32505856 33030144 33554432 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 32505856 33030144 33554432)]
  have h0 := binomialCard79_0
  have h1 := binomialCard79_1
  have h2 := binomialCard79_2
  have h3 := binomialCard79_3
  omega
end NDCSGeneral
