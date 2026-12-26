import NDCSGeneral.BinomialTailCounts9_77
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard78_0 : (primesBetween 29360128 29884416).card≤30435 := by
  have hset : (fineBlock 29360128 65536 8).toFinset = primesBetween 29360128 29884416 := by
    exact fineBlock_set 29360128 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 29360128 65536 8).length≤30435 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard78_1 : (primesBetween 29884416 30408704).card≤30640 := by
  have hset : (fineBlock 29884416 65536 8).toFinset = primesBetween 29884416 30408704 := by
    exact fineBlock_set 29884416 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 29884416 65536 8).length≤30640 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard78_2 : (primesBetween 30408704 30932992).card≤30434 := by
  have hset : (fineBlock 30408704 65536 8).toFinset = primesBetween 30408704 30932992 := by
    exact fineBlock_set 30408704 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 30408704 65536 8).length≤30434 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard78_3 : (primesBetween 30932992 31457280).card≤30230 := by
  have hset : (fineBlock 30932992 65536 8).toFinset = primesBetween 30932992 31457280 := by
    exact fineBlock_set 30932992 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 30932992 65536 8).length≤30230 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard78 : (primesBetween 29360128 31457280).card≤121739 := by
  rw [primesBetween_split 29360128 29884416 31457280 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 29360128 29884416 31457280)]
  rw [primesBetween_split 29884416 30408704 31457280 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 29884416 30408704 31457280)]
  rw [primesBetween_split 30408704 30932992 31457280 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 30408704 30932992 31457280)]
  have h0 := binomialCard78_0
  have h1 := binomialCard78_1
  have h2 := binomialCard78_2
  have h3 := binomialCard78_3
  omega
end NDCSGeneral
