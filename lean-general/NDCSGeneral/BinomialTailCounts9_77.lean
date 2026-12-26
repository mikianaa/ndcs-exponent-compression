import NDCSGeneral.BinomialTailCounts9_76
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard77_0 : (primesBetween 27262976 27787264).card≤30624 := by
  have hset : (fineBlock 27262976 65536 8).toFinset = primesBetween 27262976 27787264 := by
    exact fineBlock_set 27262976 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 27262976 65536 8).length≤30624 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard77_1 : (primesBetween 27787264 28311552).card≤30611 := by
  have hset : (fineBlock 27787264 65536 8).toFinset = primesBetween 27787264 28311552 := by
    exact fineBlock_set 27787264 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 27787264 65536 8).length≤30611 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard77_2 : (primesBetween 28311552 28835840).card≤30457 := by
  have hset : (fineBlock 28311552 65536 8).toFinset = primesBetween 28311552 28835840 := by
    exact fineBlock_set 28311552 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 28311552 65536 8).length≤30457 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard77_3 : (primesBetween 28835840 29360128).card≤30537 := by
  have hset : (fineBlock 28835840 65536 8).toFinset = primesBetween 28835840 29360128 := by
    exact fineBlock_set 28835840 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 28835840 65536 8).length≤30537 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard77 : (primesBetween 27262976 29360128).card≤122229 := by
  rw [primesBetween_split 27262976 27787264 29360128 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 27262976 27787264 29360128)]
  rw [primesBetween_split 27787264 28311552 29360128 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 27787264 28311552 29360128)]
  rw [primesBetween_split 28311552 28835840 29360128 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 28311552 28835840 29360128)]
  have h0 := binomialCard77_0
  have h1 := binomialCard77_1
  have h2 := binomialCard77_2
  have h3 := binomialCard77_3
  omega
end NDCSGeneral
