import NDCSGeneral.BinomialTailCounts9_73
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard74_0 : (primesBetween 20971520 21495808).card≤31152 := by
  have hset : (fineBlock 20971520 65536 8).toFinset = primesBetween 20971520 21495808 := by
    exact fineBlock_set 20971520 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 20971520 65536 8).length≤31152 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard74_1 : (primesBetween 21495808 22020096).card≤31057 := by
  have hset : (fineBlock 21495808 65536 8).toFinset = primesBetween 21495808 22020096 := by
    exact fineBlock_set 21495808 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 21495808 65536 8).length≤31057 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard74_2 : (primesBetween 22020096 22544384).card≤30845 := by
  have hset : (fineBlock 22020096 65536 8).toFinset = primesBetween 22020096 22544384 := by
    exact fineBlock_set 22020096 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 22020096 65536 8).length≤30845 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard74_3 : (primesBetween 22544384 23068672).card≤31029 := by
  have hset : (fineBlock 22544384 65536 8).toFinset = primesBetween 22544384 23068672 := by
    exact fineBlock_set 22544384 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 22544384 65536 8).length≤31029 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard74 : (primesBetween 20971520 23068672).card≤124083 := by
  rw [primesBetween_split 20971520 21495808 23068672 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 20971520 21495808 23068672)]
  rw [primesBetween_split 21495808 22020096 23068672 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 21495808 22020096 23068672)]
  rw [primesBetween_split 22020096 22544384 23068672 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 22020096 22544384 23068672)]
  have h0 := binomialCard74_0
  have h1 := binomialCard74_1
  have h2 := binomialCard74_2
  have h3 := binomialCard74_3
  omega
end NDCSGeneral
