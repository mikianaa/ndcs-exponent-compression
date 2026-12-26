import NDCSGeneral.BinomialTailCounts9_75
namespace NDCSGeneral
open NDCS Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem binomialCard76_0 : (primesBetween 25165824 25690112).card≤30649 := by
  have hset : (fineBlock 25165824 65536 8).toFinset = primesBetween 25165824 25690112 := by
    exact fineBlock_set 25165824 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 25165824 65536 8).length≤30649 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard76_1 : (primesBetween 25690112 26214400).card≤30744 := by
  have hset : (fineBlock 25690112 65536 8).toFinset = primesBetween 25690112 26214400 := by
    exact fineBlock_set 25690112 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 25690112 65536 8).length≤30744 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard76_2 : (primesBetween 26214400 26738688).card≤30722 := by
  have hset : (fineBlock 26214400 65536 8).toFinset = primesBetween 26214400 26738688 := by
    exact fineBlock_set 26214400 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 26214400 65536 8).length≤30722 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard76_3 : (primesBetween 26738688 27262976).card≤30640 := by
  have hset : (fineBlock 26738688 65536 8).toFinset = primesBetween 26738688 27262976 := by
    exact fineBlock_set 26738688 65536 8 (by decide) (by decide)
  rw [← hset]
  have hc : (fineBlock 26738688 65536 8).length≤30640 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc
theorem binomialCard76 : (primesBetween 25165824 27262976).card≤122755 := by
  rw [primesBetween_split 25165824 25690112 27262976 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 25165824 25690112 27262976)]
  rw [primesBetween_split 25690112 26214400 27262976 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 25690112 26214400 27262976)]
  rw [primesBetween_split 26214400 26738688 27262976 (by decide) (by decide),card_union_of_disjoint (primesBetween_disjoint 26214400 26738688 27262976)]
  have h0 := binomialCard76_0
  have h1 := binomialCard76_1
  have h2 := binomialCard76_2
  have h3 := binomialCard76_3
  omega
end NDCSGeneral
