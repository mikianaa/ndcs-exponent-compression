import NDCS.ListRemainder

namespace NDCS.ListInst
open Finset GridCase GridBridge GridRun GridCert CertStep ListProg ListProg.Run ListMath InstOne CaseInst ContRun
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

theorem sum_shift_three (f : ℕ→ℝ) (N : ℕ) :
    ∑ k∈range N,f (k+3) = ∑ i∈Ico 3 (3+N),f i := by
  have he : (range N).image (fun k=>k+3)=Ico 3 (3+N) := by
    ext i; simp only [mem_image,mem_range,mem_Ico]
    constructor
    · rintro ⟨k,hk,rfl⟩; omega
    · intro hi; exact ⟨i-3,by omega,by omega⟩
  rw [← he,sum_image (fun i _ j _ he=>by omega)]

/-- Any actual four-list ND family obeying three extra list rules is impossible. -/
theorem list_family_contra (I : Finset ℕ) (n : ℕ→ℕ) (b : ℕ→ℤ) (tag : ℕ→Fin 4)
    (hND : IsNDFam I n b) (hcov : CoversFam I n b)
    (hn : ∀ l∈I,1<n l)
    (hsmall : ∀ l∈I,∀ p,p.Prime→p<17→(n l).factorization p≤1)
    (hfac : ∀ l∈I,∀ p∈(n l).primeFactors,5≤p)
    (htag : ∀ l∈I,∀ l'∈I,tag l=tag l'→n l=n l'→l=l')
    (hsing : ∀ p,p.Prime→p<17→(allPairPrimes I n p).Nonempty→∃ j∈I,n j=p)
    (rA rB rC : Rule ℕ)
    (hrA : rA.Distinct) (hrB : rB.Distinct) (hrC : rC.Distinct)
    (hsA : Assembly.StarOK rA) (hsB : Assembly.StarOK rB) (hsC : Assembly.StarOK rC)
    (hprA : ∀ p∈elems rA,p.Prime ∧ 5≤p) (hprB : ∀ p∈elems rB,p.Prime ∧ 5≤p)
    (hprC : ∀ p∈elems rC,p.Prime ∧ 5≤p)
    (hpermA : ∀ l∈I,tag l=1→ rA.Permits (n l).primeFactors)
    (hpermB : ∀ l∈I,tag l=2→ rB.Permits (n l).primeFactors)
    (hpermC : ∀ l∈I,tag l=3→ rC.Permits (n l).primeFactors) : False := by
  classical
  let E := I.sup n
  let H := max 45 E
  let l₃ := l3Of E
  let qs := qsOf l₃
  let K := qs.length
  let q := qSch qs
  let P := pSch qs
  let t := tSch qs
  let R := rSch qs H
  let e := fun i=> if q i=P i then 1 else H
  let π := piTr qsAll schedNs H
  let w := fun k=>supportWeight (listKeys I tag n q K k) (range k)
  let v := fun k S=>weightAt I n tag 0 k S+weightAt I n tag 1 k S+weightAt I n tag 2 k S+weightAt I n tag 3 k S
  have hH : 45≤H := le_max_left _ _
  have h₃ : L3OK l₃ := l3Of_ok E
  have hqs := qsOf_sorted h₃
  have hK : 2498≤K := list_qs_length l₃
  have hn0 : ∀ l∈I,n l≠0 := fun l hl=>by have := hn l hl; omega
  have hqp : ∀ i,(q i).Prime := qSch_prime qs (fun p hp=>(qsOf_prime h₃ p hp).1)
  have hq2 : ∀ i,2≤q i := fun i=>(hqp i).two_le
  have hP : ∀ i,P i=q i∨P i+1=q i := fun i=>(CaseInst.stageP_eq (q i) (hq2 i)).1
  have hP1 : ∀ i,1≤P i := by intro i; have := hq2 i; rcases hP i with he|he <;> omega
  have ht : ∀ i,t i≤P i := fun i=>stageT_le _ _ _
  have hqinj : ∀ i<K,∀ j<K,q i=q j→i=j := fun i hi j hj=>qSch_inj qs hqs i j hi hj
  have hqord : ∀ i<K,∀ j<K,i<j→q i<q j := fun i hi j hj=>qSch_lt qs hqs i j hi hj
  letI : ∀ k, NeZero (q k ^ e k) := fun k=>⟨pow_ne_zero _ (hqp k).ne_zero⟩
  have hp : ∀ l∈I,∀ p∈(n l).primeFactors,∃ i<K,q i=p := by
    intro l hl p hp
    have hpP := (Nat.mem_primeFactors.1 hp).1
    have hpE : p≤E := (Nat.le_of_dvd (by have := hn l hl; omega) (Nat.dvd_of_mem_primeFactors hp)).trans (le_sup hl)
    have hm := mem_qsOf_l3Of E hpP (hfac l hl p hp) hpE
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.1 hm
    refine ⟨i,hi,?_⟩
    change qSch qs i=p
    rw [qSch_eq qs i hi,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,he]
  have he : ∀ l∈I,∀ k<K,(n l).factorization (q k)≤e k := by
    intro l hl k hk
    unfold e
    split_ifs with hh
    · exact hsmall l hl (q k) (hqp k) ((CaseInst.stageP_eq _ (hq2 k)).2 hh.symm)
    · apply Nat.factorization_le_of_le_pow
      have hnH : n l≤H := (Finset.le_sup hl).trans (le_max_right _ _)
      exact hnH.trans ((Nat.lt_two_pow_self (n:=H)).le.trans (Nat.pow_le_pow_left (hq2 k) H))
  have he1 : ∀ i,q i=P i→e i≤1 := by intro i hi; simp [e,hi]
  have heR : ∀ i,e i+1≤2^R i := by
    intro i
    change (if q i=P i then 1 else H)+1≤2^(if q i=P i then 1 else H)
    split_ifs
    · decide
    · exact Nat.lt_two_pow_self
  have hR : ∀ i,R i≤H := by intro i; change (if q i=P i then 1 else H)≤H; split_ifs <;> omega
  have hRe : ∀ i,R i=if q i=P i then 1 else H := fun i=>rfl
  have hqa : ∀ i<2498,q i=qAt qsAll (i+3) := qSch_prefix l₃
  have hPa : ∀ i<2498,P i=PAt qsAll (i+3) := fun i hi=>by change stageP (q i)=stageP (qAt qsAll (i+3)); rw [hqa i hi]
  have hta : ∀ i<2498,t i=tAt qsAll schedNs (i+3) := fun i hi=>by unfold t tSch tAt; rw [← hPa i hi]
  have hstage : ∀ k<2498, listStageCost q P t R (w k) k = fullK π (H+1) qsAll schedNs (v (k+3)) (k+3) := by
    intro k hk
    apply listStage_fullK q P t R qsAll schedNs H k (by omega) hR
      (fun i _=>hq2 i) (fun i _=>hP1 i) (fun i _=>ht i)
      (fun i hi=>hqa i (by omega)) (fun i hi=>hPa i (by omega)) (fun i hi=>hta i (by omega))
      (fun i _=>hRe i) (w k) (v (k+3))
    intro S hS
    have hh := supportWeight_eq_sum I tag n q K k S hn0 (fun i _=>hqp i) hqinj hqord hp (by omega)
      (fun i hi=>qSch_positions l₃ i (by omega)) hS
    simpa [w,v,Fin.sum_univ_four] using hh
  have hcover := actual_list_criterion I n b tag q e K P t R hcov hn hq2 (fun i _=>hqp i)
    hqinj he htag hP ht he1 heR hp
  let rest := ∑ k∈Ico 2498 K,unifStage q P t R 0 k
  have hcrit : 1≤0+∑ k∈Ico 3 (3+qsAll.length),fullK π (H+1) qsAll schedNs (v k) k + rest := by
    change 1≤∑ k∈range K,listStageCost q P t R (w k) k at hcover
    rw [sum_range_split _ 2498 K hK] at hcover
    have hlast : ∑ k∈Ico 2498 K,listStageCost q P t R (w k) k ≤ rest := by
      apply sum_le_sum
      intro k hk
      apply listStage_le_unif q P t R k (w k) (fun S _=>by
        have := supportWeight_le (listKeys I tag n q K k) (range k) S
        simpa [w] using this) hP1 ht hq2
    have hfirst : ∑ k∈range 2498,listStageCost q P t R (w k) k =
        ∑ k∈Ico 3 (3+qsAll.length),fullK π (H+1) qsAll schedNs (v k) k := by
      rw [qsAll_length,← sum_shift_three]
      exact sum_congr rfl (fun k hk=>hstage k (mem_range.1 hk))
    rw [hfirst] at hcover
    linarith
  let A := (allPairPrimes I n 5).image pos
  have hA : A.card≤4 := allPairPrimes_cap I n b 5 (by decide) hND (hsing 5 (by decide) (by decide))
  have hlA := listHyp_actual I n b tag rA 1 qsAll hrA hsA hprA hND hn0 hsmall hsing hpermA
  have hlB := listHyp_actual I n b tag rB 2 qsAll hrB hsB hprB hND hn0 hsmall hsing hpermB
  have hlC := listHyp_actual I n b tag rC 3 qsAll hrC hsC hprC hND hn0 hsmall hsing hpermC
  have hprog := lists_key_criterion (lawOK_trunc qsAll schedNs good_qsAll 45 H (by omega) hH) good_qsAll qsAll_ne
    (10^42) (by norm_num) probCheck_full probAt_three A hA _ _ _ _ rA rB rC hlA hlB hlC 0 rest hcrit
  have htail : ∑ k∈Ico 3 (3+qsAll.length),tailK π (H+1) 45 qsAll schedNs k ≤
        ∑ k∈range 2498,unifStage q P t R 45 k := by
    rw [qsAll_length,← sum_shift_three]
    apply sum_le_sum
    intro k hk
    have hk' := mem_range.1 hk
    exact tailK_le_uniform q P t R qsAll schedNs H k (by omega) hR
      (fun i _=>hq2 i) (fun i _=>hP1 i) (fun i _=>ht i)
      (fun i hi=>hqa i (by omega)) (fun i hi=>hPa i (by omega)) (fun i hi=>hta i (by omega))
      (fun i _=>hRe i) good_qsAll 45
  have hrem := scheduled_remainder l₃ h₃ H hH
  change (∑ k∈range 2498,unifStage q P t R 45 k)+rest≤_ at hrem
  rw [Wsc_eq] at hrem
  have hl1 := label_total_lt (Assembly.keyOf rA)
  have hl2 := label_total_lt (Assembly.keyOf rB)
  have hl3 := label_total_lt (Assembly.keyOf rC)
  have hW : (0:ℝ)<((10^42:ℕ):ℝ) := by norm_num
  have hc1 := (div_lt_div_iff_of_pos_right hW).2 hl1
  have hc2 := (div_lt_div_iff_of_pos_right hW).2 hl2
  have hc3 := (div_lt_div_iff_of_pos_right hW).2 hl3
  rw [add_div,add_div,mul_div_cancel_right₀ _ hW.ne'] at hc1 hc2 hc3
  push_cast at hrem
  linarith

end NDCS.ListInst



