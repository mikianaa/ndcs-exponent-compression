import NDCS.ListTwoPrefix

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run ListMath InstOne CaseInst ContRun Assembly
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem two_mixed_family_contra (I : Finset ℕ) (n : ℕ→ℕ) (b : ℕ→ℤ) (tag : ℕ→Fin 4)
    (hcov : CoversFam I n b)
    (hn : ∀ l∈I,1<n l)
    (hsmall : ∀ l∈I,∀ p,p.Prime→p<17→(n l).factorization p≤1)
    (hfac : ∀ l∈I,∀ p∈(n l).primeFactors,5≤p)
    (htag : ∀ l∈I,∀ l'∈I,tag l=tag l'→n l=n l'→l=l')
    (p r : ℕ) (hp : p=5∨p=7) (hr : r.Prime) (hr17 : 17≤r)
    (hA : ∀ l∈I,tag l=1→ p∣n l) (hB : ∀ l∈I,tag l=2→ r∣n l) (hC : ∀ l∈I,tag l=3→ p∣n l∧r∣n l)
    (hcert : ∀ d≥7,phaseEx (if p=5 then 4 else 6) (if p=5 then 3 else 4) d 24 GridRun.stagePrimes 3 GridCert.delta0≤
      (14*(if p=5 then 4 else 6:ℕ):ℝ)*(95/100)) : False := by
  classical
  let E := max (max p r) (I.sup n)
  let H := max 45 E
  let l₃ := l3Of E
  let qs := qsOf l₃
  let K := qs.length
  let q := qSch qs
  let P := pSch qs
  let t := tSch qs
  let R := rSch qs H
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
  letI : ∀ k, NeZero (q k ^ R k) := fun k=>⟨pow_ne_zero _ (hqp k).ne_zero⟩
  have hmem : ∀ x, x.Prime→5≤x→x≤E→∃ i<K,q i=x := by
    intro x hx hx5 hxE
    have hm := mem_qsOf_l3Of E hx hx5 hxE
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.1 hm
    refine ⟨i,hi,?_⟩
    change qSch qs i=x
    rw [qSch_eq qs i hi,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,he]
  have hprimes : ∀ l∈I,∀ p∈(n l).primeFactors,∃ i<K,q i=p := by
    intro l hl p hp
    exact hmem p (Nat.mem_primeFactors.1 hp).1 (hfac l hl p hp)
      ((Nat.le_of_dvd (by have := hn l hl; omega) (Nat.dvd_of_mem_primeFactors hp)).trans
        ((le_sup hl).trans (le_max_right _ _)))
  have he : ∀ l∈I,∀ k<K,(n l).factorization (q k)≤R k := by
    intro l hl k hk
    change _ ≤ (if q k=P k then 1 else H)
    split_ifs with hh
    · exact hsmall l hl (q k) (hqp k) ((CaseInst.stageP_eq _ (hq2 k)).2 hh.symm)
    · apply Nat.factorization_le_of_le_pow
      have hnH : n l≤H := (Finset.le_sup hl).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact hnH.trans ((Nat.lt_two_pow_self (n:=H)).le.trans (Nat.pow_le_pow_left (hq2 k) H))
  have he1 : ∀ i,q i=P i→R i≤1 := by intro i hi; change (if q i=P i then 1 else H)≤1; simp [hi]
  have heR : ∀ i,R i+1≤2^R i := fun i=>Nat.lt_two_pow_self

  let c := if p=5 then 0 else 1
  let A := if p=5 then 4 else 6
  have hAc : (A=4∧c=0)∨(A=6∧c=1) := by
    rcases hp with hh|hh <;> simp [A,c,hh]
  have hc : c<K := by
    have hc01 : c=0∨c=1 := hAc.elim (fun h=>Or.inl h.2) (fun h=>Or.inr h.2)
    omega
  have ⟨h0,h1⟩ := schedule_first_two l₃
  have hcp : q c=p := by
    rcases hp with hh|hh <;> simp [c,hh,q,qs,h0,h1]
  obtain ⟨d,hd,hdr⟩ := hmem r hr (by omega) ((le_max_right p r).trans (le_max_left _ _))
  have hd17 : 17≤q d := by rwa [hdr]
  have ⟨_,h13⟩ := schedule_small_indices l₃
  have hd4 : 4≤d := by
    by_contra h
    have hqD : q d≤q 3 := by
      rcases lt_or_eq_of_le (show d≤3 by omega) with hlt|he
      · exact (hqord d hd 3 (by omega) hlt).le
      · rw [he]
    change q 3=13 at h13
    omega
  have hcd : c<d := by
    have hc01 : c=0∨c=1 := hAc.elim (fun h=>Or.inl h.2) (fun h=>Or.inr h.2)
    omega
  let keep := fun i=>decide (i=c∨i=d)
  let w := fun k=>supportWeight (listKeys I tag n q K k) (range k)
  let cost := fun k=>hybridStageCost q R P t R keep (w k) k
  have hcover := actual_list_criterion_hybrid I n b tag q R K P t R keep hcov hn hq2 (fun i _=>hqp i)
    hqinj he htag hP ht he1 heR hprimes
  have hfirst := two_prefix_bound l₃ h₃ H A c d hAc hd hd17 (by
    have h := hcert (d+3) (by omega)
    have hce : c+3=(if p=5 then 3 else 4) := by unfold c;split_ifs <;> decide
    rw [hce]
    exact h)
  have hfront : ∑ k∈range 2498,cost k≤95/100+2498*40*((momentN:ℝ)/Wsc)/4^24 := by
    refine (sum_le_sum (s:=range 2498) fun k _=>?_).trans hfirst
    exact two_stage_env I tag n q R P t R K c d k hc hd (by omega) (hqp c) (hqp d) hn0
      (fun l hl ht=>by rw [hcp]; exact hA l hl ht)
      (fun l hl ht=>by rw [hdr]; exact hB l hl ht)
      (fun l hl ht=>by rw [hcp,hdr]; exact hC l hl ht) hq2 hP1 ht
  have hlast : ∑ k∈Ico 2498 K,cost k≤
      ((contTail 4 massesN momentN+10^33:ℕ):ℝ)/Wsc := by
    refine (sum_le_sum fun k _=>?_).trans (scheduled_suffix_bound l₃ h₃ H hH)
    refine (hybridStage_le_dyadic q R P t R _ (w k) k hq2 hP1 ht heR).trans ?_
    exact listStage_le_unif q P t R k (w k) (fun S _=>by simpa [w] using supportWeight_le (listKeys I tag n q K k) (range k) S) hP1 ht hq2
  change 1≤∑ k∈range K,cost k at hcover
  rw [sum_range_split _ _ _ hK] at hcover
  have hW' : (Wsc:ℝ)=10^42 := by rw [Wsc_eq]; norm_num
  rw [hW',contTail_eq] at hlast
  rw [hW'] at hfront
  generalize (∑ k∈range 2498,cost k)=X at hfront hcover
  generalize (∑ k∈Ico 2498 K,cost k)=Y at hlast hcover
  norm_num [momentN] at hfront hlast
  linarith

end NDCS.ListInst

