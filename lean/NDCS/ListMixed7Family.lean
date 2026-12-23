import NDCS.ListMixed7Centre
import NDCS.AssemblyPartial

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run ListMath InstOne CaseInst ContRun Assembly
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

theorem mixed7_family_contra (I : Finset ℕ) (n : ℕ→ℕ) (b : ℕ→ℤ) (tag : ℕ→Fin 4)
    (hND : IsNDFam I n b) (hcov : CoversFam I n b)
    (hn : ∀ l∈I,1<n l)
    (hsmall : ∀ l∈I,∀ p,p.Prime→p<17→(n l).factorization p≤1)
    (hfac : ∀ l∈I,∀ p∈(n l).primeFactors,5≤p)
    (htag : ∀ l∈I,∀ l'∈I,tag l=tag l'→n l=n l'→l=l')
    (hsing : ∀ p,p.Prime→p<17→(allPairPrimes I n p).Nonempty→∃ j∈I,tag j=0∧n j=p)
    (l₀ j₀ : ℕ) (hl₀ : l₀∈I) (hj₀ : j₀∈I) (hl : n l₀=7) (hj : n j₀=7)
    (hlt : tag l₀≠0) (hjt : tag j₀=0) (huniq : ∀ l∈I,tag l≠0→n l=7→l=l₀)
    (free : Fin 4) (hf : free=1∨free=2)
    (r : Rule ℕ) (hr : r.Distinct) (hrp : StarOK r)
    (hpermit : ∀ l∈I,tag l=free→ r.Permits (n l).primeFactors)
    (hcen : ∀ u : Fin 4,u≠0→u≠free→∀ l∈I,tag l=u→7∣n l) : False := by
  classical
  let p := 7
  let hpp : Nat.Prime p := by decide
  have hp5 : 5≤p := by decide

  let E := max p (I.sup n)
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
  obtain ⟨c,hc,hcp⟩ := hmem p hpp hp5 (le_max_left _ _)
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

  let J := I.erase l₀
  have hJI : J⊆I := erase_subset _ _
  have hNDJ : IsNDFam J n b := fun i hi j hj=>hND i (hJI hi) j (hJI hj)
  have hnJ : ∀ l∈J,n l≠0 := fun l h=>hn0 l (hJI h)
  have hprimesJ : ∀ l∈J,∀ p∈(n l).primeFactors,∃ i<K,q i=p := fun l hl=>hprimes l (hJI hl)
  have hsingJ : ∀ p,p.Prime→p<17→(allPairPrimes J n p).Nonempty→∃ j∈J,n j=p := by
    intro p hp hlt' hne
    obtain ⟨x,hx⟩ := hne
    obtain ⟨j,hj,hjt,hjn⟩ := hsing p hp hlt' ⟨x,allPairPrimes_mono I J n p hJI hx⟩
    refine ⟨j,mem_erase.2 ⟨?_,hj⟩,hjn⟩
    intro h;subst j;exact hlt hjt
  have hc1 : c=1 := by
    apply hqinj c hc 1 (by omega)
    exact hcp.trans (schedule_first_two l₃).2.symm
  have hP7 : P c=7 := by rw [hc1];change stageP (q 1)=7;rw [show q 1=7 from (schedule_first_two l₃).2];decide
  have ht7 : t c=2 := by
    have hP1 : P 1=7 := by simpa [hc1] using hP7
    rw [hc1];change stageT schedNs (1+3) (P 1)=2;rw [hP1];decide
  let keep := fun (_ : ℕ)=>true
  let cost := fun u k=>hybridStageCost q R P t R keep (tripledWeight J tag n q K u k) k
  have hcover := actual_list_criterion_hybrid I n b tag q R K P t R keep hcov hn hq2 (fun i _=>hqp i)
    hqinj he htag hP ht he1 heR hprimes
  have hdel := sum_le_sum (s:=range K) (fun k hk=>allX_stage_delete I tag n q R P t R K c k l₀ hc (hqp c)
    (fun i _=>hqp i) hqinj (hl.trans hcp.symm) hq2 hP1 ht hP7 ht7)
  rw [sum_add_distrib] at hdel
  have hcharge : (∑ k∈range K,if k=c then (1/6:ℝ) else 0)=1/6 := by
    rw [sum_eq_single c]
    · simp
    · intro k _ h; simp [h]
    · intro h; exact (h (mem_range.2 hc)).elim
  rw [hcharge] at hdel
  have havg := sum_le_sum (s:=range K) (fun k hk=>stage_tripled_avg_hybrid J tag n q R P t R keep K k hP1 ht hq2)
  change _≤∑ k∈range K,(cost 1 k+cost 2 k+cost 3 k)/3 at havg
  rw [← sum_div,sum_add_distrib,sum_add_distrib] at havg
  have hsplit : 1≤1/6+((∑ k∈range K,cost 1 k)+(∑ k∈range K,cost 2 k)+(∑ k∈range K,cost 3 k))/3 := by
    change 1≤∑ k∈range K,hybridStageCost q R P t R keep (supportWeight (listKeys I tag n q K k) (range k)) k at hcover
    linarith
  let Q := allPairPrimes I n 7
  have hne : l₀≠j₀ := fun h=>hlt ((congrArg tag h).trans hjt)
  have hQ : Q.card≤5 := by
    have hh := allPairPrimes_two_singletons I n b 7 (by decide) hND l₀ j₀ hl₀ hj₀ hne hl hj
    exact hh
  have hQp : ∀ x∈Q,x.Prime∧x≠7 := fun x hx=>allPairPrimes_prime_ne I n 7 (by decide) x hx
  have hQsub : allPairPrimes J n 7⊆Q := allPairPrimes_mono I J n 7 hJI
  have hsat : Q.card=5→∀ l∈J,7∣n l→n l≠7→∃ p∈Q,p∣n l := by
    intro hQ5 l hmeml hdiv hnn
    exact saturated_pair_forces I n b 7 (by decide) hND l₀ j₀ hl₀ hj₀ hne hl hj (by change Q.card≥7-2;omega) l (hJI hmeml) hdiv hnn
  have hcentre : ∀ u : Fin 4,u≠0→u≠free→∑ k∈range K,cost u k<742/1000 := by
    intro u hu huf
    exact seven_centred_bound l₃ h₃ H hH J tag n u hnJ (fun l hl ht=>hcen u hu huf l (hJI hl) ht)
      (fun l hl ht he=> (mem_erase.1 hl).1 (huniq l (hJI hl) (fun h=>hu (ht.symm.trans h)) he))
      (fun l hl=>hsmall l (hJI hl) 7 (by decide) (by decide)) hprimesJ Q hQ hQp hQsub hsat
  have hfree : ∑ k∈range K,cost free k<998/1000 := by
    obtain ⟨r',hr',hrp',_,hpr',hperm'⟩ := repairRule r hr hrp
    have hprime : ∀ l∈J,∀ p∈(n l).primeFactors,p.Prime∧5≤p := fun l hl p hp=>⟨(Nat.mem_primeFactors.1 hp).1,hfac l (hJI hl) p hp⟩
    have hperm : ∀ l∈J,tag l=free→ r'.Permits (n l).primeFactors :=
      fun l hl htag=>hperm' _ (hprime l hl) (hpermit l (hJI hl) htag)
    let A := (allPairPrimes J n 5).image pos
    have hA : A.card≤4 := allPairPrimes_cap J n b 5 (by decide) hNDJ (hsingJ 5 (by decide) (by decide))
    have hlist := listHyp_actual J n b tag r' free qsAll hr' hrp' hpr' hNDJ hnJ
      (fun l hl=>hsmall l (hJI hl)) hsingJ hperm
    have hfb := free_rule_bound l₃ h₃ H hH A hA _ _ r' hlist (tripledWeight J tag n q K free)
      (fun k S _=>tripledWeight_le J tag n q K free k S) (fun k hk S hS=>?_)
    · have hh : ∑ k∈range K,cost free k≤∑ k∈range K,listStageCost q P t R (tripledWeight J tag n q K free k) k :=
        sum_le_sum fun k _=>hybridStage_le_dyadic q R P t R keep _ k hq2 hP1 ht heR
      linarith
    · unfold tripledWeight
      rw [supportAtTag_eq J tag n q K k S 0 hnJ (fun i _=>hqp i) hqinj hqord hprimesJ (by omega)
        (fun i hi=>qSch_positions l₃ i (by omega)) hS,
        supportAtTag_eq J tag n q K k S free hnJ (fun i _=>hqp i) hqinj hqord hprimesJ (by omega)
        (fun i hi=>qSch_positions l₃ i (by omega)) hS]
  rcases hf with hf|hf
  · rw [hf] at hfree
    have h2 := hcentre 2 (by decide) (by rw [hf];decide)
    have h3 := hcentre 3 (by decide) (by rw [hf];decide)
    linarith
  · rw [hf] at hfree
    have h1 := hcentre 1 (by decide) (by rw [hf];decide)
    have h3 := hcentre 3 (by decide) (by rw [hf];decide)
    linarith

end NDCS.ListInst





