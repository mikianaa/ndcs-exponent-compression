import NDCS.ListAllX

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run ListMath InstOne CaseInst ContRun Assembly
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

theorem multi_star_family_contra (I : Finset ℕ) (n : ℕ→ℕ) (b : ℕ→ℤ) (tag : ℕ→Fin 4)
    (hND : IsNDFam I n b) (hcov : CoversFam I n b)
    (hn : ∀ l∈I,1<n l)
    (hsmall : ∀ l∈I,∀ p,p.Prime→p<17→(n l).factorization p≤1)
    (hfac : ∀ l∈I,∀ p∈(n l).primeFactors,5≤p)
    (htag : ∀ l∈I,∀ l'∈I,tag l=tag l'→n l=n l'→l=l')
    (hsing : ∀ p,p.Prime→p<17→(allPairPrimes I n p).Nonempty→∃ j∈I,n j=p)
    (centre : Fin 4→ℕ)
    (hcentre : ∀ u : Fin 4,u≠0→(centre u).Prime ∧ 5≤centre u ∧ CentreBound (centre u))
    (hs : ∀ u : Fin 4,u≠0→∀ l∈I,tag l=u→centre u∣n l) : False := by
  classical
  let E := max (Finset.univ.sup centre) (I.sup n)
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
  let keep := fun (_ : ℕ)=>true
  let cost := fun u k=>hybridStageCost q R P t R keep (tripledWeight I tag n q K u k) k
  have hcover := actual_list_criterion_hybrid I n b tag q R K P t R keep hcov hn hq2 (fun i _=>hqp i)
    hqinj he htag hP ht he1 heR hprimes
  have hsplit : 1≤((∑ k∈range K,cost 1 k)+(∑ k∈range K,cost 2 k)+(∑ k∈range K,cost 3 k))/3 := by
    refine hcover.trans ?_
    have hh := sum_le_sum (s:=range K) (fun k hk=>stage_tripled_avg_hybrid I tag n q R P t R keep K k hP1 ht hq2)
    change _≤∑ k∈range K,(cost 1 k+cost 2 k+cost 3 k)/3 at hh
    rw [← sum_div,sum_add_distrib,sum_add_distrib] at hh
    exact hh
  have hsingle : ∀ u : Fin 4,u≠0→∑ k∈range K,cost u k<1 := by
    intro u hu
    obtain ⟨hpr,h5,hb⟩ := hcentre u hu
    have hE : centre u≤E := (Finset.le_sup (f:=centre) (Finset.mem_univ u)).trans (le_max_left _ _)
    obtain ⟨c,hc,hcp⟩ := hmem (centre u) hpr h5 hE
    have hh := hb l₃ h₃ H hH I tag n u c hc hcp hn0 (hs u hu)
    have hle : ∑ k∈range K,cost u k≤∑ k∈range K,
        hybridStageCost q R P t R (fun i=>decide (i=c)) (tripledWeight I tag n q K u k) k :=
      sum_le_sum fun k _=>list_allX_le_hybrid q R P t R _ _ k hq2 hP1 ht heR
    exact hle.trans_lt hh
  have h1 := hsingle 1 (by decide)
  have h2 := hsingle 2 (by decide)
  have h3 := hsingle 3 (by decide)
  linarith

end NDCS.ListInst

