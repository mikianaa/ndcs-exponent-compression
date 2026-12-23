import NDCS.ListMixed7SatPrefix

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun SatInst GridSat
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem singleton_form_of_support (n p : ℕ) (hn : n≠0) (hp : p.Prime)
    (hS : n.primeFactors={p}) (he : n.factorization p≤1) : n=p := by
  have hpm : p∈n.primeFactors := by simp [hS]
  have hp1 : n.factorization p=1 := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hpm;omega
  apply Nat.eq_of_factorization_eq hn hp.ne_zero
  intro r
  rw [hp.factorization,Finsupp.single_apply]
  by_cases h : r=p
  · subst r;simp [hp1]
  · have hz : n.factorization r=0 := by
      by_contra hh
      have hr : r∈n.primeFactors := by rwa [← Nat.support_factorization,Finsupp.mem_support_iff]
      simp [hS,h] at hr
    simp [hz,Ne.symm h]

theorem allPairPrimes_mono (I J : Finset ℕ) (n : ℕ→ℕ) (p : ℕ) (h : J⊆I) :
    allPairPrimes J n p⊆allPairPrimes I n p := by
  classical
  unfold allPairPrimes
  intro x hx
  obtain ⟨l,hl,rfl⟩ := mem_image.1 hx
  exact mem_image.2 ⟨l,mem_filter.2 ⟨h (mem_filter.1 hl).1,(mem_filter.1 hl).2⟩,rfl⟩

theorem allPairPrimes_prime_ne (I : Finset ℕ) (n : ℕ→ℕ) (p : ℕ) (hp : 0<p) (x : ℕ)
    (hx : x∈allPairPrimes I n p) : x.Prime∧x≠p := by
  classical
  unfold allPairPrimes at hx
  obtain ⟨l,hl,rfl⟩ := mem_image.1 hx
  obtain ⟨s,a,hs,hne,ha,hn⟩ := (mem_filter.1 hl).2
  rw [pairOut_eq n p hp l s a hs ha hn]
  exact ⟨hs,hne⟩

theorem supportAtTag_pair_absent_before (I : Finset ℕ) (tag : ℕ→Fin 4) (n q : ℕ→ℕ)
    (K c j : ℕ) (u : Fin 4) (hc : c<K) (hj : j<c) (hq : ∀ i<K,(q i).Prime)
    (hqinj : ∀ i<K,∀ k<K,q i=q k→i=k)
    (hn : ∀ l∈I,n l≠0) (hprimes : ∀ l∈I,∀ p∈(n l).primeFactors,∃ i<K,q i=p)
    (he : ∀ l∈I,(n l).factorization (q c)≤1)
    (habs : q j∉allPairPrimes I n (q c)) :
    supportAtTag I tag n q K c {j} u=0 := by
  classical
  by_contra hh
  obtain ⟨l,hl,_,hS⟩ := supportAtTag_factors I tag n q K c {j} u hn hq hprimes hh
  have hS' : (n l).primeFactors={q c,q j} := by simpa using hS
  have hne : q c≠q j := fun h=>by have := hqinj c hc j (by omega) h;omega
  obtain ⟨ha,hform⟩ := pair_form_of_support (n l) (q c) (q j) (hn l hl) (hq c hc) (hq j (by omega)) hne hS' (he l hl)
  apply habs
  exact mem_image.2 ⟨l,mem_filter.2 ⟨hl,q j,(n l).factorization (q j),hq j (by omega),hne.symm,ha,hform⟩,
    pairOut_eq n (q c) (hq c hc).pos l (q j) _ (hq j (by omega)) ha hform⟩

theorem seven_early_zero (q e P t R : ℕ→ℕ) (w : Finset ℕ→ℕ) (hP : P 0=5) (ht : t 0=2)
    (hw : w ∅≤1) : hybridStageCost q e P t R (fun _=>true) w 0≤0 := by
  unfold hybridStageCost
  simp only [Ex,hP,ht]
  have hh : listPoly w (range 0) (fun _=>1)≤1 := by
    simpa [listPoly] using (show (w ∅:ℝ)≤1 by exact_mod_cast hw)
  refine (phi_mono _ _ (by norm_num) hh).trans ?_
  norm_num [phi,NDCS.pos]

theorem seven_early_one (q e P t R : ℕ→ℕ) (w : Finset ℕ→ℕ) (s : Bool)
    (hP : P 1=7) (ht : t 1=2) (he : e 0=1)
    (ha : aq q (deltaS P t) 0=1/4)
    (h0 : w ∅≤1) (h1 : w {0}≤(if s then 4 else 0)) :
    hybridStageCost q e P t R (fun _=>true) w 1≤(if s then 1/6 else 0) := by
  unfold hybridStageCost
  simp only [Ex,hybB,hybLaw,hybVal,if_true,hP,ht,he,lawX,ha]
  norm_num [sum_range_succ,tailU,he]
  have hpoly : ∀ v : ℕ→ℝ,1≤v 0→
      listPoly w (range 1) v≤1+(if s then 4 else 0)*(v 0-1) := by
    intro v hv
    have hW : ∀ S⊆range 1,w S≤(if S=∅ then 1 else if s then 4 else 0) := by
      intro S hS
      rw [range_one] at hS
      rcases subset_singleton_iff.1 hS with rfl|rfl
      · simpa using h0
      · simpa using h1
    refine (listPoly_le_weight w _ 1 v hW (fun i hi=>by interval_cases i;exact hv)).trans (le_of_eq ?_)
    have hpow : ({0}:Finset ℕ).powerset={∅,{0}} := by decide
    simp [listPoly,range_one,hpow]
  have h00 := phi_mono 7 2 (by norm_num) (hpoly (Function.update (fun _=>1) 0 1) (by simp))
  have h11 := phi_mono 7 2 (by norm_num) (hpoly (Function.update (fun _=>1) 0 2) (by simp))
  cases s <;> norm_num [phi,NDCS.pos] at h00 h11 ⊢ <;> linarith

theorem seven_virtual_zero (l₃ : List ℕ) (H : ℕ) (s : ℕ→Bool) :
    sevenCostSch l₃ H s 0=if s 5 then 1 else 0 := by
  have hq := (schedule_first_two l₃).1
  have hP : pSch (qsOf l₃) 0=5 := by rw [pSch,hq];decide
  have ht : tSch (qsOf l₃) 0=2 := by rw [tSch,hP];decide
  simp only [sevenCostSch,show (0:ℕ)≠1 by decide,if_false,affineCost,Ex,prod_empty,hq,hP,ht,mul_one]
  cases s 5 <;> norm_num [phi,NDCS.pos]

theorem seven_ded_zero (l₃ : List ℕ) (Q : Finset ℕ) :
    sevenDed (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃))
      (fun i=>decide (qSch (qsOf l₃) i∈Q)) 1 0=if 5∈Q then 0 else 1 := by
  have hq := (schedule_first_two l₃).1
  have hP : pSch (qsOf l₃) 0=5 := by rw [pSch,hq];decide
  have ht : tSch (qsOf l₃) 0=2 := by rw [tSch,hP];decide
  by_cases hh : 5∈Q <;> simp [sevenDed,hq,hP,ht,hh,skipHist,pexp,cmin,NDCS.pos] <;> norm_num

end NDCS.ListInst





