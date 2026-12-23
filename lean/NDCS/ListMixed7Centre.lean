import NDCS.ListMixed7Early

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun SatInst GridSat
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

theorem sum_seven_swap (f g : ℕ→ℝ) (N : ℕ) (hN : 2≤N)
    (h0 : f 0≤g 1) (h1 : f 1≤g 0) (hrest : ∀ i∈Ico 2 N,f i≤g i) :
    ∑ i∈range N,f i≤∑ i∈range N,g i := by
  rw [← sum_range_add_sum_Ico f hN,← sum_range_add_sum_Ico g hN]
  have hh := sum_le_sum hrest
  simp only [sum_range_succ,sum_range_zero,zero_add] at *
  linarith

theorem seven_centred_bound (l₃ : List ℕ) (h₃ : L3OK l₃) (H : ℕ) (hH : 45≤H)
    (I : Finset ℕ) (tag : ℕ→Fin 4) (n : ℕ→ℕ) (u : Fin 4)
    (hn : ∀ l∈I,n l≠0) (hcen : ∀ l∈I,tag l=u→7∣n l)
    (hno : ∀ l∈I,tag l=u→n l≠7)
    (hsmall : ∀ l∈I,(n l).factorization 7≤1)
    (hprimes : ∀ l∈I,∀ p∈(n l).primeFactors,∃ i<(qsOf l₃).length,qSch (qsOf l₃) i=p)
    (Q : Finset ℕ) (hQ : Q.card≤5) (hQp : ∀ p∈Q,p.Prime∧p≠7)
    (hQsub : allPairPrimes I n 7⊆Q)
    (hsat : Q.card=5→∀ l∈I,7∣n l→n l≠7→∃ p∈Q,p∣n l) :
    ∑ k∈range (qsOf l₃).length,
      hybridStageCost (qSch (qsOf l₃)) (rSch (qsOf l₃) H) (pSch (qsOf l₃)) (tSch (qsOf l₃))
        (rSch (qsOf l₃) H) (fun _=>true)
        (tripledWeight I tag n (qSch (qsOf l₃)) (qsOf l₃).length u k) k <742/1000 := by
  classical
  let qs := qsOf l₃
  let K := qs.length
  let q := qSch qs
  let P := pSch qs
  let t := tSch qs
  let R := rSch qs H
  let w := fun k=>tripledWeight I tag n q K u k
  let cost := fun k=>hybridStageCost q R P t R (fun _=>true) (w k) k
  have hK : 2498≤K := list_qs_length l₃
  have hqp : ∀ i,(q i).Prime := qSch_prime qs (fun p hp=>(qsOf_prime h₃ p hp).1)
  have hq2 : ∀ i,2≤q i := fun i=>(hqp i).two_le
  have hp : ∀ i,1≤P i := by
    intro i
    have hh := (CaseInst.stageP_eq (q i) (hq2 i)).1
    change P i=q i∨P i+1=q i at hh
    have := hq2 i;omega
  have ht : ∀ i,t i≤P i := fun i=>stageT_le _ _ _
  have hqinj : ∀ i<K,∀ j<K,q i=q j→i=j := fun i hi j hj=>qSch_inj qs (qsOf_sorted h₃) i j hi hj
  have hR : ∀ i,R i+1≤2^R i := fun i=>Nat.lt_two_pow_self
  have hR1 : ∀ i,1≤R i := by intro i; unfold R rSch; split_ifs <;> omega
  have ⟨hq0,hq1⟩ := schedule_first_two l₃
  have hq0' : q 0=5 := hq0
  have hq1' : q 1=7 := hq1
  have hP0 : P 0=5 := by change stageP (q 0)=5;rw [hq0'];decide
  have hP1 : P 1=7 := by change stageP (q 1)=7;rw [hq1'];decide
  have ht0 : t 0=2 := by change stageT schedNs (0+3) (P 0)=2;rw [hP0];decide
  have ht1 : t 1=2 := by change stageT schedNs (1+3) (P 1)=2;rw [hP1];decide
  have ⟨hR0,hR1',ha0,ha1⟩ := schedule_first_two_params l₃ H
  have hc : 1<K := by omega
  have hcent : ∀ l∈I,tag l=u→q 1∣n l := by rw [hq1'];exact hcen
  have hsmall' : ∀ l∈I,(n l).factorization (q 1)≤1 := by rw [hq1'];exact hsmall
  have hw0 : w 0 ∅≤1 := by
    unfold w tripledWeight
    have hz : supportAtTag I tag n q K 0 ∅ u=0 := by
      by_contra hh
      have := (centred_tag_support I tag n q K 1 0 u ∅ hc (hqp _) hn hcent hh).1
      omega
    rw [hz,mul_zero,add_zero]
    exact supportAtTag_le _ _ _ _ _ _ _ _
  have hw1 : w 1 ∅≤1 := by
    unfold w tripledWeight
    have hz : supportAtTag I tag n q K 1 ∅ u=0 := by
      by_contra hh
      obtain ⟨l,hl,hlu,hS⟩ := supportAtTag_factors I tag n q K 1 ∅ u hn (fun i _=>hqp i) hprimes hh
      have hS' : (n l).primeFactors={q 1} := by simpa using hS
      have hform := singleton_form_of_support (n l) (q 1) (hn l hl) (hqp _) hS' (hsmall' l hl)
      exact hno l hl hlu (hform.trans hq1')
    rw [hz,mul_zero,add_zero]
    exact supportAtTag_le _ _ _ _ _ _ _ _
  have hw10 : w 1 {0}≤(if 5∈Q then 4 else 0) := by
    by_cases h5 : 5∈Q
    · simpa [h5,w] using tripledWeight_le I tag n q K u 1 {0}
    · have ha : q 0∉allPairPrimes I n (q 1) := by
        rw [hq0',hq1']; exact fun h=>h5 (hQsub h)
      have hzero : ∀ z : Fin 4,supportAtTag I tag n q K 1 {0} z=0 :=
        fun z=>supportAtTag_pair_absent_before I tag n q K 1 0 z hc (by decide) (fun i _=>hqp i)
          hqinj hn hprimes hsmall' ha
      simp [w,tripledWeight,hzero,h5]
  have h0 : cost 0≤0 := seven_early_zero q R P t R (w 0) hP0 ht0 hw0
  have h1 : cost 1≤(if 5∈Q then 1/6 else 0) := by
    have hh := seven_early_one q R P t R (w 1) (decide (5∈Q)) hP1 ht1 hR0 ha0 hw1 (by simpa using hw10)
    simpa using hh
  have hwb : ∀ k,1<k→∀ S⊆range k,w k S≤1+3*(if 1∈S then 1 else 0) := by
    intro k hk S hS
    unfold w tripledWeight
    have h0 := supportAtTag_le I tag n q K k S 0
    have h1 := supportAtTag_le I tag n q K k S u
    by_cases hs : 1∈S
    · simp [hs];omega
    · rw [if_neg hs]
      have hz : supportAtTag I tag n q K k S u=0 := by
        by_contra hh
        exact hs ((centred_tag_support I tag n q K 1 k u S hc (hqp _) hn hcent hh).2 hk)
      omega
  have hcapAbs : ∀ k<K,1<k→q k∉Q→w k {1}=0 := by
    intro k hk hk' hQk
    have ha : q k∉allPairPrimes I n (q 1) := by rw [hq1'];exact fun h=>hQk (hQsub h)
    have hz : ∀ z : Fin 4,supportAtTag I tag n q K k {1} z=0 :=
      fun z=>supportAtTag_pair_absent I tag n q K 1 k z hc hk hk' (fun i _=>hqp i) hqinj hn hprimes hsmall' ha
    simp [w,tripledWeight,hz]
  have hfront : ∑ k∈range 2498,cost k≤723/1000 := by
    by_cases hcap : Q.card≤4
    · let g := fun k=>sevenCostSch l₃ H (fun x=>decide (x∈Q)) k/6
      have hsum : ∑ k∈range 2498,cost k≤∑ k∈range 2498,g k := by
        apply sum_seven_swap _ _ _ (by decide)
        · simpa [g,sevenCostSch] using h0
        · unfold g
          rw [seven_virtual_zero]
          by_cases hh : 5∈Q <;> simpa [hh] using h1
        · intro k hk
          have hk' := mem_Ico.1 hk
          have hh := capSeven_stage_bound q R P t R 1 k (by omega) hR1' ha1
            (w k) (decide (q k∈Q)) (hwb k (by omega))
            (fun h=>hcapAbs k (by omega) (by omega) (by simpa using h)) hq2 hp ht hR
          change cost k≤_ at hh
          unfold g sevenCostSch
          simp only [show k≠1 by omega,if_false]
          linarith
      have hh := seven_cap_prefix l₃ h₃ H Q hcap
      unfold g at hsum
      rw [← sum_div] at hsum
      linarith
    · have hQ5 : Q.card=5 := by omega
      let Q' := fun j=>decide (q j∈Q)
      let g := fun k=>(sevenCostSch l₃ H (fun _=>true) k-sevenDed q P t Q' 1 k)/6
      have hsum : ∑ k∈range 2498,cost k≤∑ k∈range 2498,g k := by
        apply sum_seven_swap _ _ _ (by decide)
        · simpa [g,sevenCostSch,sevenDed] using h0
        · unfold g
          rw [seven_virtual_zero]
          have hd := seven_ded_zero l₃ Q
          change sevenDed q P t Q' 1 0=_ at hd
          rw [hd]
          by_cases hh : 5∈Q <;> norm_num [hh] at h1 ⊢ <;> linarith
        · intro k hk
          have hk' := mem_Ico.1 hk
          have hs : Q' k=false→∀ S,1∈S→S⊆insert 1 (((range k).erase 1).filter (fun i=>Q' i=false))→w k S=0 := by
            intro hQk S hcs hS
            have hQk' : q k∉Q := by simpa [Q'] using hQk
            have hprev : ∀ i∈S,q i∉Q := by
              intro i hi
              rcases mem_insert.1 (hS hi) with rfl|hi
              · rw [hq1'];exact fun hh=>(hQp 7 hh).2 rfl
              · simpa [Q'] using (mem_filter.1 hi).2
            have hh : ∀ z : Fin 4,supportAtTag I tag n q K k S z=0 :=
              fun z=>supportAtTag_sat_absent I tag n q K 1 k z S Q hc (by omega) (by omega)
                (fun i _=>hqp i) hqinj hn hprimes (by rw [hq1'];exact hsat hQ5)
                (fun p hp=>(hQp p hp).1) hcs hQk' hprev
            simp [w,tripledWeight,hh]
          have hh := satSeven_stage_bound q R P t R 1 k (by omega) hR1' hR1 ha1
            (w k) Q' (hwb k (by omega)) hs hq2 hp ht hR
          change cost k≤_ at hh
          unfold g sevenCostSch
          simp only [show k≠1 by omega,if_false,if_true]
          exact hh
      have hh := seven_sat_prefix l₃ h₃ H Q hQ
      unfold g at hsum
      rw [← sum_div,sum_sub_distrib] at hsum
      change (∑ k∈range 2498,sevenCostSch l₃ H (fun _=>true) k)-
        (∑ k∈range 2498,sevenDed q P t Q' 1 k)≤_ at hh
      linarith
  have hlast : ∑ k∈Ico 2498 K,cost k≤((contTail 4 massesN momentN+10^33:ℕ):ℝ)/Wsc := by
    refine (sum_le_sum fun k _=>?_).trans (scheduled_suffix_bound l₃ h₃ H hH)
    refine (hybridStage_le_dyadic q R P t R _ (w k) k hq2 hp ht hR).trans ?_
    exact listStage_le_unif q P t R k (w k) (fun S _=>tripledWeight_le I tag n q K u k S) hp ht hq2
  change ∑ k∈range K,cost k<_
  rw [sum_range_split _ _ _ hK]
  have hW : (Wsc:ℝ)=10^42 := by rw [Wsc_eq];norm_num
  rw [hW,contTail_eq] at hlast
  generalize (∑ k∈range 2498,cost k)=X at hfront ⊢
  generalize (∑ k∈Ico 2498 K,cost k)=Y at hlast ⊢
  norm_num at hlast
  linarith

end NDCS.ListInst



