import NDCS.ListCentreMoment

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

theorem schedule_centre_prob (l₃ : List ℕ) (h₃ : L3OK l₃) (c : ℕ)
    (hc : c<(qsOf l₃).length) (h17 : 17≤qSch (qsOf l₃) c) :
    aq (qSch (qsOf l₃)) (deltaS (pSch (qsOf l₃)) (tSch (qsOf l₃))) c≤1/14 := by
  let qs := qsOf l₃
  let q := qSch qs
  let P := pSch qs
  let t := tSch qs
  have hqp : (q c).Prime := qSch_prime qs (fun p hp=>(qsOf_prime h₃ p hp).1) c
  have hq2 := hqp.two_le
  have hP1 : 1≤P c := by
    have hh := (CaseInst.stageP_eq (q c) hq2).1
    change P c=q c∨P c+1=q c at hh
    omega
  have ht : t c≤P c := stageT_le _ _ _
  change aq q (deltaS P t) c≤1/14
  rw [aq_eq q P t c hP1 ht (by omega)]
  apply a_le_one_div_14
  · exact Nat.mul_pos (by omega) (by omega)
  change 28*stageP (q c)≤q c*stageD schedNs (c+3) (q c)
  by_cases hbig : 28≤q c
  · exact stage_28 _ _ _ hbig
  have h17' : 17≤q c := h17
  have hsmall : q c=17∨q c=19∨q c=23 := by
    interval_cases hcq : q c <;> first | decide | exact False.elim ((by decide : ¬Nat.Prime _) hqp)
  have hpos4 : q 4=17 := by
    rw [show q 4=qSch (qsOf l₃) 4 by rfl,qSch_prefix _ _ (by decide),qAt,qsAll_eq,GridRun.stagePrimes_eq]
    decide
  have hpos5 : q 5=19 := by
    rw [show q 5=qSch (qsOf l₃) 5 by rfl,qSch_prefix _ _ (by decide),qAt,qsAll_eq,GridRun.stagePrimes_eq]
    decide
  have hpos6 : q 6=23 := by
    rw [show q 6=qSch (qsOf l₃) 6 by rfl,qSch_prefix _ _ (by decide),qAt,qsAll_eq,GridRun.stagePrimes_eq]
    decide
  have hK : 2498≤qs.length := list_qs_length l₃
  have hi := qSch_inj qs (qsOf_sorted h₃)
  rcases hsmall with h|h|h
  · have he : c=4 := hi c 4 hc (by omega) (h.trans hpos4.symm)
    rw [he,hpos4]
    exact stage_28_small.1
  · have he : c=5 := hi c 5 hc (by omega) (h.trans hpos5.symm)
    rw [he,hpos5]
    exact stage_28_small.2.1
  · have he : c=6 := hi c 6 hc (by omega) (h.trans hpos6.symm)
    rw [he,hpos6]
    exact stage_28_small.2.2

theorem large_centre_bound (l₃ : List ℕ) (h₃ : L3OK l₃) (H : ℕ) (hH : 45≤H)
    (I : Finset ℕ) (tag : ℕ→Fin 4) (n : ℕ→ℕ) (u : Fin 4) (c : ℕ)
    (hc : c<(qsOf l₃).length) (h17 : 17≤qSch (qsOf l₃) c)
    (hn : ∀ l∈I,n l≠0) (hcen : ∀ l∈I,tag l=u→qSch (qsOf l₃) c∣n l) :
    ∑ k∈range (qsOf l₃).length,
      hybridStageCost (qSch (qsOf l₃)) (rSch (qsOf l₃) H) (pSch (qsOf l₃)) (tSch (qsOf l₃))
        (rSch (qsOf l₃) H) (fun i=>decide (i=c))
        (tripledWeight I tag n (qSch (qsOf l₃)) (qsOf l₃).length u k) k < 9/10 := by
  let qs := qsOf l₃
  let K := qs.length
  let q := qSch qs
  let P := pSch qs
  let t := tSch qs
  let R := rSch qs H
  let w := fun k=>tripledWeight I tag n q K u k
  let μ : ℝ := (momentN:ℝ)/Wsc
  let cost := fun k=>hybridStageCost q R P t R (fun i=>decide (i=c)) (w k) k
  have hW : (0:ℝ)<Wsc := by exact_mod_cast Wsc_pos
  have hμ : 0≤μ := div_nonneg (Nat.cast_nonneg _) hW.le
  have hK : 2498≤K := list_qs_length l₃
  have hqp : ∀ i,(q i).Prime := qSch_prime qs (fun p hp=>(qsOf_prime h₃ p hp).1)
  have hq2 : ∀ i,2≤q i := fun i=>(hqp i).two_le
  have hp : ∀ i,1≤P i := by
    intro i
    have hh := (CaseInst.stageP_eq (q i) (hq2 i)).1
    change P i=q i∨P i+1=q i at hh
    have := hq2 i
    omega
  have ht : ∀ i,t i≤P i := fun i=>stageT_le _ _ _
  have hR1 : ∀ i,q i=P i→R i=1 := by intro i hi; simp [R,rSch,q,P,hi]
  have hRe : ∀ i,R i+1≤2^R i := fun i=>Nat.lt_two_pow_self
  have ha := schedule_centre_prob l₃ h₃ c hc h17
  have hfirst : ∀ k<2498,cost k≤heavyStage schedNs qsAll 45 (c+3) k+20*μ/4^45 := by
    intro k hk
    have h0 := hybrid_tripled_le_env I tag n q R P t R K c k u hc hn (hqp c) hcen hq2 hp ht
    have hm : ∀ M, ∑ j∈range M,iterConv (fullLaw q P t) k j*8^j≤μ := by
      intro M
      change _≤(momentN:ℝ)/Wsc
      rw [schedule_full_law l₃ k hk.le,le_div_iff₀ hW,mul_comm]
      exact prefix_full_moment k M hk.le
    refine h0.trans ?_
    have hb := centre_env_heavy_stage q R P t R c k hq2 hp ht hR1 h17 ha μ hμ hm
    have hv := schedule_full_law l₃ k hk.le
    have hqa := qSch_prefix l₃ k hk
    have hPa : P k=PAt qsAll (3+k) := by change stageP (qSch qs k)=_; rw [hqa,show k+3=3+k by omega]; rfl
    have hta : t k=tAt qsAll schedNs (3+k) := by change stageT schedNs (k+3) (P k)=_; rw [hPa,show k+3=3+k by omega]; rfl
    dsimp only at hb
    unfold heavyStage dAt
    dsimp only
    rw [← hPa,← hta,← hv]
    have hlt : k<c ↔ 3+k<c+3 := by omega
    have heq : k=c ↔ 3+k=c+3 := by omega
    simpa only [hlt,heq] using hb
  have hsum : ∑ k∈range 2498,cost k≤
      heavyEx schedNs 45 (c+3) GridRun.stagePrimes 3 GridCert.delta0+2498*(20*μ/4^45) := by
    have hh := sum_le_sum (s:=range 2498) (fun k hk=>hfirst k (mem_range.1 hk))
    rw [sum_add_distrib,← heavyEx_fLaw] at hh
    simpa using hh
  have hcert : 2501≤c+3∨17≤GridRun.stagePrimes.getD (c+3-3) 0 := by
    by_cases HH : 2498≤c
    · exact Or.inl (by omega)
    · right
      have h := qSch_prefix l₃ c (by omega)
      rw [qAt,qsAll_eq] at h
      have : 17≤qSch qs c := h17
      rwa [h] at this
  have hnum := MLarge.heavy_bound (c+3) (by omega) hcert
  have hlast : ∑ k∈Ico 2498 K,cost k≤
      ((contTail 4 massesN momentN+10^33:ℕ):ℝ)/Wsc := by
    refine (sum_le_sum fun k _=>?_).trans (scheduled_suffix_bound l₃ h₃ H hH)
    refine (hybridStage_le_dyadic q R P t R _ (w k) k hq2 hp ht hRe).trans ?_
    exact listStage_le_unif q P t R k (w k) (fun S _=>tripledWeight_le I tag n q K u k S) hp ht hq2
  change ∑ k∈range K,cost k<_
  rw [sum_range_split _ _ _ hK]
  have hW' : (Wsc:ℝ)=10^42 := by rw [Wsc_eq]; norm_num
  have hnum' : heavyEx schedNs 45 (c+3) GridRun.stagePrimes 3 GridCert.delta0≤826016138578708291882620895714108995827482/(Wsc:ℝ) := by
    rw [le_div_iff₀ hW,mul_comm,hW']
    exact hnum
  dsimp [μ] at hsum
  rw [hW',contTail_eq] at hlast
  rw [hW'] at hsum hnum'
  norm_num [momentN] at hsum hlast hnum' ⊢
  linarith

end NDCS.ListInst

