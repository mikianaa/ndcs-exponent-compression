import NDCS.ListCentreSmallParams
import NDCS.ListCentreSmallStage

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun Assembly
set_option maxHeartbeats 1000000
set_option maxRecDepth 50000

theorem small_centre_bound (l₃ : List ℕ) (h₃ : L3OK l₃) (H : ℕ) (hH : 45≤H)
    (I : Finset ℕ) (tag : ℕ→Fin 4) (n : ℕ→ℕ) (u : Fin 4) (c : ℕ)
    (hc : c<(qsOf l₃).length) (hcp : qSch (qsOf l₃) c=11∨qSch (qsOf l₃) c=13)
    (hn : ∀ l∈I,n l≠0) (hcen : ∀ l∈I,tag l=u→qSch (qsOf l₃) c∣n l) :
    ∑ k∈range (qsOf l₃).length,
      hybridStageCost (qSch (qsOf l₃)) (rSch (qsOf l₃) H) (pSch (qsOf l₃)) (tSch (qsOf l₃))
        (rSch (qsOf l₃) H) (fun i=>decide (i=c))
        (tripledWeight I tag n (qSch (qsOf l₃)) (qsOf l₃).length u k) k < 99/100 := by
  let qs := qsOf l₃
  let K := qs.length
  let q := qSch qs
  let P := pSch qs
  let t := tSch qs
  let R := rSch qs H
  let w := fun k=>tripledWeight I tag n q K u k
  let μ : ℝ := (momentN:ℝ)/Wsc
  let cost := fun k=>hybridStageCost q R P t R (fun i=>decide (i=c)) (w k) k
  let a := aq q (deltaS P t)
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
  have ⟨h2,h3⟩ := schedule_small_indices l₃
  have ⟨hR2,hR3,ha2,ha3⟩ := schedule_small_params l₃ H
  have hc23 : c=2∨c=3 := by
    rcases hcp with hh|hh
    · exact Or.inl (qSch_inj qs (qsOf_sorted h₃) c 2 hc (by omega) (hh.trans h2.symm))
    · exact Or.inr (qSch_inj qs (qsOf_sorted h₃) c 3 hc (by omega) (hh.trans h3.symm))
  have hRc : R c=1 := by
    rcases hc23 with he|he
    · rw [he]; exact hR2
    · rw [he]; exact hR3
  have hfirst : ∀ k<2498,cost k≤regStageSch l₃ 45 c k+20*μ/4^45 := by
    intro k hk
    have h0 := hybrid_tripled_le_env I tag n q R P t R K c k u hc hn (hqp c) hcen hq2 hp ht
    have hm : ∀ M, ∑ j∈range M,iterConv (fullLaw q P t) k j*8^j≤μ := by
      intro M
      change _≤(momentN:ℝ)/Wsc
      rw [schedule_full_law l₃ k hk.le,le_div_iff₀ hW,mul_comm]
      exact prefix_full_moment k M hk.le
    refine h0.trans ?_
    unfold regStageSch
    dsimp only
    exact small_env_reg_stage q P t R c k hq2 hp ht hR1 hc23 hRc hR2 hR3 ha2 ha3 μ hμ hm

  have hsum : ∑ k∈range 2498,cost k≤
      regEx schedNs 45 (c+3) (1/9) GridRun.stagePrimes 3 GridCert.delta0 GridCert.delta0+2498*(20*μ/4^45) := by
    have hh := sum_le_sum (s:=range 2498) (fun k hk=>hfirst k (mem_range.1 hk))
    rw [sum_add_distrib,← regEx_schedule l₃ 45 c] at hh
    simpa only [sum_const,card_range,nsmul_eq_mul] using hh
  have hnum := MLarge.reg_bound (c+3) (by omega)
  have hlast : ∑ k∈Ico 2498 K,cost k≤
      ((contTail 4 massesN momentN+10^33:ℕ):ℝ)/Wsc := by
    refine (sum_le_sum fun k _=>?_).trans (scheduled_suffix_bound l₃ h₃ H hH)
    refine (hybridStage_le_dyadic q R P t R _ (w k) k hq2 hp ht hRe).trans ?_
    exact listStage_le_unif q P t R k (w k) (fun S _=>tripledWeight_le I tag n q K u k S) hp ht hq2
  change ∑ k∈range K,cost k<_
  rw [sum_range_split _ _ _ hK]
  have hW' : (Wsc:ℝ)=10^42 := by rw [Wsc_eq]; norm_num
  have hnum' : regEx schedNs 45 (c+3) (1/9) GridRun.stagePrimes 3 GridCert.delta0 GridCert.delta0≤
      951131355034351240158701983392615103086325/(Wsc:ℝ) := by
    rw [le_div_iff₀ hW,mul_comm,hW']
    have hα : ((22:ℕ):ℝ)/(198:ℕ)=1/9 := by norm_num
    rw [hα] at hnum
    exact hnum
  dsimp [μ] at hsum
  rw [hW',contTail_eq] at hlast
  rw [hW'] at hsum hnum'
  generalize regEx schedNs 45 (c+3) (1/9) GridRun.stagePrimes 3 GridCert.delta0 GridCert.delta0 = Z at hsum hnum'
  generalize (∑ k∈range 2498,cost k) = X at hsum ⊢
  generalize (∑ k∈Ico 2498 K,cost k) = Y at hlast ⊢
  norm_num [momentN] at hsum hlast hnum' ⊢
  linarith

theorem small_centre_is_bound (p : ℕ) (hp : p=11∨p=13) : CentreBound p := by
  intro l₃ h₃ H hH I tag n u c hc he hn hcen
  have hh := small_centre_bound l₃ h₃ H hH I tag n u c hc (by rwa [he]) hn (by simpa [he] using hcen)
  linarith

theorem case_star_small {D : Finset ℕ} {a b : ℕ→ℤ} {v : ℤ} {p : ℕ} {sA sB sC : Status}
    (ctx : SliceCtx D a b v) (hp : p=11∨p=13) (h : LargeCase D b v p sA sB sC) : False :=
  case_star_generic ctx (small_centre_is_bound p hp) h

theorem case_35b_star_small {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ} {p : ℕ}
    (hS : Slice35 D a b w u) (h35 : C35b D b) (hp : p=11∨p=13) (h : Centre35 D b w u p) : False :=
  case_35b_star_generic hS h35 (small_centre_is_bound p hp) h

end NDCS.ListInst

