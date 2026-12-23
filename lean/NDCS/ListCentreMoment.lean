import NDCS.ListCentreBound

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

theorem ordCost_moment_bound (q P t R : ℕ→ℕ) (k h : ℕ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i)
    (hR1 : ∀ i,q i=P i→R i=1)
    (μ : ℝ) (hm : ∀ M,∑ j∈range M,iterConv (fullLaw q P t) k j*8^j≤μ) :
    ordCost q P t R h k ≤ cst 45 (t k) (2*P k-t k) h (iterConv (fullLaw q P t) k) +
      2*h*μ/4^45 := by
  let v := iterConv (fullLaw q P t) k
  have hv : ∀ j,0≤v j := by
    apply iterConv_nonneg
    · intro i hi y
      obtain ⟨h1,h2,h3⟩ := fullLaw_ok q P t i (hp i) (ht i) (hq i)
      exact lawPt_nonneg _ _ _ h1 h2 h3 y
    · exact le_rfl
  have hd : 1≤2*P k-t k := by have := hp k; have := ht k; omega
  let N := (∑ i∈range k,R i)+1
  apply le_of_vanish _ _ (phi (P k) (t k) ((h:ℝ)*2^N)) (surv v)
    (phi_nonneg _ _ (den_pos _ _ (hp k) (ht k)) _)
    (vanish_fullLaw q P t k (fun i _=>hp i) (fun i _=>ht i) (fun i _=>hq i)) (max 45 N)
  intro M hM
  have h0 := ordCost_partial q P t R k h (by positivity) hq hp ht hR1 N M (by dsimp [N];omega) (by omega)
  change ordCost q P t R h k≤∑ j∈range M,v j*phi (P k) (t k) ((h:ℝ)*2^j) + _ at h0
  have he : ∑ j∈range M,v j*phi (P k) (t k) ((h:ℝ)*2^j)=cst M (t k) (2*P k-t k) h v := by
    unfold cst
    apply sum_congr rfl
    intro j _
    rw [rowPhi_zero _ _ _ _ (by have := ht k;omega)]
  rw [he] at h0
  have hh := cst_tail_bound 45 M (t k) (2*P k-t k) h v (by omega) hd hv μ (hm M)
  linarith

theorem ordCost_geom_bound (q P t R : ℕ→ℕ) (k G : ℕ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i)
    (hR1 : ∀ i,q i=P i→R i=1)
    (μ : ℝ) (hm : ∀ M,∑ j∈range M,iterConv (fullLaw q P t) k j*8^j≤μ) :
    ∑ g∈range G,geom g*ordCost q P t R (5*2^g) k ≤
      cst 45 (t k) (2*P k-t k) 5 (conv geom (iterConv (fullLaw q P t) k))+
      10*(16/9*μ)/4^45 := by
  let v := iterConv (fullLaw q P t) k
  have hv : ∀ j,0≤v j := by
    apply iterConv_nonneg
    · intro i hi y
      obtain ⟨h1,h2,h3⟩ := fullLaw_ok q P t i (hp i) (ht i) (hq i)
      exact lawPt_nonneg _ _ _ h1 h2 h3 y
    · exact le_rfl
  have hd : 1≤2*P k-t k := by have := hp k; have := ht k; omega
  let N := (∑ i∈range k,R i)+1
  let E := ∑ g∈range G,geom g*phi (P k) (t k) (5*2^g*2^N)
  have hE : 0≤E := sum_nonneg fun g _=>mul_nonneg (geom_nonneg _) (phi_nonneg _ _ (den_pos _ _ (hp k) (ht k)) _)
  apply le_of_vanish _ _ E (surv v) hE
    (vanish_fullLaw q P t k (fun i _=>hp i) (fun i _=>ht i) (fun i _=>hq i)) (max 45 N)
  intro M hM
  have h0 : ∑ g∈range G,geom g*ordCost q P t R (5*2^g) k ≤
      ∑ g∈range G,geom g*(∑ j∈range M,v j*rowPhi (t k) (2*P k-t k) 0 5 (g+j)+
        surv v M*phi (P k) (t k) (5*2^g*2^N)) := by
    apply sum_le_sum
    intro g _
    apply mul_le_mul_of_nonneg_left _ (geom_nonneg _)
    have hh := ordCost_partial q P t R k (5*2^g) (by positivity) hq hp ht hR1 N M (by dsimp [N];omega) (by omega)
    change _≤∑ j∈range M,v j*phi (P k) (t k) (5*2^g*2^j)+_ at hh
    refine hh.trans (le_of_eq ?_)
    congr 1
    apply sum_congr rfl
    intro j _
    rw [rowPhi_zero _ _ _ _ (by have := ht k;omega),pow_add]
    rw [mul_assoc]
    norm_num
  have he : ∑ g∈range G,geom g*(∑ j∈range M,v j*rowPhi (t k) (2*P k-t k) 0 5 (g+j)+
      surv v M*phi (P k) (t k) (5*2^g*2^N)) =
      (∑ g∈range G,geom g*∑ j∈range M,v j*rowPhi (t k) (2*P k-t k) 0 5 (g+j))+surv v M*E := by
    simp only [mul_add,sum_add_distrib,E,mul_sum]
    congr 1
    apply sum_congr rfl
    intro g _; ring
  rw [he] at h0
  have hrect := cst_rect_le (t k) (2*P k-t k) 5 G M v hv
  have hshift := shift_moment v hv (G+M)
  have hs : ∑ j∈range (G+M),conv geom v j*8^j≤16/9*μ :=
    hshift.trans (mul_le_mul_of_nonneg_left (hm (G+M)) (by norm_num))
  have hb := cst_tail_bound 45 (G+M) (t k) (2*P k-t k) 5 (conv geom v) (by omega) hd
    (fun j=>conv_nonneg _ _ geom_nonneg hv j) (16/9*μ) hs
  norm_num at hb
  linarith

theorem centre_env_heavy_stage (q e P t R : ℕ→ℕ) (c k : ℕ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i)
    (hR1 : ∀ i,q i=P i→R i=1) (hq17 : 17≤q c)
    (ha : aq q (deltaS P t) c≤1/14)
    (μ : ℝ) (hμ : 0≤μ) (hm : ∀ M,∑ j∈range M,iterConv (fullLaw q P t) k j*8^j≤μ) :
    Ex (hybLaw q e R (aq q (deltaS P t)) (fun i=>decide (i=c))) (hybB e R (fun i=>decide (i=c)))
      (hybVal (fun i=>decide (i=c))) k (fun v=>phi (P k) (t k) (centreEnv c k v)) (fun _=>1) ≤
    (let v := iterConv (fullLaw q P t) k
     let T := t k
     let D := 2*P k-t k
     if k<c then cst 45 T D 1 v else if k=c then cst 45 T D 4 v else
       13/14*cst 45 T D 1 v+1/14*cst 45 T D 5 (conv geom v)) + 20*μ/4^45 := by
  let v := iterConv (fullLaw q P t) k
  by_cases hc : k≤c
  · rw [centre_before_eq q e P t R c k hc]
    dsimp only
    by_cases hlt : k<c
    · simp only [hlt,if_true]
      have hh := ordCost_moment_bound q P t R k 1 hq hp ht hR1 μ hm
      norm_num at hh
      linarith
    · have he : k=c := by omega
      simp only [he,lt_self_iff_false,if_false,if_true]
      have hh := ordCost_moment_bound q P t R c 4 hq hp ht hR1 μ (by rwa [he] at hm)
      norm_num at hh
      linarith
  · have hck : c<k := by omega
    dsimp only
    rw [if_neg (by omega),if_neg (by omega)]
    apply le_of_vanish _ _ (ordCost q P t R (5*2^(e c)) k)
      (fun G=>surv (centreMass (1/14)) (G+1))
      (ordCost_nonneg q P t R _ k hq hp ht) centreGeom_vanish (e c)
    intro G hG
    have ha' := centre_after_bound q e P t R c k hck hq hp ht hq17 ha G hG
    have h1 := ordCost_moment_bound q P t R k 1 hq hp ht hR1 μ hm
    have h2 := ordCost_geom_bound q P t R k G hq hp ht hR1 μ hm
    norm_num at h1 h2 ⊢
    linarith

end NDCS.ListInst

