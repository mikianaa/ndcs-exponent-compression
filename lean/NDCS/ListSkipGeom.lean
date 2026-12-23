import NDCS.ListTwoCoupling

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

theorem skipOrdCost_geom_bound (q P t R : ℕ→ℕ) (c k G h : ℕ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i)
    (hR1 : ∀ i,q i=P i→R i=1)
    (μ : ℝ) (hm : ∀ M,∑ j∈range M,iterConv (fullLaw q P t) k j*8^j≤μ) :
    ∑ g∈range G,geom g*ordCost q P t (skipR R c) ((h:ℝ)*2^g) k ≤
      cst 45 (t k) (2*P k-t k) h (conv geom (iterConv (skipLaw q P t c) k))+
      2*h*(16/9*μ)/4^45 := by
  let v := iterConv (skipLaw q P t c) k
  have hv : ∀ j,0≤v j := iterConv_nonneg _ k (fun i _=>skipLaw_nonneg q P t c hq hp ht i) k le_rfl
  have hd : 1≤2*P k-t k := by have := hp k; have := ht k; omega
  let N := (∑ i∈range k,skipR R c i)+1
  let E := ∑ g∈range G,geom g*phi (P k) (t k) ((h:ℝ)*2^g*2^N)
  have hE : 0≤E := sum_nonneg fun g _=>mul_nonneg (geom_nonneg _) (phi_nonneg _ _ (den_pos _ _ (hp k) (ht k)) _)
  apply le_of_vanish _ _ E (surv v) hE
    (skipLaw_vanish q P t c k hq hp ht) (max 45 N)
  intro M hM
  have h0 : ∑ g∈range G,geom g*ordCost q P t (skipR R c) ((h:ℝ)*2^g) k ≤
      ∑ g∈range G,geom g*(∑ j∈range M,v j*rowPhi (t k) (2*P k-t k) 0 h (g+j)+
        surv v M*phi (P k) (t k) ((h:ℝ)*2^g*2^N)) := by
    apply sum_le_sum
    intro g _
    apply mul_le_mul_of_nonneg_left _ (geom_nonneg _)
    have hh := skipOrdCost_partial q P t R c k (h*2^g) N M hq hp ht hR1 (by dsimp [N];omega) (by omega)
    push_cast at hh
    refine hh.trans (le_of_eq ?_)
    congr 1
    unfold cst
    apply sum_congr rfl
    intro j _
    rw [rowPhi_zero _ _ _ _ (by have := ht k;omega),rowPhi_zero _ _ _ _ (by have := ht k;omega),pow_add]
    push_cast
    rw [mul_assoc]
  have he : ∑ g∈range G,geom g*(∑ j∈range M,v j*rowPhi (t k) (2*P k-t k) 0 h (g+j)+
      surv v M*phi (P k) (t k) ((h:ℝ)*2^g*2^N)) =
      (∑ g∈range G,geom g*∑ j∈range M,v j*rowPhi (t k) (2*P k-t k) 0 h (g+j))+surv v M*E := by
    simp only [mul_add,sum_add_distrib,E,mul_sum]
    congr 1
    apply sum_congr rfl
    intro g _; ring
  rw [he] at h0
  have hrect := cst_rect_le (t k) (2*P k-t k) h G M v hv
  have hshift := shift_moment v hv (G+M)
  have hs : ∑ j∈range (G+M),conv geom v j*8^j≤16/9*μ :=
    hshift.trans (mul_le_mul_of_nonneg_left (skip_moment_le q P t c k (G+M) hq hp ht μ hm) (by norm_num))
  have hb := cst_tail_bound 45 (G+M) (t k) (2*P k-t k) h (conv geom v) (by omega) hd
    (fun j=>conv_nonneg _ _ geom_nonneg hv j) (16/9*μ) hs
  linarith


end NDCS.ListInst

