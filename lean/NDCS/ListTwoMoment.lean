import NDCS.ListTwoPhaseProg

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

theorem skipOrdCost_moment_L (q P t R : ℕ→ℕ) (c k h L : ℕ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) (hR1 : ∀ i,q i=P i→R i=1)
    (μ : ℝ) (hm : ∀ M,∑ j∈range M,iterConv (fullLaw q P t) k j*8^j≤μ) :
    ordCost q P t (skipR R c) h k≤cst L (t k) (2*P k-t k) h (iterConv (skipLaw q P t c) k)+2*h*μ/4^L := by
  let v := iterConv (skipLaw q P t c) k
  let N := (∑ i∈range k,skipR R c i)+1
  have hv : ∀ j,0≤v j := iterConv_nonneg _ k (fun i _=>skipLaw_nonneg q P t c hq hp ht i) k le_rfl
  have hd : 1≤2*P k-t k := by have := hp k; have := ht k; omega
  apply le_of_vanish _ _ (phi (P k) (t k) ((h:ℝ)*2^N)) (surv v)
    (phi_nonneg _ _ (den_pos _ _ (hp k) (ht k)) _) (skipLaw_vanish q P t c k hq hp ht) (max L N)
  intro M hM
  have hh := skipOrdCost_partial q P t R c k h N M hq hp ht hR1 (by dsimp [N];omega) (by omega)
  have hb := cst_tail_bound L M (t k) (2*P k-t k) h v (by omega) hd hv μ (skip_moment_le q P t c k M hq hp ht μ hm)
  linarith

theorem skipOrdCost_geom_bound_L (q P t R : ℕ→ℕ) (c k G h L : ℕ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i)
    (hR1 : ∀ i,q i=P i→R i=1)
    (μ : ℝ) (hm : ∀ M,∑ j∈range M,iterConv (fullLaw q P t) k j*8^j≤μ) :
    ∑ g∈range G,geom g*ordCost q P t (skipR R c) ((h:ℝ)*2^g) k ≤
      cst L (t k) (2*P k-t k) h (conv geom (iterConv (skipLaw q P t c) k))+
      2*h*(16/9*μ)/4^L := by
  let v := iterConv (skipLaw q P t c) k
  have hv : ∀ j,0≤v j := iterConv_nonneg _ k (fun i _=>skipLaw_nonneg q P t c hq hp ht i) k le_rfl
  have hd : 1≤2*P k-t k := by have := hp k; have := ht k; omega
  let N := (∑ i∈range k,skipR R c i)+1
  let E := ∑ g∈range G,geom g*phi (P k) (t k) ((h:ℝ)*2^g*2^N)
  have hE : 0≤E := sum_nonneg fun g _=>mul_nonneg (geom_nonneg _) (phi_nonneg _ _ (den_pos _ _ (hp k) (ht k)) _)
  apply le_of_vanish _ _ E (surv v) hE
    (skipLaw_vanish q P t c k hq hp ht) (max L N)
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
  have hb := cst_tail_bound L (G+M) (t k) (2*P k-t k) h (conv geom v) (by omega) hd
    (fun j=>conv_nonneg _ _ geom_nonneg hv j) (16/9*μ) hs
  linarith


theorem ordCost_skip_before (q P t R : ℕ→ℕ) (c k : ℕ) (h : ℝ) (hk : k≤c) :
    ordCost q P t R h k=ordCost q P t (skipR R c) h k := by
  unfold ordCost
  apply Ex_congr_below
  · intro i hi; funext b; simp [lawY,skipR,show i≠c by omega]
  · intro i hi; simp [skipR,show i≠c by omega]
  · intro i hi; rfl

theorem oneThree_after_cst (q e P t R : ℕ→ℕ) (c d k h L : ℕ) (hdk : d<k)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i)
    (hR1 : ∀ i,q i=P i→R i=1) (hq17 : 17≤q d) (ha : aq q (deltaS P t) d≤1/14)
    (μ : ℝ) (hμ : 0≤μ)
    (hm : ∀ M,∑ j∈range M,iterConv (fullLaw q P t) k j*8^j≤μ) :
    oneThreeCost q e P t (skipR R c) d h k ≤
      13/14*cst L (t k) (2*P k-t k) h (iterConv (skipLaw q P t c) k)+
      1/14*cst L (t k) (2*P k-t k) (3*h) (conv geom (iterConv (skipLaw q P t c) k))+
      10*h*μ/4^L := by
  let E := ordCost q P t (skipR R c) ((h:ℝ)*(3*2^(e d))) k
  have hE : 0≤E := ordCost_nonneg q P t _ _ k hq hp ht
  apply le_of_vanish _ _ E (fun G=>surv (centreMass (1/14)) (G+1)) hE centreGeom_vanish (e d)
  intro G hG
  have hh := oneThree_after_bound q e P t (skipR R c) d k h (by positivity) hdk hq hp ht hq17 ha G hG
  have hbase := skipOrdCost_moment_L q P t R c k h L hq hp ht hR1 μ hm
  have hshift := skipOrdCost_geom_bound_L q P t R c k G (3*h) L hq hp ht hR1 μ hm
  push_cast at hshift
  have he : ∑ j∈range G,geom j*ordCost q P t (skipR R c) ((h:ℝ)*(3*2^j)) k =
      ∑ j∈range G,geom j*ordCost q P t (skipR R c) (3*(h:ℝ)*2^j) k := by
    apply sum_congr rfl
    intro j _
    congr 2
    ring
  rw [he] at hh
  have hnon : 0≤(h:ℝ)*μ/4^L := by positivity
  have hb1 : (2*(h:ℝ)*μ/4^L)=2*((h:ℝ)*μ/4^L) := by ring
  have hb2 : 2*(3*(h:ℝ))*(16/9*μ)/4^L=(32/3)*((h:ℝ)*μ/4^L) := by ring
  have hb3 : 10*(h:ℝ)*μ/4^L=10*((h:ℝ)*μ/4^L) := by ring
  rw [hb1] at hbase
  rw [hb2] at hshift
  rw [hb3]
  dsimp only [E]
  linarith only [hh,hbase,hshift,hnon]

end NDCS.ListInst

