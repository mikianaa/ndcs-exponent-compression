import NDCS.ListStarFamily
import NDCS.GridPadTotal

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

def skipR (R : ℕ→ℕ) (c i : ℕ) : ℕ := if i=c then 0 else R i
noncomputable def skipLaw (q P t : ℕ→ℕ) (c i : ℕ) : ℕ→ℝ :=
  if i=c then GridCert.delta0 else fullLaw q P t i

theorem skipLaw_nonneg (q P t : ℕ→ℕ) (c : ℕ) (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i)
    (ht : ∀ i,t i≤P i) (i j : ℕ) : 0≤skipLaw q P t c i j := by
  unfold skipLaw
  split_ifs
  · exact delta0_nonneg j
  · obtain ⟨h1,h2,h3⟩ := fullLaw_ok q P t i (hp i) (ht i) (hq i)
    exact lawPt_nonneg _ _ _ h1 h2 h3 j

theorem skipLaw_surv_nonneg (q P t : ℕ→ℕ) (c : ℕ) (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i)
    (ht : ∀ i,t i≤P i) (i j : ℕ) : 0≤surv (skipLaw q P t c i) j := by
  unfold skipLaw
  split_ifs
  · exact surv_delta0_nonneg j
  · obtain ⟨h1,h2,h3⟩ := fullLaw_ok q P t i (hp i) (ht i) (hq i)
    exact surv_lawPt_nonneg _ _ _ h1 h2 h3 j

theorem skipLaw_vanish (q P t : ℕ→ℕ) (c k : ℕ) (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i)
    (ht : ∀ i,t i≤P i) : Vanish (surv (iterConv (skipLaw q P t c) k)) := by
  apply vanish_surv_iterConv _ k (fun i _=>skipLaw_nonneg q P t c hq hp ht i)
    (fun i _=>skipLaw_surv_nonneg q P t c hq hp ht i) _ k le_rfl
  intro i hi
  unfold skipLaw
  split_ifs
  · exact vanish_surv_delta0
  · obtain ⟨h1,h2,h3⟩ := fullLaw_ok q P t i (hp i) (ht i) (hq i)
    exact vanish_surv_lawPt _ _ _ h1 h2 h3

theorem skipLaw_dom (q P t : ℕ→ℕ) (c k : ℕ) (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i)
    (ht : ∀ i,t i≤P i) :
    ∀ j,surv (iterConv (skipLaw q P t c) k) j≤surv (iterConv (fullLaw q P t) k) j := by
  apply surv_iterConv_le _ _ k (fun i _=>skipLaw_nonneg q P t c hq hp ht i) _ _ k le_rfl
  · intro i hi j
    obtain ⟨h1,h2,h3⟩ := fullLaw_ok q P t i (hp i) (ht i) (hq i)
    exact lawPt_nonneg _ _ _ h1 h2 h3 j
  · intro i hi j
    unfold skipLaw
    split_ifs
    · rw [surv_delta0]
      split_ifs with hj
      · rw [hj,surv_zero]
      · obtain ⟨h1,h2,h3⟩ := fullLaw_ok q P t i (hp i) (ht i) (hq i)
        exact surv_lawPt_nonneg _ _ _ h1 h2 h3 j
    · exact le_rfl

theorem skip_moment_le (q P t : ℕ→ℕ) (c k N : ℕ) (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i)
    (ht : ∀ i,t i≤P i) (μ : ℝ) (hm : ∀ M,∑ j∈range M,iterConv (fullLaw q P t) k j*8^j≤μ) :
    ∑ j∈range N,iterConv (skipLaw q P t c) k j*8^j≤μ := by
  apply le_of_vanish _ _ ((8:ℝ)^N) (surv (iterConv (fullLaw q P t) k)) (by positivity)
    (vanish_fullLaw q P t k (fun i _=>hp i) (fun i _=>ht i) (fun i _=>hq i)) N
  intro M hM
  have hn : ∀ j,0 ≤ iterConv (fullLaw q P t) k j := by
    apply iterConv_nonneg _ k _ k le_rfl
    intro i hi j
    obtain ⟨h1,h2,h3⟩ := fullLaw_ok q P t i (hp i) (ht i) (hq i)
    exact lawPt_nonneg _ _ _ h1 h2 h3 j
  have hh := expect_le (iterConv (skipLaw q P t c) k) (iterConv (fullLaw q P t) k)
    (fun j=>(8:ℝ)^j) hn (skipLaw_dom q P t c k hq hp ht)
    (fun a b hab=>pow_le_pow_right₀ (by norm_num) hab) (fun _=>by positivity)
    N (surv_iterConv_nonneg _ k (fun i _=>skipLaw_nonneg q P t c hq hp ht i)
      (fun i _=>skipLaw_surv_nonneg q P t c hq hp ht i) k le_rfl N) M hM
  linarith [hm M]

theorem skip_lawT_eq (q P t R : ℕ→ℕ) (c : ℕ) :
    lawT (lawY q P t (skipR R c)) (skipR R c) c=GridCert.delta0 := by
  funext j
  unfold lawT lawY skipR
  simp only [if_true, Nat.le_zero]
  by_cases h : j=0
  · subst j; simp [piY,uY,GridCert.delta0]
  · simp [h,GridCert.delta0]

theorem skip_lawT_dom (q P t R : ℕ→ℕ) (c i j : ℕ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) (hR1 : ∀ i,q i=P i→R i=1) :
    surv (lawT (lawY q P t (skipR R c)) (skipR R c) i) j≤surv (skipLaw q P t c i) j := by
  by_cases hi : i=c
  · subst i
    rw [skip_lawT_eq]
    simp [skipLaw]
  · unfold skipLaw
    rw [if_neg hi]
    have he : lawT (lawY q P t (skipR R c)) (skipR R c) i=lawT (lawY q P t R) R i := by
      funext y; simp [lawT,lawY,skipR,hi]
    rw [he]
    exact surv_lawT_le q P t R i (hp i) (ht i) (hq i) (hR1 i) j

theorem skipOrdCost_partial (q P t R : ℕ→ℕ) (c k h N M : ℕ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) (hR1 : ∀ i,q i=P i→R i=1)
    (hN : ∑ i∈range k,skipR R c i<N) (hM : N≤M) :
    ordCost q P t (skipR R c) h k ≤ cst M (t k) (2*P k-t k) h (iterConv (skipLaw q P t c) k)+
      surv (iterConv (skipLaw q P t c) k) M * phi (P k) (t k) ((h:ℝ)*2^N) := by
  unfold ordCost
  rw [Ex_pow_mass _ _ k N hN (fun x=>phi (P k) (t k) ((h:ℝ)*x)),massY_eq_iterConv']
  have hpt : ∀ i<k,∀ y,0≤lawT (lawY q P t (skipR R c)) (skipR R c) i y :=
    fun i _ y=>lawT_lawY_nonneg q P t _ i (hp i) (ht i) (hq i) y
  have hpf : ∀ i<k,∀ y,0≤skipLaw q P t c i y := fun i _=>skipLaw_nonneg q P t c hq hp ht i
  have hst : ∀ i<k,∀ y,0≤surv (lawT (lawY q P t (skipR R c)) (skipR R c) i) y :=
    fun i _ y=>surv_lawT_lawY_nonneg q P t _ i (hp i) (ht i) (hq i) y
  have hh := expect_le _ (iterConv (skipLaw q P t c) k) (fun j=>phi (P k) (t k) ((h:ℝ)*2^j))
    (iterConv_nonneg _ k hpf k le_rfl)
    (surv_iterConv_le _ _ k hpt hpf (fun i _ j=>skip_lawT_dom q P t R c i j hq hp ht hR1) k le_rfl)
    (fun a b hab=>phi_mono _ _ (den_pos _ _ (hp k) (ht k)) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hab) (by positivity)))
    (fun _=>phi_nonneg _ _ (den_pos _ _ (hp k) (ht k)) _) N (surv_iterConv_nonneg _ k hpt hst k le_rfl N) M hM
  unfold cst
  simp_rw [rowPhi_zero (t k) (P k) h _ (by have := ht k;omega)]
  exact hh

theorem skipOrdCost_moment (q P t R : ℕ→ℕ) (c k h : ℕ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) (hR1 : ∀ i,q i=P i→R i=1)
    (μ : ℝ) (hm : ∀ M,∑ j∈range M,iterConv (fullLaw q P t) k j*8^j≤μ) :
    ordCost q P t (skipR R c) h k≤cst 45 (t k) (2*P k-t k) h (iterConv (skipLaw q P t c) k)+2*h*μ/4^45 := by
  let v := iterConv (skipLaw q P t c) k
  let N := (∑ i∈range k,skipR R c i)+1
  have hv : ∀ j,0≤v j := iterConv_nonneg _ k (fun i _=>skipLaw_nonneg q P t c hq hp ht i) k le_rfl
  have hd : 1≤2*P k-t k := by have := hp k; have := ht k; omega
  apply le_of_vanish _ _ (phi (P k) (t k) ((h:ℝ)*2^N)) (surv v)
    (phi_nonneg _ _ (den_pos _ _ (hp k) (ht k)) _) (skipLaw_vanish q P t c k hq hp ht) (max 45 N)
  intro M hM
  have hh := skipOrdCost_partial q P t R c k h N M hq hp ht hR1 (by dsimp [N];omega) (by omega)
  have hb := cst_tail_bound 45 M (t k) (2*P k-t k) h v (by omega) hd hv μ (skip_moment_le q P t c k M hq hp ht μ hm)
  linarith

end NDCS.ListInst

