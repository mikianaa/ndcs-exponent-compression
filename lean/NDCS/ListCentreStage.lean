import NDCS.ListCentreAfter

namespace NDCS.ListInst
open Finset GridCase GridBridge CaseInst Slice
set_option maxHeartbeats 3000000
variable {ι : Type*}

theorem hybrid_tripled_le_env (I : Finset ι) (tag : ι→Fin 4) (n : ι→ℕ) (q e P t R : ℕ→ℕ)
    (K c k : ℕ) (u : Fin 4) (hc : c<K) (hn : ∀ l∈I,n l≠0)
    (hqp : (q c).Prime) (hcen : ∀ l∈I,tag l=u→q c∣n l)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) :
    hybridStageCost q e P t R (fun i=>decide (i=c)) (tripledWeight I tag n q K u k) k ≤
      Ex (hybLaw q e R (aq q (deltaS P t)) (fun i=>decide (i=c))) (hybB e R (fun i=>decide (i=c)))
        (hybVal (fun i=>decide (i=c))) k (fun v=>phi (P k) (t k) (centreEnv c k v)) (fun _=>1) := by
  unfold hybridStageCost
  apply Ex_mono_pt
  · intro i b _
    exact hybLaw_nonneg q e P t R _ hq hp ht i b
  · intro β _
    apply phi_mono _ _ (den_pos _ _ (hp k) (ht k))
    apply tripledPoly_le_centre I tag n q K c k u hc hqp hn hcen
    intro i hi
    rw [fillv_lt _ _ _ _ hi]
    unfold hybVal
    split_ifs
    · have : (0:ℝ)≤β i := Nat.cast_nonneg _
      linarith
    · exact one_le_pow₀ (by norm_num)

theorem centre_before_eq (q e P t R : ℕ→ℕ) (c k : ℕ) (hc : k≤c) :
    Ex (hybLaw q e R (aq q (deltaS P t)) (fun i=>decide (i=c))) (hybB e R (fun i=>decide (i=c)))
      (hybVal (fun i=>decide (i=c))) k (fun v=>phi (P k) (t k) (centreEnv c k v)) (fun _=>1) =
        ordCost q P t R (if k<c then 1 else 4) k := by
  unfold ordCost
  have hfun : (fun v=>phi (P k) (t k) (centreEnv c k v)) =
      (fun v=>phi (P k) (t k) ((if k<c then 1 else 4)*∏ i∈range k,v i)) := by
    funext v
    by_cases hlt : k<c
    · simp [centreEnv,hlt]
    · have he : k=c := by omega
      simp [centreEnv,hlt,he]
  rw [hfun]
  apply Ex_congr_below
  · intro i hi; funext b; simp [hybLaw,lawY,show i≠c by omega]
  · intro i hi; simp [hybB,show i≠c by omega]
  · intro i hi; funext b; simp [hybVal,show i≠c by omega]

theorem ordCost_partial (q P t R : ℕ→ℕ) (k : ℕ) (h : ℝ) (hh : 0≤h)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i)
    (hR1 : ∀ i,q i=P i→R i=1) (N M : ℕ) (hN : ∑ i∈range k,R i<N) (hM : N≤M) :
    ordCost q P t R h k ≤ ∑ j∈range M,iterConv (fullLaw q P t) k j*phi (P k) (t k) (h*2^j) +
      surv (iterConv (fullLaw q P t) k) M * phi (P k) (t k) (h*2^N) := by
  unfold ordCost
  exact Ex_trunc_le q P t R k (fun i _=>hp i) (fun i _=>ht i) (fun i _=>hq i)
    (fun i _=>hR1 i) _ (fun x y _ hxy=>phi_mono _ _ (den_pos _ _ (hp k) (ht k))
      (mul_le_mul_of_nonneg_left hxy hh)) (fun x _=>phi_nonneg _ _ (den_pos _ _ (hp k) (ht k)) _)
    N hN M hM

end NDCS.ListInst

