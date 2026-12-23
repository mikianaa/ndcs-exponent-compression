import NDCS.ListCentreEx

namespace NDCS.ListInst
open Finset GridCase GridBridge Slice CaseInst Mixed
set_option maxHeartbeats 3000000

noncomputable def ordCost (q P t R : ℕ→ℕ) (h : ℝ) (k : ℕ) : ℝ :=
  Ex (lawY q P t R) (fun i=>R i+1) (fun _ y=>(2:ℝ)^y) k
    (fun v=>phi (P k) (t k) (h*∏ i∈range k,v i)) (fun _=>1)

theorem centre_mix_eq (P t : ℕ) (x : ℝ) (M : ℕ) :
    ∑ b∈range (M+1),centreMass (1/14) b*centrePay P t x b =
        13/14*phi P t x+1/14*∑ j∈range M,geom j*phi P t (5*2^j*x) := by
  rw [sum_range_succ',mul_sum]
  simp only [centreMass,centrePay,Nat.succ_ne_zero,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,Nat.sub_self]
  norm_num
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j _; ring

theorem centre_after_bound (q e P t R : ℕ→ℕ) (c k : ℕ) (hc : c<k)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i)
    (hq17 : 17≤q c) (ha : aq q (deltaS P t) c≤1/14)
    (M : ℕ) (hM : e c≤M) :
    Ex (hybLaw q e R (aq q (deltaS P t)) (fun i=>decide (i=c))) (hybB e R (fun i=>decide (i=c)))
      (hybVal (fun i=>decide (i=c))) k (fun v=>phi (P k) (t k) (centreEnv c k v)) (fun _=>1) ≤
      13/14*ordCost q P t R 1 k+
        1/14*∑ j∈range M, geom j*ordCost q P t R (5*2^j) k+
        surv (centreMass (1/14)) (M+1)*ordCost q P t R (5*2^(e c)) k := by
  refine (centre_hybrid_ex_le q e P t R c k hc hq hp ht).trans ?_
  let π := lawY q P t R
  let B := fun i=>R i+1
  let val := fun (_ : ℕ) (y : ℕ)=>(2:ℝ)^y
  let F := fun v : ℕ→ℝ=>13/14*phi (P k) (t k) (∏ i∈range k,v i)+
    1/14*∑ j∈range M,geom j*phi (P k) (t k) (5*2^j*∏ i∈range k,v i)+
    surv (centreMass (1/14)) (M+1)*phi (P k) (t k) (5*2^(e c)*∏ i∈range k,v i)
  refine (Ex_mono_pt π B val (fun i b hb=>by
    have hh := lawT_lawY_nonneg q P t R i (hp i) (ht i) (hq i) b
    have hb' : b≤R i := by have h := mem_range.1 hb; change b<R i+1 at h; omega
    simpa [π,lawT,hb'] using hh)
    k _ F _ (fun β hβ=>?_)).trans (le_of_eq ?_)
  · let v := fillv val β k (fun _=>1)
    have hv : 0≤∏ i∈range k,v i := by
      apply prod_nonneg; intro i hi; unfold v; rw [fillv_lt _ _ _ _ (mem_range.1 hi)]; positivity
    have h := centre_axis_bound (q c) (e c) (P k) (t k) (aq q (deltaS P t) c) (∏ i∈range k,v i)
      hq17 ha (aq_bound q P t c (hq c) (hp c) (ht c)).1 (den_pos _ _ (hp k) (ht k)) hv (M+1) (by omega)
    rw [centre_mix_eq] at h
    simp only [centrePay,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] at h
    exact h
  · unfold F
    rw [Ex_add,Ex_add,Ex_smul,Ex_smul,Ex_smul,Ex_sum]
    simp only [ordCost,one_mul]
    rfl

end NDCS.ListInst

