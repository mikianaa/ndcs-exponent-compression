import NDCS.ListTwoSplit

namespace NDCS.ListInst
open Finset GridCase GridBridge Slice CaseInst Mixed
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

theorem oneThree_hybrid_ex_le (q e P t R : ℕ→ℕ) (c k : ℕ) (h : ℝ) (hh : 0≤h) (hc : c<k)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) :
    oneThreeCost q e P t R c h k ≤
    Ex (lawY q P t R) (fun i=>R i+1) (fun _ y=>(2:ℝ)^y) k
      (fun v=>∑ b∈range (e c+1),
        (tailU (aq q (deltaS P t) c) (q c) (e c) b-tailU (aq q (deltaS P t) c) (q c) (e c) (b+1))*
        phi (P k) (t k) (h*(1+2*(b:ℝ))*∏ i∈range k,v i)) (fun _=>1) := by
  let keep := fun i : ℕ=>decide (i=c)
  let a := aq q (deltaS P t)
  let π := hybLaw q e R a keep
  let B := hybB e R keep
  let val := hybVal keep
  let π' := lawY q P t R
  let B' := fun i=>R i+1
  let val' := fun (_ : ℕ) (y : ℕ)=>(2:ℝ)^y
  let X := fun b=>tailU (a c) (q c) (e c) b-tailU (a c) (q c) (e c) (b+1)
  unfold oneThreeCost
  change Ex π B val k _ _ ≤ Ex π' B' val' k (fun v=>∑ b∈range (e c+1),X b*_) _
  rw [Ex_split_coord π B val c k hc]
  have hB : B c=e c+1 := by simp [B,hybB,keep]
  have hπ : π c=X := by funext b; simp [π,hybLaw,keep,lawX,X]
  have hval : ∀ b,val c b=1+(b:ℝ) := by intro b; simp [val,hybVal,keep]
  rw [hB,hπ,Ex_sum]
  apply sum_le_sum
  intro b hb
  have hX : 0≤X b := by
    have h := aq_bound q P t c (hq c) (hp c) (ht c)
    exact sub_nonneg.2 ((tailU_antitone _ h.1 h.2 _ _ (by have := hq c; omega)) (Nat.le_succ b))
  apply mul_le_mul_of_nonneg_left _ hX
  rw [Ex_fix_congr π B val c k _ hc]
  have hfun : (fun v=>phi (P k) (t k) (h*∏ i∈range k,(if i=c then 1+2*(Function.update v c (val c b) i-1) else Function.update v c (val c b) i)))=
      (fun v=>phi (P k) (t k) (h*(1+2*(b:ℝ))*∏ i∈(range k).erase c,v i)) := by
    funext v
    congr 1
    have he := mul_prod_erase (range k) (fun i=>if i=c then 1+2*(Function.update v c (val c b) i-1) else Function.update v c (val c b) i) (mem_range.2 hc)
    rw [← he]
    simp only [if_true,Function.update_self]
    have hprod : ∏ i∈(range k).erase c,(if i=c then 1+2*(Function.update v c (val c b) i-1) else Function.update v c (val c b) i)=
      ∏ i∈(range k).erase c,v i := by
      apply prod_congr rfl
      intro i hi
      simp [ne_of_mem_erase hi,Function.update_of_ne (ne_of_mem_erase hi)]
    rw [hprod,hval]
    ring
  rw [hfun,centre_keep_omit_eq q e P t R c k]
  have hsum : ∑ b∈range (B' c),π' c b=1 := by
    unfold π' B' lawY
    exact piY_sum _ _ _
  rw [Ex_omit_erase_eq (lawY q P t R) (fun i=>R i+1) (fun _ y=>(2:ℝ)^y) c k hc hsum
    (fun x=>phi (P k) (t k) (h*(1+2*(b:ℝ))*x)) (fun _=>1)]
  apply Ex_mono_pt
  · intro i y hy
    have h := lawT_lawY_nonneg q P t R i (hp i) (ht i) (hq i) y
    simpa [π',lawT,show y≤R i by have := mem_range.1 hy; omega] using h
  · intro β hβ
    apply phi_mono _ _ (den_pos _ _ (hp k) (ht k))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he := mul_prod_erase (range k) (fillv val' β k (fun _=>1)) (mem_range.2 hc)
    rw [← he]
    have hc1 : 1≤fillv val' β k (fun _=>1) c := by rw [fillv_lt _ _ _ _ hc]; exact one_le_pow₀ (by norm_num)
    have h0 : 0≤∏ i∈(range k).erase c,fillv val' β k (fun _=>1) i := by
      apply prod_nonneg; intro i hi
      rw [fillv_lt _ _ _ _ (mem_range.1 (mem_of_mem_erase hi))]; positivity
    nlinarith


theorem oneThree_after_bound (q e P t R : ℕ→ℕ) (c k : ℕ) (h : ℝ) (hh : 0≤h) (hc : c<k)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i)
    (hq17 : 17≤q c) (ha : aq q (deltaS P t) c≤1/14)
    (M : ℕ) (hM : e c≤M) :
    oneThreeCost q e P t R c h k ≤
      13/14*ordCost q P t R h k+
        1/14*∑ j∈range M, geom j*ordCost q P t R (h*(3*2^j)) k+
        surv (centreMass (1/14)) (M+1)*ordCost q P t R (h*(3*2^(e c))) k := by
  refine (oneThree_hybrid_ex_le q e P t R c k h hh hc hq hp ht).trans ?_
  let π := lawY q P t R
  let B := fun i=>R i+1
  let val := fun (_ : ℕ) (y : ℕ)=>(2:ℝ)^y
  let F := fun v : ℕ→ℝ=>13/14*phi (P k) (t k) (h*∏ i∈range k,v i)+
    1/14*∑ j∈range M,geom j*phi (P k) (t k) (h*(3*2^j)*∏ i∈range k,v i)+
    surv (centreMass (1/14)) (M+1)*phi (P k) (t k) (h*(3*2^(e c))*∏ i∈range k,v i)
  refine (Ex_mono_pt π B val (fun i b hb=>by
    have hh := lawT_lawY_nonneg q P t R i (hp i) (ht i) (hq i) b
    have hb' : b≤R i := by have h := mem_range.1 hb; change b<R i+1 at h; omega
    simpa [π,lawT,hb'] using hh)
    k _ F _ (fun β hβ=>?_)).trans (le_of_eq ?_)
  · let v := fillv val β k (fun _=>1)
    have hv : 0≤∏ i∈range k,v i := by
      apply prod_nonneg; intro i hi; unfold v; rw [fillv_lt _ _ _ _ (mem_range.1 hi)]; positivity
    have haxis := three_axis_bound (q c) (e c) (P k) (t k) (aq q (deltaS P t) c) (h*∏ i∈range k,v i)
      hq17 ha (aq_bound q P t c (hq c) (hp c) (ht c)).1 (den_pos _ _ (hp k) (ht k)) (mul_nonneg hh hv) (M+1) (by omega)
    rw [three_mix_eq] at haxis
    simp only [threePay,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] at haxis
    simpa only [F,v,mul_assoc,mul_left_comm,mul_comm] using haxis
  · unfold F
    rw [Ex_add,Ex_add,Ex_smul,Ex_smul,Ex_smul,Ex_sum]
    simp only [ordCost,one_mul]
    rfl


end NDCS.ListInst

