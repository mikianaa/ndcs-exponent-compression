import NDCS.ListStageBridge
import NDCS.ListEps
import NDCS.GridBridgeSplit
import NDCS.InstTwoStages

namespace NDCS.ListInst
open Finset GridCase GridBridge GridRun GridCert CertStep ListProg ListProg.Run ListMath ContRun
set_option maxHeartbeats 3000000
set_option autoImplicit false

theorem den_pos (P t : ℕ) (hp : 1≤P) (ht : t≤P) : (0:ℝ)<2*P-t := by
  have hp' : (1:ℝ)≤P := by exact_mod_cast hp
  have ht' : (t:ℝ)≤P := by exact_mod_cast ht
  linarith

def onlyRow : List CRow := [⟨1,4,0,[]⟩]

/-- Uncapped stage cost, with an optional lower cutoff on the sum of exponents. -/
noncomputable def unifPay (P t : ℕ) (L : ℕ) (x : ℝ) : ℝ :=
  if (2 : ℝ)^L ≤ x then phi P t (4*x) else 0

theorem unifPay_nonneg (P t L : ℕ) (ht : t≤P) (hp : 1≤P) (x : ℝ) :
    0 ≤ unifPay P t L x := by
  classical
  unfold unifPay
  split_ifs
  · apply phi_nonneg; exact den_pos P t hp ht
  · exact le_rfl

theorem unifPay_mono (P t L : ℕ) (ht : t≤P) (hp : 1≤P) (x y : ℝ) (hxy : x≤y) :
    unifPay P t L x ≤ unifPay P t L y := by
  classical
  by_cases h : (2:ℝ)^L≤x
  · rw [unifPay,if_pos h,unifPay,if_pos (h.trans hxy)]
    apply phi_mono _ _ (by exact den_pos P t hp ht)
    linarith
  · rw [unifPay,if_neg h]
    exact unifPay_nonneg P t L ht hp y

theorem unifPay_pow (P t L j : ℕ) (ht : t≤P) :
    unifPay P t L ((2:ℝ)^j) = if L ≤ j then rowPhi t (2*P-t) 0 4 j else 0 := by
  classical
  have hle : (2:ℝ)^L≤2^j ↔ L≤j := pow_le_pow_iff_right₀ (by norm_num)
  unfold unifPay
  rw [if_congr hle]
  · rw [rowPhi_zero _ _ _ _ (by omega)]; norm_num
  · rfl

noncomputable def unifStage (q P t R : ℕ→ℕ) (L k : ℕ) : ℝ :=
  Ex (lawY q P t R) (fun i=>R i+1) (fun _ y=>(2:ℝ)^y) k
    (fun v=>unifPay (P k) (t k) L (∏ i∈range k,v i)) (fun _=>1)

theorem unif_sum_bound (q P t R : ℕ→ℕ) (S : Finset ℕ) (L : ℕ)
    (hP : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) (hq : ∀ i,2≤q i)
    (hR1 : ∀ i,q i=P i→R i=1)
    (B : ℝ) (M₀ : ℕ)
    (hB : ∀ M≥M₀, ∑ k∈S, ∑ j∈range M,
      iterConv (fullLaw q P t) k j * unifPay (P k) (t k) L ((2:ℝ)^j) ≤ B) :
    ∑ k∈S, unifStage q P t R L k ≤ B := by
  classical
  let N := S.sup (fun k=>∑ i∈range k,R i)+1
  let e := fun k=>unifPay (P k) (t k) L ((2:ℝ)^N)
  let f := fun M=>∑ k∈S, surv (iterConv (fullLaw q P t) k) M * e k
  have hvan : Vanish f := by
    have hv : ∀ k, Vanish (fun M=>surv (iterConv (fullLaw q P t) k) M * e k) := fun k=>
      vanish_mul _ _ (unifPay_nonneg _ _ _ (ht k) (hP k) _) (vanish_fullLaw q P t k
        (fun i _=>hP i) (fun i _=>ht i) (fun i _=>hq i))
    have hgen : ∀ U : Finset ℕ, Vanish (fun M=>∑ k∈U, surv (iterConv (fullLaw q P t) k) M * e k) := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro ε hε; exact ⟨0,by simpa using hε.le⟩
      | @insert a s ha ih =>
        simp only [sum_insert ha]
        exact vanish_add _ _ (hv a) ih
    exact hgen S
  refine le_of_vanish _ B 1 f (by norm_num) hvan (max M₀ N) ?_
  intro M hM
  have hh := hB M (le_trans (le_max_left _ _) hM)
  have hs : ∑ k∈S, unifStage q P t R L k ≤
       ∑ k∈S, (∑ j∈range M, iterConv (fullLaw q P t) k j *
        unifPay (P k) (t k) L ((2:ℝ)^j)) + f M := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    have hN : ∑ i∈range k,R i < N := by
      have hh := Finset.le_sup (f:=fun k=>∑ i∈range k,R i) hk
      change (∑ i∈range k,R i) ≤ S.sup (fun k=>∑ i∈range k,R i) at hh
      change (∑ i∈range k,R i) < S.sup (fun k=>∑ i∈range k,R i)+1
      omega
    exact Ex_trunc_le q P t R k (fun i _=>hP i) (fun i _=>ht i) (fun i _=>hq i)
      (fun i _=>hR1 i) _ (fun x y _ h=>unifPay_mono _ _ _ (ht k) (hP k) _ _ h)
      (fun x _=>unifPay_nonneg _ _ _ (ht k) (hP k) _) N hN M (le_trans (le_max_right _ _) hM)
  linarith

theorem listPoly_le_four (w : Finset ℕ→ℕ) (k : ℕ) (v : ℕ→ℝ) (hw : ∀ S⊆range k,w S≤4)
    (hv : ∀ i<k,1≤v i) : listPoly w (range k) v ≤ 4 * ∏ i∈range k,v i := by
  unfold listPoly
  have hprod : (∏ i∈range k, (1+(v i-1))) = ∏ i∈range k,v i := by
    apply prod_congr rfl
    intro i hi; ring
  rw [← hprod,prod_one_add,mul_sum]
  apply sum_le_sum
  intro S hS
  have hs := mem_powerset.1 hS
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw S hs)
    (prod_nonneg fun i hi=> sub_nonneg.2 (hv i (mem_range.1 (hs hi))))

theorem listStage_le_unif (q P t R : ℕ→ℕ) (k : ℕ) (w : Finset ℕ→ℕ)
    (hw : ∀ S⊆range k,w S≤4) (hP : ∀ i,1≤P i) (ht : ∀ i,t i≤P i)
    (hq : ∀ i,2≤q i) :
    CaseInst.listStageCost q P t R w k ≤ unifStage q P t R 0 k := by
  unfold CaseInst.listStageCost unifStage
  apply Ex_mono_pt
  · intro i b hb
    have h := lawT_lawY_nonneg q P t R i (hP i) (ht i) (hq i) b
    have hbr : b≤R i := by have := mem_range.1 hb; omega
    simpa [lawT,hbr] using h
  · intro β hβ
    have hv : ∀ i<k, 1≤fillv (fun _ y=>(2:ℝ)^y) β k (fun _=>1) i := by
      intro i hi; rw [fillv_lt _ _ _ _ hi]; exact one_le_pow₀ (by norm_num)
    have h := listPoly_le_four w k _ hw hv
    have hp : 1≤∏ i∈range k,fillv (fun _ y=>(2:ℝ)^y) β k (fun _=>1) i :=
      by
        calc
          1 = ∏ _i∈range k,(1:ℝ) := by simp
          _ ≤ _ := Finset.prod_le_prod (fun _ _=>by norm_num) (fun i hi=>hv i (mem_range.1 hi))
    rw [unifPay, pow_zero,if_pos hp]
    exact phi_mono _ _ (den_pos _ _ (hP k) (ht k)) h

end NDCS.ListInst

