import NDCS.ListCentrePoly

namespace NDCS.ListInst
open Finset GridCase GridBridge Slice Mixed
set_option maxHeartbeats 3000000

/-- Telescoping the original alignment law. -/
theorem surv_tailU_diff (a : ℝ) (q e : ℕ) :
    ∀ j, surv (fun b=>tailU a q e b-tailU a q e (b+1)) j = tailU a q e j
  | 0 => by rw [surv_zero,tailU_zero]
  | j+1 => by rw [surv_succ,surv_tailU_diff a q e j]; ring

/-- Geometric mixture: mass at zero is 1-a, otherwise a times the geometric law. -/
noncomputable def centreMass (a : ℝ) (b : ℕ) : ℝ :=
  if b=0 then 1-a else a*geom (b-1)

theorem centreMass_nonneg (a : ℝ) (ha : 0≤a) (ha1 : a≤1) (b : ℕ) : 0≤centreMass a b := by
  unfold centreMass
  split_ifs
  · linarith
  · exact mul_nonneg ha (geom_nonneg _)

theorem centreMass_surv (a : ℝ) : ∀ j, surv (centreMass a) j =
    if j=0 then 1 else a/(17:ℝ)^(j-1)
  | 0 => by simp [surv_zero]
  | 1 => by rw [surv_succ,surv_zero]; simp [centreMass]
  | j+2 => by
    rw [surv_succ,centreMass_surv a (j+1)]
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,centreMass]
    unfold geom
    rw [show j+2-1=j+1 by omega,pow_succ,one_div_pow]
    ring

theorem centreMass_dom (p e : ℕ) (a : ℝ) (hp : 17≤p) (ha : a≤1/14) (ha0 : 0≤a) :
    ∀ j, surv (fun b=>tailU a p e b-tailU a p e (b+1)) j ≤ surv (centreMass (1/14)) j := by
  intro j
  rw [surv_tailU_diff,centreMass_surv]
  unfold tailU
  split_ifs with hj hje
  · exact le_rfl
  · have hpR : (17:ℝ)≤p := by exact_mod_cast hp
    refine (div_le_div_of_nonneg_right ha (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hpR _)
  · positivity

noncomputable def centrePay (P t : ℕ) (x : ℝ) (b : ℕ) : ℝ :=
  if b=0 then phi P t x else phi P t (5*2^(b-1)*x)

theorem centrePay_nonneg (P t : ℕ) (hd : 0<(2:ℝ)*P-t) (x : ℝ) (b : ℕ) : 0≤centrePay P t x b := by
  unfold centrePay
  split_ifs <;> exact phi_nonneg _ _ hd _

theorem centrePay_mono (P t : ℕ) (hd : 0<(2:ℝ)*P-t) (x : ℝ) (hx : 0≤x) :
    Monotone (centrePay P t x) := by
  intro a b hab
  unfold centrePay
  split_ifs with ha hb
  · exact le_rfl
  · apply phi_mono _ _ hd
    have hpow : (1:ℝ)≤2^(b-1) := one_le_pow₀ (by norm_num)
    nlinarith
  · omega
  · apply phi_mono _ _ hd
    have hpow : (2:ℝ)^(a-1)≤2^(b-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith

theorem centrePay_point (P t : ℕ) (hd : 0<(2:ℝ)*P-t) (x : ℝ) (hx : 0≤x) (b : ℕ) :
    phi P t ((1+4*(b:ℝ))*x) ≤ centrePay P t x b := by
  unfold centrePay
  by_cases h : b=0
  · simp [h]
  · rw [if_neg h]
    apply phi_mono _ _ hd
    exact mul_le_mul_of_nonneg_right (coupling_five b (b-1) (by omega)) hx

/-- Replace the original aligned exponent at a large centre by the geometric mixture.
The error term is zero in the limit of the finite mixture range. -/
theorem centre_axis_bound (p e P t : ℕ) (a x : ℝ) (hp : 17≤p) (ha : a≤1/14) (ha0 : 0≤a)
    (hd : 0<(2:ℝ)*P-t) (hx : 0≤x) (M : ℕ) (hM : e+1≤M) :
    ∑ b∈range (e+1),(tailU a p e b-tailU a p e (b+1))*phi P t ((1+4*(b:ℝ))*x) ≤
      ∑ b∈range M,centreMass (1/14) b*centrePay P t x b +
        surv (centreMass (1/14)) M*centrePay P t x (e+1) := by
  have ha1 : a≤1 := by linarith
  have hanti := tailU_antitone a ha0 ha1 p e (by omega)
  refine (sum_le_sum fun b _=>mul_le_mul_of_nonneg_left (centrePay_point P t hd x hx b)
    (sub_nonneg.2 (hanti (Nat.le_succ b)))).trans ?_
  apply expect_le _ _ _ (centreMass_nonneg _ (by norm_num) (by norm_num)) (centreMass_dom p e a hp ha ha0)
    (centrePay_mono _ _ hd x hx) (centrePay_nonneg _ _ hd x) _ ?_ _ hM
  rw [surv_tailU_diff,tailU_top]

end NDCS.ListInst

