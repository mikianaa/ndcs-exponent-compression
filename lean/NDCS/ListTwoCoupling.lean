import NDCS.ListTwoCriterion

namespace NDCS.ListInst
open Finset GridCase GridBridge CaseInst Slice Mixed
set_option maxHeartbeats 3000000

noncomputable def threePay (P t : ℕ) (x : ℝ) (b : ℕ) : ℝ :=
  if b=0 then phi P t x else phi P t (3*2^(b-1)*x)

theorem threePay_nonneg (P t : ℕ) (hd : 0<(2:ℝ)*P-t) (x : ℝ) (b : ℕ) : 0≤threePay P t x b := by
  unfold threePay
  split_ifs <;> exact phi_nonneg _ _ hd _

theorem threePay_mono (P t : ℕ) (hd : 0<(2:ℝ)*P-t) (x : ℝ) (hx : 0≤x) :
    Monotone (threePay P t x) := by
  intro a b hab
  unfold threePay
  split_ifs with ha hb
  · exact le_rfl
  · apply phi_mono _ _ hd
    have hpow : (1:ℝ)≤2^(b-1) := one_le_pow₀ (by norm_num)
    nlinarith
  · omega
  · apply phi_mono _ _ hd
    have hpow : (2:ℝ)^(a-1)≤2^(b-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith

theorem threePay_point (P t : ℕ) (hd : 0<(2:ℝ)*P-t) (x : ℝ) (hx : 0≤x) (b : ℕ) :
    phi P t ((1+2*(b:ℝ))*x) ≤ threePay P t x b := by
  unfold threePay
  by_cases h : b=0
  · simp [h]
  · rw [if_neg h]
    apply phi_mono _ _ hd
    exact mul_le_mul_of_nonneg_right (coupling_three b (b-1) (by omega)) hx

theorem three_axis_bound (p e P t : ℕ) (a x : ℝ) (hp : 17≤p) (ha : a≤1/14) (ha0 : 0≤a)
    (hd : 0<(2:ℝ)*P-t) (hx : 0≤x) (M : ℕ) (hM : e+1≤M) :
    ∑ b∈range (e+1),(tailU a p e b-tailU a p e (b+1))*phi P t ((1+2*(b:ℝ))*x) ≤
      ∑ b∈range M,centreMass (1/14) b*threePay P t x b +
        surv (centreMass (1/14)) M*threePay P t x (e+1) := by
  have ha1 : a≤1 := by linarith
  have hanti := tailU_antitone a ha0 ha1 p e (by omega)
  refine (sum_le_sum fun b _=>mul_le_mul_of_nonneg_left (threePay_point P t hd x hx b)
    (sub_nonneg.2 (hanti (Nat.le_succ b)))).trans ?_
  apply expect_le _ _ _ (centreMass_nonneg _ (by norm_num) (by norm_num)) (centreMass_dom p e a hp ha ha0)
    (threePay_mono _ _ hd x hx) (threePay_nonneg _ _ hd x) _ ?_ _ hM
  rw [surv_tailU_diff,tailU_top]

theorem three_mix_eq (P t : ℕ) (x : ℝ) (M : ℕ) :
    ∑ b∈range (M+1),centreMass (1/14) b*threePay P t x b =
        13/14*phi P t x+1/14*∑ j∈range M,geom j*phi P t (3*2^j*x) := by
  rw [sum_range_succ',mul_sum]
  simp only [centreMass,threePay,Nat.succ_ne_zero,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,Nat.sub_self]
  norm_num
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j _; ring

end NDCS.ListInst

