/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
All-stage saturated bridge, with the exact binary deduction retained.
-/
import NDCS.SatInstRows
import NDCS.SatInstExcl

namespace NDCS
namespace SatInst

open Finset Slice GridCase GridBridge GridCert CertStep GridRun GridSat

noncomputable def fullStage (q P t R : ℕ → ℕ) (k : ℕ) (c : ℝ) : ℝ :=
  Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
    (fun v => phi (P k) (t k) (c * ∏ i ∈ range k, v i)) (fun _ => 1)

noncomputable def dedStage (q P t : ℕ → ℕ) (Q : ℕ → Bool) (m k : ℕ) : ℝ :=
  if Q (q k) then 0 else
    pexp (cmin (t k) m) (satList q (deltaS P t) (fun i => Q (q i)) k) /
      (2 * (P k : ℝ) - t k)

theorem satStage_eq (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)]
    [∀ i, Nonempty (Rc i)] (r1 : ℕ) (hr : Fintype.card (Rc 0) = r1 + 1)
    (q P t R : ℕ → ℕ) (Q : ℕ → Bool) (m k : ℕ) :
    Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) 1
      (fun U => Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
          (fun v => phi (P k) (t k) ((1 + (m : ℝ) * U 0) * ∏ i ∈ range k, v i)) (fun _ => 1) -
        pexp (fun i j => U 0 * (if Q (q k) then 0 else
          cmin (t k) m i j / (2 * (P k : ℝ) - t k)))
          (satList q (deltaS P t) (fun i => Q (q i)) k)) (fun _ => 0) =
    ((r1 : ℝ) * fullStage q P t R k 1 + fullStage q P t R k (1 + m) -
      dedStage q P t Q m k) / (r1 + 1) := by
  change Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) 1
      (fun U => (fun z : ℝ => fullStage q P t R k (1+(m:ℝ)*z) -
        pexp (fun i j => z * (if Q (q k) then 0 else
          cmin (t k) m i j / (2 * (P k : ℝ) - t k)))
          (satList q (deltaS P t) (fun i => Q (q i)) k)) (U 0)) (fun _ => 0) = _
  rw [core_one_avg Rc r1 hr (fun z : ℝ => fullStage q P t R k (1+(m:ℝ)*z) -
        pexp (fun i j => z * (if Q (q k) then 0 else
          cmin (t k) m i j / (2 * (P k : ℝ) - t k)))
          (satList q (deltaS P t) (fun i => Q (q i)) k))]
  simp only [mul_zero, add_zero, pexp_zero, sub_zero, mul_one, one_mul]
  by_cases hQ : Q (q k) = true
  · simp [dedStage, hQ, pexp_zero]
  · simp [dedStage, hQ, pexp_div, pexp_zero]
    try ring

theorem fullStage_le (q P t R : ℕ → ℕ) (k K : ℕ) (hk : k < K)
    (hP : ∀ i, 0 < P i) (ht : ∀ i, t i ≤ P i) (hq : ∀ i, 2 ≤ q i)
    (hR : ∀ i < K, q i = P i → R i = 1) (c : ℝ) (hc : 0 ≤ c) (N M : ℕ)
    (hN : N = Ntot R K 0) (hM : N ≤ M) :
    fullStage q P t R k c ≤
      ∑ j ∈ range M, iterConv (fullLaw q P t) k j * phi (P k) (t k) (c * 2 ^ j) +
        surv (iterConv (fullLaw q P t) k) M * phi (P k) (t k) (c * 2 ^ N) := by
  have hp : (0 : ℝ) < P k := by exact_mod_cast hP k
  have ht' : (t k : ℝ) ≤ P k := by exact_mod_cast ht k
  have hd : (0 : ℝ) < 2 * (P k : ℝ) - t k := by linarith
  exact Ex_trunc_le q P t R k (fun i _ => hP i) (fun i _ => ht i) (fun i _ => hq i)
    (fun i hi => hR i (by omega)) (fun x => phi (P k) (t k) (c*x))
    (fun x y _ hxy => phi_mono _ _ hd (mul_le_mul_of_nonneg_left hxy hc))
    (fun x _ => phi_nonneg _ _ hd _) N (hN ▸ sum_range_lt_Ntot R K 0 k hk.le) M hM

theorem sat_bridge (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)]
    [∀ i, Nonempty (Rc i)] (r1 : ℕ) (hr : Fintype.card (Rc 0) = r1 + 1)
    (skip T qs : List ℕ) (k₀ m : ℕ) (q P t R : ℕ → ℕ) (Q : ℕ → Bool) (K : ℕ)
    (hK : K = (stagesOf skip T qs k₀).length)
    (hq : ∀ k < K, q k = sq (stagesOf skip T qs k₀) k)
    (hP : ∀ k < K, P k = stageP (q k))
    (ht : ∀ k < K, t k = stt (stagesOf skip T qs k₀) k)
    (hPpos : ∀ k, 0 < P k) (htle : ∀ k, t k ≤ P k) (hq2 : ∀ k, 2 ≤ q k)
    (hR1 : ∀ k < K, q k = P k → R k = 1)
    (core B : ℝ) (M₀ : ℕ)
    (hc : 1 ≤ core + ∑ k ∈ range K,
      Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) 1
      (fun U => Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
          (fun v => phi (P k) (t k) ((1 + (m : ℝ) * U 0) * ∏ i ∈ range k, v i)) (fun _ => 1) -
        pexp (fun i j => U 0 * (if Q (q k) then 0 else
          cmin (t k) m i j / (2 * (P k : ℝ) - t k)))
          (satList q (deltaS P t) (fun i => Q (q i)) k)) (fun _ => 0))
    (hB : ∀ M ≥ M₀, (satFull skip T r1 m (range M) qs k₀ delta0 -
      qDed skip T m Q qs k₀ []) / ((r1 : ℝ) + 1) ≤ B) :
    1 ≤ core + B := by
  let N := Ntot R K 0
  let den : ℝ := (r1 : ℝ) + 1
  have hden : 0 < den := by dsimp [den]; positivity
  let e_ : ℕ → ℝ := fun k => ((r1 : ℝ) * phi (P k) (t k) (2 ^ N) +
    phi (P k) (t k) ((1 + (m : ℝ)) * 2 ^ N)) / den
  have he : ∀ k, 0 ≤ e_ k := by
    intro k; dsimp [e_]
    have hp : (0 : ℝ) < P k := by exact_mod_cast hPpos k
    have ht' : (t k : ℝ) ≤ P k := by exact_mod_cast htle k
    have hd : (0 : ℝ) < 2 * (P k : ℝ) - t k := by linarith
    exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (phi_nonneg _ _ hd _))
      (phi_nonneg _ _ hd _)) hden.le
  have hc' : 1 ≤ core + ∑ k ∈ range K, ((r1 : ℝ) * fullStage q P t R k 1 +
      fullStage q P t R k (1+m) - dedStage q P t Q m k) / den := by
    simpa only [satStage_eq Rc r1 hr, den] using hc
  have hX : ∀ M ≥ max M₀ N, 1 - core ≤ B +
      (∑ k ∈ range K, surv (iterConv (fullLaw q P t) k) M * e_ k) * 1 := by
    intro M hM
    have hbound := hB M (le_trans (le_max_left _ _) hM)
    rw [satFull_eq_sum skip T qs k₀ r1 m (range M) q P t K hK hq hP ht htle,
      qDed_eq_sum skip T qs k₀ m q P t Q K hK hq hP ht hPpos htle, ← sum_sub_distrib, sum_div] at hbound
    have hs : ∑ k ∈ range K, ((r1 : ℝ) * fullStage q P t R k 1 +
        fullStage q P t R k (1+m) - dedStage q P t Q m k) / den ≤
        ∑ k ∈ range K, ((((r1 : ℝ) * (∑ j ∈ range M, iterConv (fullLaw q P t) k j *
          phi (P k) (t k) (2^j)) + ∑ j ∈ range M, iterConv (fullLaw q P t) k j *
          phi (P k) (t k) ((1+(m:ℝ))*2^j)) - dedStage q P t Q m k) / den +
          surv (iterConv (fullLaw q P t) k) M * e_ k) := by
      -- Distribute the truncation error stage by stage.
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      have h0 := fullStage_le q P t R k K hk' hPpos htle hq2 hR1 1 zero_le_one N M rfl
        (le_trans (le_max_right _ _) hM)
      have h1 := fullStage_le q P t R k K hk' hPpos htle hq2 hR1 (1+m) (by positivity) N M rfl
        (le_trans (le_max_right _ _) hM)
      simp only [one_mul] at h0
      dsimp [e_]
      rw [mul_div_assoc', ← add_div]
      apply div_le_div_of_nonneg_right _ hden.le
      have hh := mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg r1 : (0:ℝ) ≤ r1)
      linarith only [hh,h1]
    rw [sum_add_distrib] at hs
    change _ ≤ ∑ k ∈ range K, _ / den + _ at hs
    have hb : ∑ k ∈ range K, (((r1 : ℝ) * (∑ j ∈ range M, iterConv (fullLaw q P t) k j *
          phi (P k) (t k) (2^j)) + ∑ j ∈ range M, iterConv (fullLaw q P t) k j *
          phi (P k) (t k) ((1+(m:ℝ))*2^j)) - dedStage q P t Q m k) / den ≤ B := by
      simpa only [den, dedStage] using hbound
    linarith only [hc', hs, hb]
  have hh := le_of_vanish _ B 1 _ zero_le_one
    (vanish_sum K (fun k M => surv (iterConv (fullLaw q P t) k) M) e_ he
      (fun k _ => vanish_fullLaw q P t k (fun i _ => hPpos i) (fun i _ => htle i)
        (fun i _ => hq2 i))) (max M₀ N) hX
  linarith

end SatInst
end NDCS



