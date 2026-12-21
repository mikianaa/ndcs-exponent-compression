/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Glue for the grid cases (Section 5 and 8): from `E_Y` to the masses of `J'`

`NDCS/GridCase.lean` states the stage cost as an expectation `E_Y φ_q(H ∏_{i<k} 2^{Y_i})` over
independent variables `Y_i` (law `piY`, truncated at `R_i`). The certificate (`NDCS/GridCert.lean`,
Section 8 of the paper) works with the masses of `J' = ∑_{i<k} Y_i`, obtained by iterated convolution
`CertStep.conv` of the laws `CertStep.lawPt` (untruncated `ptY`, or the binary law when `q = P`). This
file connects the two.

* `massY π R k`: the law of `J' = ∑_{i<k} Y_i` for independent `Y_i` with point masses `π i y`,
  `y ≤ R_i`, by iterated convolution from `GridCert.delta0`.
* `Ex_pow_mass`: **the expectation as a sum over the masses.** For every `G` and every
  `N > ∑_{i<k} R_i`, `E G(∏_{i<k} 2^{Y_i}) = ∑_{j<N} Pr(J' = j) G(2^j)`.
* `iterConv`, `massY_eq_iterConv`: masses below `L` only depend on the laws below `L`.
* `lawT_lawY_eq_lawPt`: the truncated paper law equals `CertStep.lawPt q P d` below `L` when
  `R ≥ L` (for `q ≠ P`) or `R = 1` (for `q = P`, the binary law), with `d = 2P - t`
  (`a = 1/(q(1 - t/(2P))) = 2P/(qd)`).

Hence below `L` the masses of `J'` are exactly the exact masses `v` carried by `GridCert.exactOn`; the
mass at `J' ≥ L` is the truncated part (`GridCert.tailGo`), bounded separately (Section 8).
-/
import NDCS.GridCase
import NDCS.GridCert

namespace NDCS

namespace GridCase

open Finset CertStep

/-- The law `π i` restricted to `y ≤ R_i` (zero beyond). -/
noncomputable def lawT (π : ℕ → ℕ → ℝ) (R : ℕ → ℕ) (i y : ℕ) : ℝ := if y ≤ R i then π i y else 0

/-- The masses of `J' = ∑_{i<k} Y_i`. -/
noncomputable def massY (π : ℕ → ℕ → ℝ) (R : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0 => GridCert.delta0
  | k + 1 => conv (lawT π R k) (massY π R k)

/-- Summing a convolution against `G`. -/
theorem conv_sum (p m G : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, conv p m n * G n = ∑ y ∈ range N, p y * ∑ j ∈ range (N - y), m j * G (y + j) := by
  unfold conv
  simp only [sum_mul]
  rw [range_eq_Ico]
  have : ∀ n ∈ Ico 0 N, ∑ i ∈ range (n + 1), p i * m (n - i) * G n =
      ∑ i ∈ Ico 0 (n + 1), p i * m (n - i) * G n := fun n _ => by rw [range_eq_Ico]
  rw [sum_congr rfl this, ← sum_Ico_Ico_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_Ico_eq_sum_range, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [show y + j - y = j by omega]
  ring

/-- **The expectation as a sum over the masses of `J'`.** -/
theorem Ex_pow_mass (π : ℕ → ℕ → ℝ) (R : ℕ → ℕ) :
    ∀ k N, ∑ i ∈ range k, R i < N → ∀ (G : ℝ → ℝ) (v : ℕ → ℝ),
      Ex π (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k (fun w => G (∏ i ∈ range k, w i)) v =
        ∑ j ∈ range N, massY π R k j * G (2 ^ j)
  | 0, N, hN, G, v => by
    simp only [Ex, prod_range_zero, massY]
    rw [sum_eq_single 0]
    · simp [GridCert.delta0]
    · intro j _ hj; simp [GridCert.delta0, hj]
    · intro h; exact absurd (mem_range.2 (by simpa using hN)) h
  | k + 1, N, hN, G, v => by
    rw [sum_range_succ] at hN
    simp only [Ex]
    have hstep : ∀ y ∈ range (R k + 1),
        Ex π (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
          (fun w => G (∏ i ∈ range (k + 1), w i)) (Function.update v k ((2 : ℝ) ^ y)) =
        ∑ j ∈ range (N - y), massY π R k j * G (2 ^ (y + j)) := by
      intro y hy
      have hy' := mem_range.1 hy
      rw [Ex_update π _ _ _ k _ k le_rfl]
      have hf : (fun w : ℕ → ℝ => G (∏ i ∈ range (k + 1), Function.update w k ((2 : ℝ) ^ y) i)) =
          fun w => G ((∏ i ∈ range k, w i) * 2 ^ y) := by
        funext w
        rw [prod_range_succ, Function.update_self]
        congr 2
        exact prod_congr rfl fun i hi => Function.update_of_ne (by simp at hi; omega) _ _
      have key := Ex_pow_mass π R k (N - y) (by omega) (fun x => G (x * 2 ^ y)) v
      simp only at key
      rw [hf, key]
      apply sum_congr rfl
      intro j _
      rw [pow_add, mul_comm ((2 : ℝ) ^ y)]
    rw [sum_congr rfl fun y hy => by rw [hstep y hy]]
    simp only [massY]
    rw [conv_sum (lawT π R k) (massY π R k) (fun n => G (2 ^ n)) N]
    symm
    rw [← sum_subset (range_subset_range.2 (show R k + 1 ≤ N by omega))]
    · apply sum_congr rfl
      intro y hy
      rw [lawT, if_pos (Nat.lt_succ_iff.1 (mem_range.1 hy))]
    · intro y _ hy
      rw [lawT, if_neg (by simpa using hy), zero_mul]

/-! ## Masses below `L` -/

/-- Iterated convolution of the laws `p 0, p 1, …` from the point mass at `0`. -/
noncomputable def iterConv (p : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => GridCert.delta0
  | k + 1 => conv (p k) (iterConv p k)

/-- Masses below `L` only depend on the laws below `L`. -/
theorem massY_eq_iterConv (π : ℕ → ℕ → ℝ) (R : ℕ → ℕ) (p : ℕ → ℕ → ℝ) (L : ℕ)
    (h : ∀ i, ∀ y < L, lawT π R i y = p i y) : ∀ k, ∀ j < L, massY π R k j = iterConv p k j
  | 0, j, _ => rfl
  | k + 1, j, hj => by
    simp only [massY, iterConv, conv]
    apply sum_congr rfl
    intro y hy
    have hy' := mem_range.1 hy
    rw [h k y (by omega), massY_eq_iterConv π R p L h k (j - y) (by omega)]

/-- `a = 1/(q(1 - t/(2P))) = 2P/(qd)` with `d = 2P - t`. -/
theorem aq_eq (q P t : ℕ → ℕ) (i : ℕ) (hP : 1 ≤ P i) (ht : t i ≤ P i) (hq : 1 ≤ q i) :
    Slice.aq q (deltaS P t) i = (2 * (P i : ℝ)) / ((q i : ℝ) * ((2 * P i - t i : ℕ) : ℝ)) := by
  unfold Slice.aq deltaS
  have hPR : (1 : ℝ) ≤ P i := by exact_mod_cast hP
  have htR : (t i : ℝ) ≤ P i := by exact_mod_cast ht
  have hqR : (1 : ℝ) ≤ q i := by exact_mod_cast hq
  rw [Nat.cast_sub (by omega)]
  push_cast
  have h1 : (2 : ℝ) * P i - t i ≠ 0 := by linarith
  have h2 : (q i : ℝ) ≠ 0 := by linarith
  have h3 : (P i : ℝ) ≠ 0 := by linarith
  field_simp

/-- **The truncated paper law is `CertStep.lawPt` below `L`.** -/
theorem lawT_lawY_eq_lawPt (q P t R : ℕ → ℕ) (L i : ℕ) (hP : 1 ≤ P i) (ht : t i ≤ P i)
    (hq : 1 ≤ q i) (hR1 : q i = P i → R i = 1) (hRL : q i ≠ P i → L ≤ R i) (y : ℕ) (hy : y < L) :
    lawT (lawY q P t R) R i y = lawPt (q i) (P i) (2 * P i - t i) y := by
  have ha := aq_eq q P t i hP ht hq
  unfold lawPt lawT lawY
  by_cases hqP : q i = P i
  · rw [if_pos hqP, hR1 hqP]
    have ha' : Slice.aq q (deltaS P t) i = (2 * (P i : ℝ)) / ((q i : ℝ) * ((2 * P i - t i : ℕ) : ℝ)) := ha
    rw [← ha']
    rcases Nat.lt_or_ge y 2 with h2 | h2
    · rcases Nat.lt_or_ge y 1 with h1 | h1
      · have : y = 0 := by omega
        subst this
        simp [piY, uY, binPt]
      · have : y = 1 := by omega
        subst this
        simp [piY, uY, binPt]
    · rw [if_neg (by omega)]
      simp [binPt, show y ≠ 0 by omega, show y ≠ 1 by omega]
  · rw [if_neg hqP, if_pos (by have := hRL hqP; omega)]
    unfold piY ptY
    rw [if_pos (by have := hRL hqP; omega), ha]

end GridCase

end NDCS
