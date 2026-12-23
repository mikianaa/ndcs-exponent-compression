/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Sections 6 and 7: the stage inequalities of the mixtures

The slice criteria `StarCrit` and `Mixed7Crit` of `NDCS/MixedInstClose.lean` average the three extra
lists (Section 6: "Pad to three extra lists by empty lists … Convexity gives
`φ_q(M + b₁ + b₂ + b₃) ≤ (1/3) ∑ φ_q(M + 3 b_h)`"), and `mixed7` charges its unique extra class
modulo `7` by the Lipschitz bound `2/D_7 = 1/6` (Section 7). This file proves these steps for the
real stage cost `φ_q(x) = (2x - t)₊/(2P - t)` (`NDCS.phi`):

* `phi_convex`, `phi_avg3`: `φ` is convex; the average of three lists with coefficient three.
* `phi_add_le`: `φ(x + y) ≤ φ(x) + 2y/(2P - t)` for `y ≥ 0`.
* `mixed7_stage7`: at the stage `7` under `ns` (`t = 2`, `D_7 = 12`),
  `φ_7(M + 1 + b₁ + b₂ + b₃) ≤ 1/6 + (1/3) ∑ φ_7(M + 3 b_h)`; at any other stage the extra class
  modulo `7` does not count and `phi_avg3` applies. Summing over the stages and taking expectations
  (the inequalities are pointwise in the counts) gives the form `1/6 + (y₁ + y₂ + y₃)/3` of
  `Mixed7Crit`.
* `twoMult_eq_prod`: the count multiplier of two centres `1 + 2 I₁ + 2 I₂ + 4 I₁ I₂ = (1 + 2 I₁)(1 + 2 I₂)`
  (the rows `h = 1, 3, 3, 9` of `multiple()` with the multiplicities `(2, 2, 4)` of
  `MixedInst.twoCase_tags`), which with `Mixed.coupling_row`/`coupling_two` gives the geometric
  factors `e` of the rows.
-/
import NDCS.MixedLemmas
import NDCS.MixedInstMult

namespace NDCS

namespace MixedInst

open Mixed GridCert

/-- **`φ` is convex.** -/
theorem phi_convex (P t : ℝ) (hD : 0 < 2 * P - t) (x y θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    phi P t ((1 - θ) * x + θ * y) ≤ (1 - θ) * phi P t x + θ * phi P t y := by
  unfold phi pos
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  apply div_le_div_of_nonneg_right _ hD.le
  have hu := le_max_left (2 * x - t) 0
  have hv := le_max_left (2 * y - t) 0
  have hu0 := le_max_right (2 * x - t) 0
  have hv0 := le_max_right (2 * y - t) 0
  apply max_le
  · nlinarith
  · nlinarith

theorem pos_le_avg3 (a b c : ℝ) :
    pos ((a + b + c) / 3) ≤ (pos a + pos b + pos c) / 3 := by
  unfold pos
  have ha := le_max_left a 0
  have hb := le_max_left b 0
  have hc := le_max_left c 0
  have ha0 := le_max_right a 0
  have hb0 := le_max_right b 0
  have hc0 := le_max_right c 0
  apply max_le <;> linarith

/-- **The convex average of Section 6** for the real stage cost. -/
theorem phi_avg3 (P t : ℝ) (hD : 0 < 2 * P - t) (M b₁ b₂ b₃ : ℝ) :
    phi P t (M + b₁ + b₂ + b₃) ≤
      (phi P t (M + 3 * b₁) + phi P t (M + 3 * b₂) + phi P t (M + 3 * b₃)) / 3 := by
  unfold phi
  have e : 2 * (M + b₁ + b₂ + b₃) - t =
      ((2 * (M + 3 * b₁) - t) + (2 * (M + 3 * b₂) - t) + (2 * (M + 3 * b₃) - t)) / 3 := by ring
  rw [e]
  have h := pos_le_avg3 (2 * (M + 3 * b₁) - t) (2 * (M + 3 * b₂) - t) (2 * (M + 3 * b₃) - t)
  have e2 : (pos (2 * (M + 3 * b₁) - t) / (2 * P - t) + pos (2 * (M + 3 * b₂) - t) / (2 * P - t) +
      pos (2 * (M + 3 * b₃) - t) / (2 * P - t)) / 3 =
      ((pos (2 * (M + 3 * b₁) - t) + pos (2 * (M + 3 * b₂) - t) + pos (2 * (M + 3 * b₃) - t)) / 3) /
        (2 * P - t) := by
    field_simp
  rw [e2]
  exact div_le_div_of_nonneg_right h hD.le

/-- **Lipschitz charge.** `φ(x + y) ≤ φ(x) + 2y/(2P - t)` for `y ≥ 0`. -/
theorem phi_add_le (P t : ℝ) (hD : 0 < 2 * P - t) (x y : ℝ) (hy : 0 ≤ y) :
    phi P t (x + y) ≤ phi P t x + 2 * y / (2 * P - t) := by
  have := phi_lipschitz P t x (x + y) hD (by linarith)
  rw [show x + y - x = y by ring] at this
  linarith

/-- The stage `7` under `ns`: `t = 2`, `P = 7`, `D_7 = 12`. -/
theorem stage7_ns : stageT schedNs 4 7 = 2 ∧ stageP 7 = 7 ∧ stageD schedNs 4 7 = 12 := by decide

/-- **`mixed7` at the stage `7`.** The extra class modulo `7` adds one to the count; with the convex
average of the three lists the stage cost is at most `1/6` plus the average. -/
theorem mixed7_stage7 (M b₁ b₂ b₃ : ℝ) :
    phi 7 2 (M + 1 + b₁ + b₂ + b₃) ≤
      1 / 6 + (phi 7 2 (M + 3 * b₁) + phi 7 2 (M + 3 * b₂) + phi 7 2 (M + 3 * b₃)) / 3 := by
  have hD : (0 : ℝ) < 2 * 7 - 2 := by norm_num
  have h1 := phi_add_le 7 2 hD (M + b₁ + b₂ + b₃) 1 (by norm_num)
  have h2 := phi_avg3 7 2 hD M b₁ b₂ b₃
  have e : M + 1 + b₁ + b₂ + b₃ = M + b₁ + b₂ + b₃ + 1 := by ring
  rw [e]
  have e2 : (2 : ℝ) * 1 / (2 * 7 - 2) = 1 / 6 := by norm_num
  rw [e2] at h1
  linarith

/-- The same charge with the stage data of `ns` (`Mixed.lipschitz_7`). -/
theorem mixed7_stage7_ns (M b₁ b₂ b₃ : ℝ) :
    phi (stageP 7 : ℕ) (stageT schedNs 4 7 : ℕ) (M + 1 + b₁ + b₂ + b₃) ≤
      2 / (stageD schedNs 4 7 : ℕ) +
        (phi (stageP 7 : ℕ) (stageT schedNs 4 7 : ℕ) (M + 3 * b₁) +
          phi (stageP 7 : ℕ) (stageT schedNs 4 7 : ℕ) (M + 3 * b₂) +
          phi (stageP 7 : ℕ) (stageT schedNs 4 7 : ℕ) (M + 3 * b₃)) / 3 := by
  obtain ⟨h1, h2, h3⟩ := stage7_ns
  rw [h1, h2, h3]
  have := mixed7_stage7 M b₁ b₂ b₃
  norm_num at this ⊢
  linarith

/-- The count multiplier of two centres factors: `1 + 2 I₁ + 2 I₂ + 4 I₁ I₂ = (1 + 2 I₁)(1 + 2 I₂)`;
for `I₁, I₂ ∈ {0, 1}` it takes the values `1, 3, 3, 9` (the `h` of the rows of `multiple()`). -/
theorem twoMult_eq_prod (I₁ I₂ : ℕ) : 1 + 2 * I₁ + 2 * I₂ + 4 * I₁ * I₂ = (1 + 2 * I₁) * (1 + 2 * I₂) := by
  ring

theorem twoMult_rows : (1 + 2 * 0 + 2 * 0 + 4 * 0 * 0 = 1) ∧ (1 + 2 * 1 + 2 * 0 + 4 * 1 * 0 = 3) ∧
    (1 + 2 * 0 + 2 * 1 + 4 * 0 * 1 = 3) ∧ (1 + 2 * 1 + 2 * 1 + 4 * 1 * 1 = 9) := by decide

/-- The number of lists `twoMult p r m` of `MixedInst.twoCase_tags` is at most `4` (all four lists,
when `m` contains both centres). -/
theorem twoMult_le_four (p r m : ℕ) : twoMult p r m ≤ 4 := by
  unfold twoMult; split_ifs <;> omega

end MixedInst

end NDCS
