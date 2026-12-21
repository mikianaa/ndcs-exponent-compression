/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 4: from the hit at a stage to the cost `φ_q(F)`

At the stage of a prime `q`, given the past, the covered part of the new coordinate is a union of the
sets `A_ℓ` of the classes whose past coordinates match. Its fraction is at most the sum of the fractions
`|A_ℓ| / |Y|` over the active classes (for a class of modulus `m q^b` this fraction is `q^{-b}`), and the
hit `(α - δ)₊ / (1 - δ)` is increasing in `α`.

After alignment, terms with the same key `m` share their indicator. If the weights with a given key add
up to at most `1 / P`, the weighted sum is at most `F / P`, where `F` counts the eligible keys. For a list
with distinct moduli the exponents `b` of a key are distinct, so the weights add up to at most
`∑_{b ≥ 1} q^{-b} = 1 / (q - 1)`.

Finally, with `δ = t / (2P)`, the hit at `F / P` is exactly `φ_q(F) = (2F - t)₊ / (2P - t)`.
-/
import NDCS.Distortion
import NDCS.Alignment
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Field

namespace NDCS

open Finset

section cover

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {ι : Type*}

/-- The covered fraction is at most the sum of the fractions of the active classes. -/
theorem frac_le_sum (C : Finset Y) (s : Finset ι) (A : ι → Finset Y) (hC : C ⊆ s.biUnion A) :
    frac C ≤ ∑ l ∈ s, ((A l).card : ℝ) / Fintype.card Y := by
  rw [frac, ← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (card_le_card hC).trans card_biUnion_le

omit [DecidableEq Y] in
/-- The hit is increasing in the covered fraction. -/
theorem hit_le (δ : ℝ) (hδ1 : δ < 1) (C : Finset Y) (U : ℝ) (hU : frac C ≤ U) :
    hit δ C ≤ pos (U - δ) / (1 - δ) := by
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact max_le_max (by linarith) le_rfl

end cover

/-- The cost function `φ_q(x) = (2x - t)₊ / (2P - t)`. -/
noncomputable def phi (P t x : ℝ) : ℝ := pos (2 * x - t) / (2 * P - t)

/-- **The hit at `F / P` is `φ_q(F)`** for `δ = t / (2P)`. -/
theorem hit_eq_phi (P t F : ℝ) (hP : 0 < P) (ht : t < 2 * P) :
    pos (F / P - t / (2 * P)) / (1 - t / (2 * P)) = phi P t F := by
  have h2P : 0 < 2 * P := by linarith
  have hd : 0 < 2 * P - t := by linarith
  have e1 : F / P - t / (2 * P) = (2 * F - t) / (2 * P) := by field_simp
  have e2 : 1 - t / (2 * P) = (2 * P - t) / (2 * P) := by field_simp
  rw [e1, e2, phi, pos, pos]
  rcases le_total (2 * F - t) 0 with h | h
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h h2P.le), max_eq_right h]
    simp
  · rw [max_eq_left (div_nonneg h h2P.le), max_eq_left h]
    field_simp

theorem phi_mono (P t : ℝ) (hd : 0 < 2 * P - t) {x y : ℝ} (h : x ≤ y) : phi P t x ≤ phi P t y :=
  div_le_div_of_nonneg_right (max_le_max (by linarith) le_rfl) hd.le

theorem phi_nonneg (P t : ℝ) (hd : 0 < 2 * P - t) (x : ℝ) : 0 ≤ phi P t x :=
  div_nonneg (pos_nonneg _) hd.le

section group

variable {ι κ : Type*} [DecidableEq κ]

/-- **Terms with the same key share their indicator.** If the weights with each key add up to at most
`1 / P`, the weighted sum is at most the number of eligible keys divided by `P`. -/
theorem sum_le_count_div (s : Finset ι) (w : ι → ℝ) (g : ι → κ) (J : κ → ℝ)
    (hJ : ∀ k, 0 ≤ J k) (P : ℝ) (hfib : ∀ k ∈ s.image g, ∑ l ∈ s.filter (fun l => g l = k), w l ≤ 1 / P) :
    ∑ l ∈ s, w l * J (g l) ≤ (∑ k ∈ s.image g, J k) / P := by
  rw [← sum_fiberwise_of_maps_to (g := g) (t := s.image g) (fun l hl => mem_image_of_mem g hl),
    sum_div]
  apply sum_le_sum
  intro k hk
  have : ∑ l ∈ s.filter (fun l => g l = k), w l * J (g l)
      = (∑ l ∈ s.filter (fun l => g l = k), w l) * J k := by
    rw [sum_mul]
    apply sum_congr rfl
    intro l hl
    rw [(mem_filter.mp hl).2]
  rw [this, div_eq_mul_one_div (J k), mul_comm (J k)]
  exact mul_le_mul_of_nonneg_right (hfib k hk) (hJ k)

end group

/-- **Distinct exponents.** For distinct exponents `b ≥ 1`, `∑ q^{-b} ≤ 1 / (q - 1)`. -/
theorem sum_inv_pow_le (q : ℝ) (hq : 1 < q) (S : Finset ℕ) (hS : ∀ b ∈ S, 1 ≤ b) :
    ∑ b ∈ S, (1 / q) ^ b ≤ 1 / (q - 1) := by
  have hx0 : 0 ≤ 1 / q := by positivity
  have hx1 : 1 / q < 1 := by rw [div_lt_one (by linarith)]; exact hq
  obtain ⟨n, hn⟩ : ∃ n, ∀ b ∈ S, b < n := ⟨S.sup id + 1, fun b hb => by
    have := le_sup (f := id) hb; simp at this; omega⟩
  calc ∑ b ∈ S, (1 / q) ^ b ≤ ∑ b ∈ Ico 1 n, (1 / q) ^ b := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro b hb; rw [mem_Ico]; exact ⟨hS b hb, hn b hb⟩
        · intro b _ _; positivity
    _ ≤ (1 / q) ^ 1 / (1 - 1 / q) := geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = 1 / (q - 1) := by field_simp

/-- **Third-moment bound for the cost.** For `d > 0` and `x ≥ 0`,
`(2x - d)₊ / d ≤ 32 x³ / (27 d³)`; equality at `x = 3d/4`. This is the paper's
`max ph_q(x)/x³ = 32 / (27 (q-1)³)` for `t = D_q = q - 1`. -/
theorem pos_div_le_cube (d x : ℝ) (hd : 0 < d) (hx : 0 ≤ x) :
    pos (2 * x - d) / d ≤ 32 * x ^ 3 / (27 * d ^ 3) := by
  rw [div_le_div_iff₀ hd (by positivity)]
  rcases le_total (2 * x - d) 0 with h | h
  · rw [pos, max_eq_right h, zero_mul]; positivity
  · rw [pos, max_eq_left h]
    have key : 0 ≤ (4 * x - 3 * d) ^ 2 * (2 * x + 3 * d) := by positivity
    nlinarith [key, sq_nonneg d, hd]

end NDCS
