/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Glue for the grid cases (Section 5): tools for the expectation `Ex` over independent coordinates

The probabilistic glue of the grid cases (`NDCS/GridCase.lean`) manipulates the expectation
`Ex π B val K f v` of `NDCS/Majorize.lean` (the coordinates `0, …, K-1` of `v` are replaced by
independent values `val i b`, `b < B i`, taken with probabilities `π i b`). This file provides the
elementary facts needed there.

* `fillv val β K v`: the vector `v` with the coordinates `i < K` replaced by `val i (β i)`. Every term of
  `Ex π B val K f v` evaluates `f` at such a vector.
* `Ex_le_Ex`: **pointwise comparison with two valuations.** If `f (fillv val β K v) ≤ g (fillv val' β K v')`
  for every choice `β` of indices (`β i < B i`), then `Ex π B val K f v ≤ Ex π B val' K g v'` (same
  probabilities). This is how a pointwise bound in the integer values of the replacement variables
  (e.g. the count bound of Section 5) is turned into a bound between expectations, and how the values
  `b` of `NDCS.rep_eq_Ex` are renamed to `1 + b` for the dyadic majorization.
* `Ex_comm`: **Fubini.** Two independent families of coordinates can be integrated in either order.
  Used to put the core indicators (the rows of Section 5) outside the stage variables.
* `Ex_const`, `Ex_nonneg`: constants and nonnegativity.
* `chordMono_phi_mul`: `x ↦ φ_q(a x)` (`a ≥ 0`) lies below its chords and is nondecreasing; this is
  the hypothesis of `NDCS.majorize` for the cost `φ_q(H ∏_i v_i)` (separately affine and
  nondecreasing inside the convex nondecreasing `φ_q`).
-/
import NDCS.Majorize
import NDCS.GridEnvelope

namespace NDCS

namespace GridCase

open Finset

/-! ## Filled vectors -/

/-- `v` with the coordinates `i < K` replaced by `val i (β i)`. -/
def fillv (val : ℕ → ℕ → ℝ) (β : ℕ → ℕ) (K : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fun i => if i < K then val i (β i) else v i

theorem fillv_zero (val : ℕ → ℕ → ℝ) (β : ℕ → ℕ) (v : ℕ → ℝ) : fillv val β 0 v = v := by
  funext i; simp [fillv]

theorem fillv_update (val : ℕ → ℕ → ℝ) (β : ℕ → ℕ) (K b : ℕ) (v : ℕ → ℝ) :
    fillv val β K (Function.update v K (val K b)) = fillv val (Function.update β K b) (K + 1) v := by
  funext i
  simp only [fillv]
  by_cases hi : i < K
  · rw [if_pos hi, if_pos (by omega), Function.update_of_ne (by omega)]
  · by_cases hiK : i = K
    · subst hiK
      rw [if_neg hi, if_pos (by omega), Function.update_self, Function.update_self]
    · rw [if_neg hi, if_neg (by omega), Function.update_of_ne hiK]

theorem fillv_lt (val : ℕ → ℕ → ℝ) (β : ℕ → ℕ) (K : ℕ) (v : ℕ → ℝ) {i : ℕ} (hi : i < K) :
    fillv val β K v i = val i (β i) := by simp [fillv, hi]

theorem fillv_ge (val : ℕ → ℕ → ℝ) (β : ℕ → ℕ) (K : ℕ) (v : ℕ → ℝ) {i : ℕ} (hi : K ≤ i) :
    fillv val β K v i = v i := by simp [fillv, show ¬ i < K by omega]

/-! ## Pointwise comparison -/

/-- **Pointwise comparison with two valuations.** -/
theorem Ex_le_Ex (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val val' : ℕ → ℕ → ℝ)
    (hπ : ∀ i, ∀ b ∈ range (B i), 0 ≤ π i b) :
    ∀ K (f g : (ℕ → ℝ) → ℝ) (v v' : ℕ → ℝ),
      (∀ β : ℕ → ℕ, (∀ i < K, β i < B i) → f (fillv val β K v) ≤ g (fillv val' β K v')) →
      Ex π B val K f v ≤ Ex π B val' K g v'
  | 0, f, g, v, v', h => by
    have := h (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero i))
    simpa [Ex, fillv_zero] using this
  | K + 1, f, g, v, v', h => by
    simp only [Ex]
    apply sum_le_sum
    intro b hb
    apply mul_le_mul_of_nonneg_left _ (hπ K b hb)
    apply Ex_le_Ex π B val val' hπ K f g
    intro β hβ
    rw [fillv_update, fillv_update]
    apply h
    intro i hi
    by_cases hiK : i = K
    · subst hiK; rw [Function.update_self]; exact mem_range.mp hb
    · rw [Function.update_of_ne hiK]; exact hβ i (by omega)

/-- `Ex` is monotone for pointwise comparison of the integrands (same valuation). -/
theorem Ex_mono_pt (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ)
    (hπ : ∀ i, ∀ b ∈ range (B i), 0 ≤ π i b) (K : ℕ) (f g : (ℕ → ℝ) → ℝ) (v : ℕ → ℝ)
    (h : ∀ β : ℕ → ℕ, (∀ i < K, β i < B i) → f (fillv val β K v) ≤ g (fillv val β K v)) :
    Ex π B val K f v ≤ Ex π B val K g v :=
  Ex_le_Ex π B val val hπ K f g v v h

/-! ## Fubini -/

/-- **Fubini for `Ex`.** -/
theorem Ex_comm (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ)
    (π' : ℕ → ℕ → ℝ) (B' : ℕ → ℕ) (val' : ℕ → ℕ → ℝ) (K' : ℕ) :
    ∀ K (h : (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (w₀ v₀ : ℕ → ℝ),
      Ex π B val K (fun w => Ex π' B' val' K' (fun v => h w v) v₀) w₀ =
        Ex π' B' val' K' (fun v => Ex π B val K (fun w => h w v) w₀) v₀
  | 0, h, w₀, v₀ => rfl
  | K + 1, h, w₀, v₀ => by
    simp only [Ex]
    rw [Ex_sum π' B' val' (range (B K)) (π K)
      (fun b v => Ex π B val K (fun w => h w v) (Function.update w₀ K (val K b)))]
    apply sum_congr rfl
    intro b _
    rw [Ex_comm π B val π' B' val' K' K]

/-! ## Constants and nonnegativity -/

/-- The expectation of a constant. -/
theorem Ex_const (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ)
    (h1 : ∀ i, ∑ b ∈ range (B i), π i b = 1) (c : ℝ) :
    ∀ K v, Ex π B val K (fun _ => c) v = c
  | 0, _ => rfl
  | K + 1, v => by
    simp only [Ex, Ex_const π B val h1 c K]
    rw [← sum_mul, h1 K, one_mul]

theorem Ex_nonneg (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ)
    (hπ : ∀ i, ∀ b ∈ range (B i), 0 ≤ π i b) :
    ∀ K (f : (ℕ → ℝ) → ℝ), (∀ v, 0 ≤ f v) → ∀ v, 0 ≤ Ex π B val K f v
  | 0, f, hf, v => hf v
  | K + 1, f, hf, v => by
    simp only [Ex]
    exact sum_nonneg fun b hb =>
      mul_nonneg (hπ K b hb) (Ex_nonneg π B val hπ K f hf _)

/-! ## The cost is below its chords -/

/-- `x ↦ φ_q(a x)` with `a ≥ 0` lies below its chords and is nondecreasing on every interval. -/
theorem chordMono_phi_mul (P t a : ℝ) (hd : 0 < 2 * P - t) (ha : 0 ≤ a) (lo hi : ℝ) :
    ChordMono (fun x => phi P t (a * x)) lo hi := by
  constructor
  · intro x0 x x1 _ hx0 hx1 _ hlt
    have hθ0 : 0 ≤ (x - x0) / (x1 - x0) := div_nonneg (by linarith) (by linarith)
    have hθ1 : (x - x0) / (x1 - x0) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hc := (phi_convexOn P t hd).2 (Set.mem_univ (a * x0)) (Set.mem_univ (a * x1))
      (sub_nonneg.2 hθ1) hθ0 (by ring)
    have hpt : (1 - (x - x0) / (x1 - x0)) • (a * x0) + ((x - x0) / (x1 - x0)) • (a * x1) =
        a * x := by
      have hne : x1 - x0 ≠ 0 := by linarith
      simp only [smul_eq_mul]; field_simp; ring
    rw [hpt] at hc
    simp only [smul_eq_mul] at hc
    simp only
    linarith
  · intro x0 x1 _ h _
    exact phi_mono P t hd (mul_le_mul_of_nonneg_left h ha)

end GridCase

end NDCS
