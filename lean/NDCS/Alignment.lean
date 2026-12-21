/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 4.1: aligning one coordinate

The paper replaces each previous prefix indicator at prime `i` and depth `b` by `1[X_i ≥ b]`, where `X_i`
is an independent variable with `Pr(X_i ≥ b) = a_i / i^(b-1)`. The key one-coordinate statement is:

> For `Z = z + ∑ w_ℓ I_ℓ` with `w_ℓ ≥ 0` and `Pr(I_ℓ = 1) ≤ u_ℓ`, the expected positive part
> `E (Z - c)₊` does not decrease when every `I_ℓ` is replaced by the indicator `1[X ≥ d_ℓ]` of one
> common variable `X` with `Pr(X ≥ d_ℓ) = u_ℓ`.

The paper proves this through the bound `E[(Z - c) 1_E] ≤ (z - c) Pr(E) + ∑ w_ℓ min(Pr(E), u_ℓ)` and a
common uniform variable. Here `X` is discrete, so the uniform variable is replaced by the observation that
the concave piecewise linear right-hand side is maximal at one of the values `Pr(X ≥ k)`, where the event
`{X ≥ k}` attains it exactly.

The law of `X` is given by its tail `u : ℕ → ℝ`, nonincreasing and nonnegative with `u 0 = 1` and
`u B = 0`; the point masses are `u b - u (b + 1)` for `b < B`. The actual coordinate is any finite
probability space `Ω`, and the events `I ℓ` are arbitrary subsets of it.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NDCS

open Finset

/-- The positive part. -/
def pos (x : ℝ) : ℝ := max x 0

theorem pos_nonneg (x : ℝ) : 0 ≤ pos x := le_max_right _ _

theorem le_pos (x : ℝ) : x ≤ pos x := le_max_left _ _

/-- The right-hand side `g(p) = (z - c) p + ∑ w_ℓ min(p, v_ℓ)` of the event bound. -/
def gfun {ι : Type*} (z c : ℝ) (s : Finset ι) (w v : ι → ℝ) (p : ℝ) : ℝ :=
  (z - c) * p + ∑ l ∈ s, w l * min p (v l)

section event_bound

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **The event bound.** With `E = {Z > c}`, the expected positive part is at most `g(Pr E)`. -/
theorem pos_sum_le_gfun (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ l ∈ s, 0 ≤ w l) (I : ι → Finset Ω) (v : ι → ℝ)
    (hI : ∀ l ∈ s, ∑ ω ∈ I l, μ ω ≤ v l) (z c : ℝ) :
    ∑ ω, μ ω * pos (z + ∑ l ∈ s, w l * (if ω ∈ I l then 1 else 0) - c)
      ≤ gfun z c s w v (∑ ω ∈ univ.filter
          (fun ω => c < z + ∑ l ∈ s, w l * (if ω ∈ I l then 1 else 0)), μ ω) := by
  set Z : Ω → ℝ := fun ω => z + ∑ l ∈ s, w l * (if ω ∈ I l then 1 else 0) with hZ
  set E := univ.filter (fun ω => c < Z ω) with hE
  have h1 : ∑ ω, μ ω * pos (Z ω - c) = ∑ ω ∈ E, μ ω * (Z ω - c) := by
    rw [← sum_filter_add_sum_filter_not univ (fun ω => c < Z ω)]
    have h0 : ∑ ω ∈ univ.filter (fun ω => ¬ c < Z ω), μ ω * pos (Z ω - c) = 0 := by
      apply sum_eq_zero
      intro ω hω
      simp only [mem_filter, mem_univ, true_and, not_lt] at hω
      simp [pos, max_eq_right (by linarith : Z ω - c ≤ 0)]
    rw [h0, add_zero]
    apply sum_congr rfl
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    simp [pos, max_eq_left (by linarith : 0 ≤ Z ω - c)]
  have h2 : ∑ ω ∈ E, μ ω * (Z ω - c)
      = (z - c) * ∑ ω ∈ E, μ ω
        + ∑ l ∈ s, w l * ∑ ω ∈ E, (if ω ∈ I l then μ ω else 0) := by
    have : ∀ ω, μ ω * (Z ω - c)
        = (z - c) * μ ω + ∑ l ∈ s, w l * (if ω ∈ I l then μ ω else 0) := by
      intro ω
      simp only [hZ]
      rw [show z + ∑ l ∈ s, w l * (if ω ∈ I l then 1 else 0) - c
          = (z - c) + ∑ l ∈ s, w l * (if ω ∈ I l then 1 else 0) by ring, mul_add, mul_sum]
      congr 1
      · ring
      · apply sum_congr rfl
        intro l _
        split_ifs <;> ring
    simp only [this, sum_add_distrib, ← mul_sum]
    rw [sum_comm]
    simp only [← mul_sum]
  show ∑ ω, μ ω * pos (Z ω - c) ≤ gfun z c s w v (∑ ω ∈ E, μ ω)
  rw [h1, h2, gfun]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro l hl
  apply mul_le_mul_of_nonneg_left _ (hw l hl)
  rw [sum_ite_mem]
  apply le_min
  · exact sum_le_sum_of_subset_of_nonneg inter_subset_left (fun ω _ _ => hμ ω)
  · exact (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun ω _ _ => hμ ω)).trans (hI l hl)

end event_bound

section tail

variable (u : ℕ → ℝ)

theorem tail_sum_aux (a n : ℕ) :
    ∑ b ∈ range n, (if a ≤ b then u b - u (b + 1) else 0) = if a ≤ n then u a - u n else 0 := by
  induction n with
  | zero =>
    by_cases ha : a = 0
    · subst ha; simp
    · simp [Nat.not_le.mpr (Nat.pos_of_ne_zero ha)]
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases han : a ≤ n
    · rw [if_pos han, if_pos han, if_pos (by omega)]; ring
    · rw [if_neg han, if_neg han]
      by_cases ha : a = n + 1
      · subst ha; simp
      · rw [if_neg (by omega)]; simp

/-- The tail sums of the point masses give back the tail. -/
theorem tail_sum (hanti : Antitone u) (hnn : ∀ b, 0 ≤ u b) (B : ℕ) (hB : u B = 0) (a : ℕ) :
    ∑ b ∈ range B, (if a ≤ b then u b - u (b + 1) else 0) = u a := by
  rw [tail_sum_aux]
  by_cases ha : a ≤ B
  · rw [if_pos ha, hB, sub_zero]
  · rw [if_neg ha]
    have := hanti (le_of_lt (Nat.lt_of_not_le ha))
    linarith [hnn a]

theorem min_tail (hanti : Antitone u) (k d : ℕ) : u (max k d) = min (u k) (u d) := by
  rcases le_total k d with h | h
  · rw [max_eq_right h, min_eq_right (hanti h)]
  · rw [max_eq_left h, min_eq_left (hanti h)]

variable {ι : Type*}

/-- The event `{X ≥ k}` attains `g` at `Pr(X ≥ k) = u k`. -/
theorem gfun_tail_le (hanti : Antitone u) (hnn : ∀ b, 0 ≤ u b) (B : ℕ) (hB : u B = 0)
    (s : Finset ι) (w : ι → ℝ) (d : ι → ℕ) (z c : ℝ) (k : ℕ) :
    gfun z c s w (fun l => u (d l)) (u k)
      ≤ ∑ b ∈ range B, (u b - u (b + 1))
          * pos (z + ∑ l ∈ s, w l * (if d l ≤ b then 1 else 0) - c) := by
  have hπ : ∀ b, 0 ≤ u b - u (b + 1) := fun b => by linarith [hanti (Nat.le_succ b)]
  have step1 : ∀ b, (if k ≤ b then (u b - u (b + 1))
        * (z + ∑ l ∈ s, w l * (if d l ≤ b then 1 else 0) - c) else 0)
      ≤ (u b - u (b + 1)) * pos (z + ∑ l ∈ s, w l * (if d l ≤ b then 1 else 0) - c) := by
    intro b
    split_ifs
    · exact mul_le_mul_of_nonneg_left (le_pos _) (hπ b)
    · exact mul_nonneg (hπ b) (pos_nonneg _)
  have step2 : ∀ b, (if k ≤ b then (u b - u (b + 1))
        * (z + ∑ l ∈ s, w l * (if d l ≤ b then 1 else 0) - c) else 0)
      = (z - c) * (if k ≤ b then u b - u (b + 1) else 0)
        + ∑ l ∈ s, w l * (if max k (d l) ≤ b then u b - u (b + 1) else 0) := by
    intro b
    by_cases hk : k ≤ b
    · have hm : ∀ l, (max k (d l) ≤ b) ↔ d l ≤ b := fun l => by
        rw [max_le_iff]; exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
      simp only [hm]
      rw [if_pos hk, if_pos hk, show z + ∑ l ∈ s, w l * (if d l ≤ b then 1 else 0) - c
          = (z - c) + ∑ l ∈ s, w l * (if d l ≤ b then 1 else 0) by ring, mul_add, mul_sum]
      congr 1
      · ring
      · apply sum_congr rfl
        intro l _
        split_ifs <;> ring
    · simp [hk]
  calc gfun z c s w (fun l => u (d l)) (u k)
      = (z - c) * u k + ∑ l ∈ s, w l * u (max k (d l)) := by
        simp only [gfun, min_tail u hanti]
    _ = ∑ b ∈ range B, (if k ≤ b then (u b - u (b + 1))
          * (z + ∑ l ∈ s, w l * (if d l ≤ b then 1 else 0) - c) else 0) := by
        simp only [step2, sum_add_distrib, ← mul_sum]
        rw [sum_comm]
        simp only [← mul_sum, tail_sum u hanti hnn B hB]
    _ ≤ _ := sum_le_sum (fun b _ => step1 b)

/-- **`g` is maximal at a tail value.** On each interval `[u (k+1), u k]` the function `g` is affine,
so its value at any `p ∈ [0, 1]` is at most its value at one of the endpoints. -/
theorem gfun_le_tail (hanti : Antitone u) (h0 : u 0 = 1) (B : ℕ) (hB : u B = 0)
    (s : Finset ι) (w : ι → ℝ) (d : ι → ℕ) (z c : ℝ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ k, gfun z c s w (fun l => u (d l)) p ≤ gfun z c s w (fun l => u (d l)) (u k) := by
  classical
  set S := (range (B + 1)).filter (fun k => p ≤ u k)
  have h0S : 0 ∈ S := by simp [S, h0, hp1]
  set k := S.max' ⟨0, h0S⟩
  have hkS : k ∈ S := S.max'_mem _
  simp only [S, mem_filter, mem_range] at hkS
  obtain ⟨hkB, hpk⟩ := hkS
  by_cases hkB' : k = B
  · refine ⟨k, le_of_eq ?_⟩
    rw [hkB', hB] at hpk
    rw [show p = u k by rw [hkB', hB]; linarith]
  have hk1 : u (k + 1) < p := by
    by_contra hcon
    have hmem : k + 1 ∈ S := by
      simp only [S, mem_filter, mem_range]; exact ⟨by omega, not_lt.mp hcon⟩
    have := S.le_max' _ hmem
    omega
  -- `g` is affine on `[u (k+1), u k]`
  set α := (z - c) + ∑ l ∈ s, (if d l ≤ k then w l else 0)
  set β := ∑ l ∈ s, (if d l ≤ k then 0 else w l * u (d l))
  have haff : ∀ x, u (k + 1) ≤ x → x ≤ u k → gfun z c s w (fun l => u (d l)) x = α * x + β := by
    intro x hx1 hx2
    have hmin : ∀ l, min x (u (d l)) = if d l ≤ k then x else u (d l) := by
      intro l
      split_ifs with h
      · exact min_eq_left (hx2.trans (hanti h))
      · exact min_eq_right ((hanti (show k + 1 ≤ d l by omega)).trans hx1)
    simp only [gfun, hmin, α, β, add_mul, sum_mul]
    rw [add_assoc]
    congr 1
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    split_ifs <;> ring
  have hp := haff p hk1.le hpk
  by_cases hα : 0 ≤ α
  · refine ⟨k, ?_⟩
    rw [hp, haff (u k) (hanti (Nat.le_succ k)) le_rfl]
    have := mul_le_mul_of_nonneg_left hpk hα
    linarith
  · refine ⟨k + 1, ?_⟩
    rw [hp, haff (u (k + 1)) le_rfl (hanti (Nat.le_succ k))]
    have := mul_le_mul_of_nonpos_left hk1.le (le_of_lt (not_le.mp hα))
    linarith

end tail

section align

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **Alignment of one coordinate (Section 4.1).** Let `μ` be a probability on a finite space `Ω`, let
`I ℓ ⊆ Ω` be events with `Pr(I ℓ) ≤ u (d ℓ)` and let `w ℓ ≥ 0`. Replacing every indicator `1[I ℓ]` by
`1[X ≥ d ℓ]` for a single variable `X` with tail `u` does not decrease the expected positive part of
`z + ∑ w ℓ 1[I ℓ] - c`. -/
theorem alignment_one (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (u : ℕ → ℝ) (hanti : Antitone u) (hnn : ∀ b, 0 ≤ u b) (h0 : u 0 = 1) (B : ℕ) (hB : u B = 0)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ l ∈ s, 0 ≤ w l) (I : ι → Finset Ω) (d : ι → ℕ)
    (hI : ∀ l ∈ s, ∑ ω ∈ I l, μ ω ≤ u (d l)) (z c : ℝ) :
    ∑ ω, μ ω * pos (z + ∑ l ∈ s, w l * (if ω ∈ I l then 1 else 0) - c)
      ≤ ∑ b ∈ range B, (u b - u (b + 1))
          * pos (z + ∑ l ∈ s, w l * (if d l ≤ b then 1 else 0) - c) := by
  set p := ∑ ω ∈ univ.filter
    (fun ω => c < z + ∑ l ∈ s, w l * (if ω ∈ I l then 1 else 0)), μ ω
  have hp0 : 0 ≤ p := sum_nonneg (fun ω _ => hμ ω)
  have hp1 : p ≤ 1 := by
    rw [← hμ1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ω _ _ => hμ ω)
  obtain ⟨k, hk⟩ := gfun_le_tail u hanti h0 B hB s w d z c p hp0 hp1
  exact (pos_sum_le_gfun μ hμ s w hw I (fun l => u (d l)) hI z c).trans
    (hk.trans (gfun_tail_le u hanti hnn B hB s w d z c k))

end align

end NDCS
