/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Glue for the grid cases (Section 5): the core and its alignment

Section 5 of the paper ("Bounds using initial coordinates") starts with independent uniform choices of
the remaining digits at the core positions: "With `r_i` remaining digits use independent core
indicators of probabilities `1/r_i`." This file models the core and proves that its digits may be
replaced by independent indicators.

* The core is `Space Unit Rc nC` (`NDCS/Distortion.lean`): the coordinates `i < nC` take values in a
  finite set `Rc i` of remaining digits, `r_i = |Rc i|`. The core measure `mCore` is the product of the
  uniform measures (`mCore_sum`: a probability).
* A class with core part `S` (a set of core positions) has a core condition which is a cylinder with at
  most one digit at each position of `S` and no condition elsewhere. (Its digit modulo the core prime
  is fixed.)
* `core_align`: **alignment of the core.** For any nonnegative weights `W`,
  `E_core (∑_ℓ W_ℓ 1[core condition of ℓ] - c)₊ ≤ E_I (∑_ℓ W_ℓ ∏_{i ∈ S_ℓ} I_i - c)₊`,
  where `I_i` are independent indicators with `Pr(I_i = 1) = 1/r_i` (`lawC`), written as the
  expectation `Ex lawC (fun _ => 2) (fun _ b => b) nC` of `NDCS/Majorize.lean`. This is the paper's
  "Use the indicated core probability bounds at core positions" in Section 4.1, applied to the core
  positions, and it is what makes the classes of one key share their indicator (only *after* this
  alignment do classes with the same core part but different digits have identical indicators).
  It is a direct application of `NDCS.alignment_chain` and `NDCS.rep_eq_Ex` with the tail
  `1, 1/r_i, 0`.
* `alignIndC_eq`: the aligned core indicator of a class is `∏_{i ∈ S_ℓ} 1[I_i ≥ 1]`.

Downstream (`NDCS/GridCase.lean`) the expectation over `I` is the average over the rows of the
certificate (`GridCert.tables`), with row probabilities `∏ (1/r_i or 1 - 1/r_i)`.
-/
import NDCS.AlignChain
import NDCS.GridCaseEx

namespace NDCS

namespace GridCase

open Finset

section core

set_option linter.unusedSectionVars false

variable (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)] [∀ i, Nonempty (Rc i)]

/-- The product of the uniform measures on the remaining digits. -/
noncomputable def mCore : (k : ℕ) → Space Unit Rc k → ℝ
  | 0 => fun _ => 1
  | k + 1 => fun p => mCore k p.1 * (1 / (Fintype.card (Rc k) : ℝ))

/-- The uniform kernel at a core position. -/
noncomputable def kCore (k : ℕ) (_ : Space Unit Rc k) (_ : Rc k) : ℝ := 1 / (Fintype.card (Rc k) : ℝ)

theorem card_Rc_pos (k : ℕ) : (0 : ℝ) < Fintype.card (Rc k) := by
  exact_mod_cast Fintype.card_pos

theorem kCore_nonneg (k : ℕ) (x : Space Unit Rc k) (y : Rc k) : 0 ≤ kCore Rc k x y := by
  unfold kCore; have := card_Rc_pos Rc k; positivity

theorem kCore_sum (k : ℕ) (x : Space Unit Rc k) : ∑ y, kCore Rc k x y = 1 := by
  unfold kCore
  rw [sum_const, card_univ, nsmul_eq_mul]
  have := card_Rc_pos Rc k
  field_simp

theorem mCore_nonneg : ∀ k x, 0 ≤ mCore Rc k x
  | 0, _ => by simp [mCore]
  | k + 1, p => by
    simp only [mCore]
    have := card_Rc_pos Rc k
    exact mul_nonneg (mCore_nonneg k p.1) (by positivity)

/-- The core measure is a probability. -/
theorem mCore_sum : ∀ k, ∑ x, mCore Rc k x = 1
  | 0 => by simp [mCore]; rfl
  | k + 1 => by
    show ∑ p : Space Unit Rc k × Rc k, _ = _
    rw [Fintype.sum_prod_type]
    simp only [mCore]
    have h : ∀ x : Space Unit Rc k, ∑ y : Rc k, mCore Rc k x * (1 / (Fintype.card (Rc k) : ℝ)) =
        mCore Rc k x := by
      intro x
      rw [sum_const, card_univ, nsmul_eq_mul]
      have := card_Rc_pos Rc k
      field_simp
    rw [sum_congr rfl fun x _ => h x]
    exact mCore_sum k

/-- The tail of a core indicator with `r` remaining digits: `1, 1/r, 0, 0, …`. -/
noncomputable def ucore (r : ℕ) (b : ℕ) : ℝ := if b = 0 then 1 else if b = 1 then 1 / (r : ℝ) else 0

/-- The tails at the core positions. -/
noncomputable def uC (i : ℕ) : ℕ → ℝ := ucore (Fintype.card (Rc i))

/-- The law of the core indicators: `Pr(I_i = 0) = 1 - 1/r_i`, `Pr(I_i = 1) = 1/r_i`. -/
noncomputable def lawC (i b : ℕ) : ℝ := lawX (uC Rc) i b

theorem ucore_anti (r : ℕ) (hr : 1 ≤ r) : Antitone (ucore r) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hr'
  have h0 : 0 ≤ 1 / (r : ℝ) := by positivity
  intro a b hab
  unfold ucore
  by_cases hb0 : b = 0
  · have : a = 0 := by omega
    simp [hb0, this]
  by_cases hb1 : b = 1
  · rw [if_neg hb0, if_pos hb1]
    by_cases ha0 : a = 0
    · rw [if_pos ha0]; exact h1
    · rw [if_neg ha0, if_pos (by omega)]
  · rw [if_neg hb0, if_neg hb1]
    split_ifs <;> linarith

theorem ucore_nonneg (r b : ℕ) : 0 ≤ ucore r b := by
  unfold ucore; split_ifs <;> positivity

theorem lawC_zero (i : ℕ) : lawC Rc i 0 = 1 - 1 / (Fintype.card (Rc i) : ℝ) := by
  simp [lawC, lawX, uC, ucore]

theorem lawC_one (i : ℕ) : lawC Rc i 1 = 1 / (Fintype.card (Rc i) : ℝ) := by
  simp [lawC, lawX, uC, ucore]

theorem lawC_nonneg (i b : ℕ) : 0 ≤ lawC Rc i b := by
  unfold lawC lawX uC
  have := ucore_anti (Fintype.card (Rc i)) Fintype.card_pos (Nat.le_succ b)
  linarith

theorem lawC_sum (i : ℕ) : ∑ b ∈ range 2, lawC Rc i b = 1 := by
  rw [sum_range_succ, sum_range_one, lawC_zero, lawC_one]; ring

/-- The depth of the core condition of a class with core part `S` at position `i`. -/
def dcore (S : Finset ℕ) (i : ℕ) : ℕ := if i ∈ S then 1 else 0

/-- The aligned core indicator over the first `n` positions. -/
theorem alignIndC_filter {ι : Type*} (S : ι → Finset ℕ) (l : ι) (I : ℕ → ℝ) (hI : ∀ i, 0 ≤ I i) :
    ∀ n : ℕ, alignInd (fun l => dcore (S l)) l n I =
      ∏ i ∈ (S l).filter (· < n), (if (1 : ℝ) ≤ I i then 1 else 0)
  | 0 => by simp [alignInd]
  | n + 1 => by
    simp only [alignInd]
    rw [alignIndC_filter S l I hI n]
    by_cases hn : n ∈ S l
    · have he : (S l).filter (· < n + 1) = insert n ((S l).filter (· < n)) := by
        ext i; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hi, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
          · exact Or.inr ⟨hi, h⟩
          · exact Or.inl h
        · rintro (h | ⟨hi, h⟩)
          · subst h; exact ⟨hn, by omega⟩
          · exact ⟨hi, by omega⟩
      rw [he, prod_insert (by simp), mul_comm]
      simp [dcore, hn]
    · have he : (S l).filter (· < n + 1) = (S l).filter (· < n) := by
        ext i; simp only [mem_filter]
        constructor
        · rintro ⟨hi, hlt⟩
          refine ⟨hi, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
          · exact h
          · exact absurd (h ▸ hi) hn
        · rintro ⟨hi, h⟩; exact ⟨hi, by omega⟩
      rw [he]
      simp [dcore, hn, hI n]

/-- The aligned core indicator of a class with core part `S ⊆ range nC` is `∏_{i ∈ S} 1[1 ≤ I_i]`
(for nonnegative `I`). -/
theorem alignIndC_eq {ι : Type*} (S : ι → Finset ℕ) (l : ι) (nC : ℕ) (I : ℕ → ℝ)
    (hI : ∀ i, 0 ≤ I i) (hS : S l ⊆ range nC) :
    alignInd (fun l => dcore (S l)) l nC I = ∏ i ∈ S l, (if (1 : ℝ) ≤ I i then 1 else 0) := by
  rw [alignIndC_filter S l I hI nC]
  congr 1
  ext i; simp only [mem_filter, and_iff_left_iff_imp]
  intro hi; exact mem_range.1 (hS hi)

/-- **Alignment of the core.** -/
theorem core_align {ι : Type*} (nC : ℕ) (s : Finset ι) (W : ι → ℝ) (hW : ∀ l ∈ s, 0 ≤ W l)
    (Acore : ι → (i : ℕ) → Finset (Rc i)) (S : ι → Finset ℕ)
    (hA : ∀ l ∈ s, ∀ i ∈ S l, (Acore l i).card ≤ 1) (c : ℝ) (I₀ : ℕ → ℝ) :
    ∑ x, mCore Rc nC x * pos (∑ l ∈ s, W l * cyl (fun _ : Unit => (1 : ℝ)) (Acore l) nC x - c) ≤
      Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) nC
        (fun I => pos (∑ l ∈ s, W l * alignInd (fun l => dcore (S l)) l nC I - c)) I₀ := by
  have hanti : ∀ i, Antitone (uC Rc i) := fun i => ucore_anti _ Fintype.card_pos
  have hnn : ∀ i b, 0 ≤ uC Rc i b := fun i b => ucore_nonneg _ _
  have hu0 : ∀ i, uC Rc i 0 = 1 := fun i => by simp [uC, ucore]
  have hB : ∀ i, uC Rc i 2 = 0 := fun i => by simp [uC, ucore]
  have hAk : ∀ l ∈ s, ∀ i (x : Space Unit Rc i),
      ∑ y ∈ Acore l i, kCore Rc i x y ≤ uC Rc i (dcore (S l) i) := by
    intro l hl i x
    unfold kCore
    rw [sum_const, nsmul_eq_mul]
    have hr := card_Rc_pos Rc i
    unfold dcore uC ucore
    by_cases hi : i ∈ S l
    · rw [if_pos hi, if_neg one_ne_zero, if_pos rfl]
      have : ((Acore l i).card : ℝ) ≤ 1 := by exact_mod_cast hA l hl i hi
      rw [mul_one_div, div_le_div_iff_of_pos_right hr]
      exact this
    · rw [if_neg hi, if_pos rfl]
      have : ((Acore l i).card : ℝ) ≤ Fintype.card (Rc i) := by
        exact_mod_cast card_le_univ _
      rw [mul_one_div, div_le_one hr]
      exact this
  have h := alignment_chain (mCore Rc) (kCore Rc) (uC Rc) (fun _ => 2) s (fun _ _ => (1 : ℝ))
    Acore (fun l => dcore (S l)) c (fun x => by simp [mCore]) (fun _ _ _ => rfl)
    (kCore_nonneg Rc) (kCore_sum Rc) hanti hnn hu0 hB (fun _ _ => zero_le_one) hAk nC
    ({()} : Finset Unit) (fun _ => 1) (fun _ l => W l) (fun _ _ => zero_le_one)
    (fun _ _ l hl => hW l hl)
  rw [rep_eq_Ex (fun _ : Unit => (1 : ℝ)) (uC Rc) (fun _ => 2) s (fun _ _ => (1 : ℝ))
    (fun l => dcore (S l)) c (mCore Rc) rfl I₀] at h
  simp only [sum_singleton, one_mul, mul_one, Fintype.univ_unit] at h
  exact h

end core

end GridCase

end NDCS
