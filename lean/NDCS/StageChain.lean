/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 4: the expected hit at a stage after alignment

This file glues the distortion construction to the alignment. At stage `K`, suppose that the covered
part `C K x` of the new coordinate is contained in the union of the sets `Anew ℓ` of the classes `ℓ`
whose cylinder over the past contains `x`. Then the expected hit at stage `K` is at most the aligned
expectation `rep` of `(∑ w_ℓ 1[class ℓ active] - δ)₊`, divided by `1 - δ`, where
`w_ℓ = |Anew ℓ| / |Y K|`.
-/
import NDCS.AlignChain
import NDCS.Stage

namespace NDCS

open Finset

section

variable {Ω₀ : Type} [Fintype Ω₀] {Y : ℕ → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)]
variable [∀ k, Nonempty (Y k)]
variable {ι : Type*}

omit [Fintype Ω₀] [∀ k, Fintype (Y k)] [∀ k, Nonempty (Y k)] in
theorem cyl_01 (f₀ : Ω₀ → ℝ) (hf : ∀ x, f₀ x = 0 ∨ f₀ x = 1) (A : (i : ℕ) → Finset (Y i)) :
    ∀ k x, cyl f₀ A k x = 0 ∨ cyl f₀ A k x = 1
  | 0, x => hf x
  | k + 1, p => by
    rcases cyl_01 f₀ hf A k p.1 with h | h
    · left; simp [cyl, h]
    · simp only [cyl, h, one_mul]; split_ifs <;> simp

/-- **The expected hit at a stage, after alignment.** -/
theorem stageHit_le_rep (μ₀ : Ω₀ → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x)
    (C : (k : ℕ) → Space Ω₀ Y k → Finset (Y k)) (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k ∧ δ k < 1)
    (u : ℕ → ℕ → ℝ) (B : ℕ → ℕ)
    (hanti : ∀ i, Antitone (u i)) (hnn : ∀ i b, 0 ≤ u i b) (hu0 : ∀ i, u i 0 = 1)
    (hB : ∀ i, u i (B i) = 0)
    (s : Finset ι) (core : ι → Ω₀ → ℝ) (hcore : ∀ l x, core l x = 0 ∨ core l x = 1)
    (A : ι → (i : ℕ) → Finset (Y i)) (d : ι → ℕ → ℕ)
    (hA : ∀ l ∈ s, ∀ i x, ∑ y ∈ A l i, weight (δ i) (C i x) y ≤ u i (d l i))
    (K : ℕ) (Anew : ι → Finset (Y K))
    (hC : ∀ x, ∀ y ∈ C K x, ∃ l ∈ s, cyl (core l) (A l) K x = 1 ∧ y ∈ Anew l) :
    stageHit μ₀ C δ K
      ≤ rep (mu μ₀ C δ) u B s core d (δ K) K ({()} : Finset Unit) (fun _ => 1)
          (fun _ l => ((Anew l).card : ℝ) / Fintype.card (Y K)) / (1 - δ K) := by
  have h1δ : 0 < 1 - δ K := by linarith [(hδ K).2]
  set w : ι → ℝ := fun l => ((Anew l).card : ℝ) / Fintype.card (Y K)
  -- the hit at each past point
  have hpt : ∀ x, hit (δ K) (C K x)
      ≤ pos (∑ l ∈ s, w l * cyl (core l) (A l) K x - δ K) / (1 - δ K) := by
    intro x
    apply hit_le (δ K) (hδ K).2
    set s' := s.filter (fun l => cyl (core l) (A l) K x = 1)
    have hsub : C K x ⊆ s'.biUnion Anew := by
      intro y hy
      obtain ⟨l, hl, hcl, hyl⟩ := hC x y hy
      exact mem_biUnion.mpr ⟨l, mem_filter.mpr ⟨hl, hcl⟩, hyl⟩
    refine (frac_le_sum (C K x) s' Anew hsub).trans (le_of_eq ?_)
    rw [sum_filter]
    apply sum_congr rfl
    intro l _
    rcases cyl_01 (core l) (hcore l) (A l) K x with h | h
    · rw [h, if_neg (by norm_num), mul_zero]
    · rw [h, if_pos rfl, mul_one]
  calc stageHit μ₀ C δ K
      ≤ ∑ x, mu μ₀ C δ K x * (pos (∑ l ∈ s, w l * cyl (core l) (A l) K x - δ K) / (1 - δ K)) := by
        apply sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_left (hpt x) (mu_nonneg μ₀ C δ hμ₀ hδ K x)
    _ = (∑ x, mu μ₀ C δ K x * ∑ j ∈ ({()} : Finset Unit), (fun _ => (1 : ℝ)) j
          * pos (∑ l ∈ s, (fun _ l => w l) j l * cyl (core l) (A l) K x - δ K)) / (1 - δ K) := by
        rw [sum_div]
        apply sum_congr rfl
        intro x _
        simp only [sum_singleton, one_mul]
        ring
    _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ h1δ.le
        apply alignment_chain (mu μ₀ C δ) (fun k x y => weight (δ k) (C k x) y) u B s core A d (δ K)
          (fun x => hμ₀ x) (fun k x y => rfl)
          (fun k x y => weight_nonneg _ _ (hδ k).1 (hδ k).2 y)
          (fun k x => sum_weight _ _ (hδ k).1 (hδ k).2)
          hanti hnn hu0 hB
          (fun l x => by rcases hcore l x with h | h <;> simp [h]) hA K
        · intro j _; norm_num
        · intro j _ l _; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end

section prefixBound

variable {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- **Mass of a set under one stage.** A set of `M` points of the new coordinate has conditional
probability at most `M / (|Y| (1 - δ))`. -/
theorem sum_weight_le (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (C A : Finset Y) :
    ∑ y ∈ A, weight δ C y ≤ (A.card : ℝ) / ((Fintype.card Y : ℝ) * (1 - δ)) := by
  calc ∑ y ∈ A, weight δ C y ≤ ∑ _y ∈ A, 1 / ((Fintype.card Y : ℝ) * (1 - δ)) :=
        sum_le_sum (fun y _ => weight_le δ C hδ0 hδ1 y)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- **Prefix bound.** If `|Y| = q^e` and `|A| ≤ q^{e-d}` with `d ≤ e`, the conditional probability of
`A` is at most `1 / (q^d (1 - δ))`, that is `a_q / q^{d-1}` with `a_q = 1 / (q (1 - δ))`. -/
theorem prefix_weight_le (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (C A : Finset Y) (q e d : ℕ)
    (hq : 0 < q) (hY : Fintype.card Y = q ^ e) (hde : d ≤ e) (hA : A.card ≤ q ^ (e - d)) :
    ∑ y ∈ A, weight δ C y ≤ 1 / ((q : ℝ) ^ d * (1 - δ)) := by
  have h1δ : 0 < 1 - δ := by linarith
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  refine (sum_weight_le δ hδ0 hδ1 C A).trans ?_
  rw [hY, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : ((q ^ e : ℕ) : ℝ) = (q : ℝ) ^ (e - d) * (q : ℝ) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hde]; push_cast; ring
  have hA' : (A.card : ℝ) ≤ (q : ℝ) ^ (e - d) := by exact_mod_cast hA
  rw [hpow]
  have : (A.card : ℝ) * ((q : ℝ) ^ d * (1 - δ)) ≤ (q : ℝ) ^ (e - d) * ((q : ℝ) ^ d * (1 - δ)) :=
    mul_le_mul_of_nonneg_right hA' (by positivity)
  nlinarith [this]

end prefixBound

end NDCS
