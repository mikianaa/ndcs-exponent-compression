/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 4.1: aligning all previous coordinates

The paper processes the previous coordinates in reverse order, fixing the earlier coordinates and the
independent replacements already made, and applies the one-coordinate alignment at each step. This
file carries out that induction for any measure built stage by stage from kernels, as the distortion
measure of `NDCS/Distortion.lean` is.

**Setting.** `m k` is a measure on the space `Space Ω₀ Y k` after `k` stages, built from `m 0 ≥ 0` by
probability kernels `κ k x` on the new coordinate `Y k`. Each term `ℓ` of the weighted sum is a cylinder:
a nonnegative core factor `core ℓ` on `Ω₀` times indicators of sets `A ℓ i ⊆ Y i`. At stage `i` the set
`A ℓ i` has conditional probability at most `u i (d ℓ i)` given any past, where `u i` is the tail of the
replacement variable `X_i` (supported in `[0, B i)`).

**Statement.** Every indicator `1[x_i ∈ A ℓ i]` may be replaced by `1[X_i ≥ d ℓ i]` with independent
`X_i`, without decreasing the expected positive part of the weighted sum minus a constant. The
replaced expectation `rep` is defined by recursion on the number of stages: each stage multiplies the
current finite mixture by the law of `X_i`.
-/
import NDCS.Alignment
import NDCS.Distortion
import NDCS.Majorize

namespace NDCS

open Finset

section chain

variable {Ω₀ : Type} [Fintype Ω₀] {Y : ℕ → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)]
variable {ι : Type*}

/-- The cylinder function: the core factor times the indicators of `A i` for the first `k` stages. -/
def cyl (f₀ : Ω₀ → ℝ) (A : (i : ℕ) → Finset (Y i)) : (k : ℕ) → Space Ω₀ Y k → ℝ
  | 0 => f₀
  | k + 1 => fun p => cyl f₀ A k p.1 * (if p.2 ∈ A k then 1 else 0)

omit [Fintype Ω₀] [∀ k, Fintype (Y k)] in
theorem cyl_nonneg (f₀ : Ω₀ → ℝ) (hf₀ : ∀ x, 0 ≤ f₀ x) (A : (i : ℕ) → Finset (Y i)) :
    ∀ k x, 0 ≤ cyl f₀ A k x
  | 0, x => hf₀ x
  | k + 1, p => mul_nonneg (cyl_nonneg f₀ hf₀ A k p.1) (by split_ifs <;> norm_num)

variable (m : (k : ℕ) → Space Ω₀ Y k → ℝ) (κ : (k : ℕ) → Space Ω₀ Y k → Y k → ℝ)
variable (u : ℕ → ℕ → ℝ) (B : ℕ → ℕ)
variable (s : Finset ι) (core : ι → Ω₀ → ℝ) (A : ι → (i : ℕ) → Finset (Y i)) (d : ι → ℕ → ℕ)
variable (c : ℝ)

/-- The expectation after replacing the first `K` stages by independent variables, for a finite
mixture `(T, ν)` of weight vectors `W`. -/
noncomputable def rep : (K : ℕ) → {τ : Type} → Finset τ → (τ → ℝ) → (τ → ι → ℝ) → ℝ
  | 0, _, T, ν, W => ∑ x, m 0 x * ∑ j ∈ T, ν j * pos (∑ l ∈ s, W j l * core l x - c)
  | K + 1, _, T, ν, W =>
      rep K (T ×ˢ range (B K)) (fun p => ν p.1 * (u K p.2 - u K (p.2 + 1)))
        (fun p l => W p.1 l * (if d l K ≤ p.2 then 1 else 0))

variable (hm0 : ∀ x, 0 ≤ m 0 x) (hm : ∀ k x y, m (k + 1) (x, y) = m k x * κ k x y)
variable (hκ0 : ∀ k x y, 0 ≤ κ k x y) (hκ1 : ∀ k x, ∑ y, κ k x y = 1)
variable (hanti : ∀ i, Antitone (u i)) (hnn : ∀ i b, 0 ≤ u i b) (hu0 : ∀ i, u i 0 = 1)
variable (hB : ∀ i, u i (B i) = 0)
variable (hcore : ∀ l x, 0 ≤ core l x)
variable (hA : ∀ l ∈ s, ∀ i x, ∑ y ∈ A l i, κ i x y ≤ u i (d l i))

omit [Fintype Ω₀] [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] in
include hm0 hm hκ0 in
theorem m_nonneg : ∀ k x, 0 ≤ m k x
  | 0, x => hm0 x
  | k + 1, p => by
    rw [show p = (p.1, p.2) from rfl, hm]
    exact mul_nonneg (m_nonneg k p.1) (hκ0 k p.1 p.2)

include hm0 hm hκ0 hκ1 hanti hnn hu0 hB hcore hA in
/-- **Alignment of all previous stages.** -/
theorem alignment_chain (K : ℕ) :
    ∀ {τ : Type} (T : Finset τ) (ν : τ → ℝ) (W : τ → ι → ℝ),
      (∀ j ∈ T, 0 ≤ ν j) → (∀ j ∈ T, ∀ l ∈ s, 0 ≤ W j l) →
      ∑ x, m K x * ∑ j ∈ T, ν j * pos (∑ l ∈ s, W j l * cyl (core l) (A l) K x - c)
        ≤ rep m u B s core d c K T ν W := by
  induction K with
  | zero =>
    intro τ T ν W _ _
    exact le_of_eq rfl
  | succ K ih =>
    intro τ T ν W hν hW
    -- expand the last coordinate
    have hsplit : ∑ x : Space Ω₀ Y (K + 1), m (K + 1) x
          * ∑ j ∈ T, ν j * pos (∑ l ∈ s, W j l * cyl (core l) (A l) (K + 1) x - c)
        = ∑ x : Space Ω₀ Y K, m K x * ∑ j ∈ T, ν j * ∑ y, κ K x y
          * pos (0 + ∑ l ∈ s, (W j l * cyl (core l) (A l) K x)
              * (if y ∈ A l K then 1 else 0) - c) := by
      show ∑ p : Space Ω₀ Y K × Y K, _ = _
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      simp only [hm, cyl, zero_add, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro y _
      have : ∀ l, W j l * (cyl (core l) (A l) K x * (if y ∈ A l K then 1 else 0))
          = W j l * cyl (core l) (A l) K x * (if y ∈ A l K then 1 else 0) := fun l => by ring
      simp only [this]
      ring
    rw [hsplit]
    -- align the last coordinate for each past point and each mixture component
    have hstep : ∀ x : Space Ω₀ Y K, ∀ j ∈ T,
        ∑ y, κ K x y * pos (0 + ∑ l ∈ s, (W j l * cyl (core l) (A l) K x)
            * (if y ∈ A l K then 1 else 0) - c)
          ≤ ∑ b ∈ range (B K), (u K b - u K (b + 1))
            * pos (0 + ∑ l ∈ s, (W j l * cyl (core l) (A l) K x)
              * (if d l K ≤ b then 1 else 0) - c) := by
      intro x j hj
      exact alignment_one (κ K x) (hκ0 K x) (hκ1 K x) (u K) (hanti K) (hnn K) (hu0 K) (B K) (hB K)
        s (fun l => W j l * cyl (core l) (A l) K x)
        (fun l hl => mul_nonneg (hW j hj l hl) (cyl_nonneg _ (hcore l) _ K x))
        (fun l => A l K) (fun l => d l K) (fun l hl => hA l hl K x) 0 c
    have hmono : ∑ x : Space Ω₀ Y K, m K x * ∑ j ∈ T, ν j * ∑ y, κ K x y
          * pos (0 + ∑ l ∈ s, (W j l * cyl (core l) (A l) K x)
              * (if y ∈ A l K then 1 else 0) - c)
        ≤ ∑ x : Space Ω₀ Y K, m K x * ∑ j ∈ T, ν j * ∑ b ∈ range (B K), (u K b - u K (b + 1))
            * pos (0 + ∑ l ∈ s, (W j l * cyl (core l) (A l) K x)
              * (if d l K ≤ b then 1 else 0) - c) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (m_nonneg m κ hm0 hm hκ0 K x)
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hstep x j hj) (hν j hj)
    refine hmono.trans (le_of_eq_of_le ?_ (ih _ _ _ ?_ ?_))
    · -- regroup into a mixture over `T × range (B K)`
      apply sum_congr rfl
      intro x _
      congr 1
      rw [sum_product]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      have : ∀ l, W j l * cyl (core l) (A l) K x * (if d l K ≤ b then 1 else 0)
          = W j l * (if d l K ≤ b then 1 else 0) * cyl (core l) (A l) K x := fun l => by ring
      simp only [zero_add, this]
      ring
    · intro p hp
      rw [mem_product] at hp
      exact mul_nonneg (hν _ hp.1) (by linarith [hanti K (Nat.le_succ p.2)])
    · intro p hp l hl
      rw [mem_product] at hp
      exact mul_nonneg (hW _ hp.1 l hl) (by split_ifs <;> norm_num)

end chain

section repEx

variable {Ω₀ : Type} [Fintype Ω₀] {Y : ℕ → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)]
variable {ι : Type*}

/-- The aligned integrand: the indicators `1[d ℓ i ≤ v i]` for `i < K`. -/
noncomputable def alignInd (d : ι → ℕ → ℕ) (l : ι) : (K : ℕ) → (ℕ → ℝ) → ℝ
  | 0, _ => 1
  | K + 1, v => alignInd d l K v * (if ((d l K : ℕ) : ℝ) ≤ v K then 1 else 0)

theorem alignInd_update (d : ι → ℕ → ℕ) (l : ι) (K : ℕ) (c : ℝ) :
    ∀ k, k ≤ K → ∀ v, alignInd d l k (Function.update v K c) = alignInd d l k v
  | 0, _, _ => rfl
  | k + 1, hk, v => by
    simp only [alignInd, Function.update_of_ne (show k ≠ K by omega),
      alignInd_update d l K c k (by omega) v]

variable (m₀ : Ω₀ → ℝ) (u : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (s : Finset ι) (core : ι → Ω₀ → ℝ)
variable (d : ι → ℕ → ℕ) (c : ℝ)

/-- The law of the replacement variables: point masses `u i b - u i (b+1)` at `b < B i`. -/
def lawX (u : ℕ → ℕ → ℝ) (i b : ℕ) : ℝ := u i b - u i (b + 1)

omit [∀ k, DecidableEq (Y k)] in
/-- **`rep` is an expectation over independent replacement variables.** -/
theorem rep_eq_Ex (m : (k : ℕ) → Space Ω₀ Y k → ℝ) (hm0 : m 0 = m₀) (v₀ : ℕ → ℝ) :
    ∀ (K : ℕ) {τ : Type} (T : Finset τ) (ν : τ → ℝ) (W : τ → ι → ℝ),
      rep m u B s core d c K T ν W
        = ∑ x, m₀ x * ∑ j ∈ T, ν j * Ex (lawX u) B (fun _ b => (b : ℝ)) K
            (fun v => pos (∑ l ∈ s, W j l * alignInd d l K v * core l x - c)) v₀
  | 0, τ, T, ν, W => by
    rw [rep.eq_def]
    simp only [Ex, alignInd, mul_one, hm0]
    rfl
  | K + 1, τ, T, ν, W => by
    rw [rep.eq_def]
    simp only
    rw [rep_eq_Ex m hm0 v₀ K]
    apply sum_congr rfl
    intro x _
    congr 1
    rw [sum_product]
    apply sum_congr rfl
    intro j _
    simp only [Ex, mul_sum]
    apply sum_congr rfl
    intro b _
    rw [Ex_update (lawX u) B (fun _ b => (b : ℝ)) _ K (b : ℝ) K le_rfl v₀]
    simp only [lawX]
    rw [mul_assoc]
    congr 2
    apply congrArg (fun f => Ex (lawX u) B (fun _ b => (b : ℝ)) K f v₀)
    funext v
    congr 1
    congr 1
    apply sum_congr rfl
    intro l _
    simp only [alignInd, Function.update_self, alignInd_update d l K (b : ℝ) K le_rfl v]
    have : ((d l K : ℕ) : ℝ) ≤ (b : ℝ) ↔ d l K ≤ b := Nat.cast_le
    by_cases h : d l K ≤ b
    · simp [h]
    · simp [h]

end repEx

end NDCS
