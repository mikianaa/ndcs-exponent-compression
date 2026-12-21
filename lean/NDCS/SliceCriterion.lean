/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 4: from a covering family on the coordinates to "total cost ≥ 1"

This file is the glue of ROADMAP item 2. It packages the distortion construction
(`NDCS/Distortion.lean`), the alignment of the previous stages (`NDCS/AlignChain.lean`,
`NDCS/StageChain.lean`) and the CRT bridge (`NDCS/CRTBridge.lean`) into one abstract statement:
a covering family of classes on the product of a core space and the stage coordinates forces
`1 ≤ (initial core-only mass) + ∑_k (aligned expected hit at stage k)`.
Contrapositively (paper, Section 4, end of the first paragraph of the comparison): *a total below one
rules out coverage*.

## The data

* `Ω₀` is a finite core with a probability `μ₀` (in the paper: independent uniform choices of the
  digits of the core coordinates, possibly restricted to a slice or grid).
* `Y k` (`k < K`) are the stage coordinates (in the paper: the residues modulo `q_k ^ e_k` for the
  primes `q_k` exposed in increasing order). We only need `|Y k| = q k ^ e k`.
* A class (`SClass`) consists of
  - `stage : Option ℕ`: `none` for a core-only class, `some k` for a class processed at stage `k`
    (in the paper: the class's largest noncore prime is `q_k`);
  - `F : Finset Ω₀`: its condition on the core;
  - `A i : Finset (Y i)`: its condition on stage `i`. For a class at stage `k` the sets `A i`,
    `i < k`, are the prefix conditions of the earlier stages, `A k` is the prefix set at stage `k`,
    and in the intended use `A i = univ` for `i > k` (no condition);
  - `d i`: the depth of the prefix condition at stage `i` (in the paper the exponent of `q_i` in the
    modulus). Validity (`hpre` below) asks `d i ≤ e i` and `|A i| ≤ q_i ^ (e_i - d_i)` for `i ≤ k`,
    which holds for a residue condition modulo `q_i ^ d_i` on `Fin (q_i ^ e_i)`.
* A point `x` of `Space Ω₀ Y K` lies in a class when `inCyl F A K x`: its core is in `F` and its
  `i`-th coordinate is in `A i` for each `i < K`.
* The covered part at stage `k` given the past `x` is `coverAt I cls k x`, the union of `A k` over the
  stage-`k` classes whose cylinder over the core and the earlier stages contains `x`.

## The results

* `no_unc`: coverage of `Space Ω₀ Y K` by the family (all stages `< K`) leaves no point uncovered
  in the sense of the distortion construction (`Unc`), with initial uncovered set the complement of
  the core-only union.
* `slice_criterion`: `1 - μ₀(core-only union) ≤ ∑_{k<K} stageHit k`.
* `slice_criterion_aligned`: with the replacement tails
  `u_i(0) = 1`, `u_i(b) = a_i / q_i^(b-1)` for `1 ≤ b ≤ e_i`, `u_i(b) = 0` for `b > e_i`,
  `a_i = 1 / (q_i (1 - δ_i))` (`tailU`),
  `1 ≤ μ₀(core-only union) + ∑_{k<K} rep(...) / (1 - δ_k)`, where `rep` is the expectation of
  `(∑_ℓ w_ℓ 1[class ℓ active after alignment] - δ_k)₊` over independent replacement variables
  (`NDCS.rep_eq_Ex`), the sum running over the stage-`k` classes with `w_ℓ = |A_ℓ k| / |Y k|`.
* `slice_criterion_pow`: the same with the paper's weights `w_ℓ = q_k^{-b_ℓ}`, `b_ℓ = d_ℓ k`
  (via the monotonicity `rep_mono` of `rep` in the weights). This is the form that the case
  envelopes use: after alignment, terms with the same key are grouped with `NDCS.sum_le_count_div`,
  and `NDCS.hit_eq_phi` turns the stage term into `E φ_q(F)`.
* `cover_space`: the CRT bridge. A family of residue classes `b_i (mod n_i)` covering `ℤ` gives a
  family covering `Space Ω₀ Y K`, where class `i` has core condition `crtF` (the core residues agree
  with `b_i` modulo `p^{v_p(n_i)}` for the core primes `p`) and stage conditions `crtA` (the residue at
  stage `k` agrees with `b_i` modulo `q_k^{v_{q_k}(n_i)}`). Core and stage residues are read through
  arbitrary maps `coreRes`, `res`, so slices (fixed digits) are covered by restricting `Ω₀`.
  No hypothesis that the moduli factor over the core and stage primes is needed for coverage: extra
  primes only enlarge the projected classes. (The factorization is used downstream to assign the
  stage and to prove the prefix-size hypothesis.)

## Downstream use

Each case of the paper instantiates `Ω₀`, `μ₀`, `Y`, `δ` (`δ_q = t / (2P)`), and the family
`cls` from the routed list (Section 3), proves `hpre` from the moduli, and coverage from
`cover_space` (after the normal-form reductions). Then `slice_criterion_pow` reduces "no NDCS" to
bounding each stage term by `E φ_q(F)` and the certified sum being `< 1`.

All hypotheses are satisfiable in the intended use: `δ_k = t/(2P) ∈ [0, 1/2]` and `q_k ≥ 2` give
`1 ≤ q_k (1 - δ_k)`; `Y k = Fin (q_k ^ e_k)` is nonempty with the right cardinality.
-/
import NDCS.StageChain
import NDCS.CRTBridge

namespace NDCS

namespace Slice

open Finset

/-! ## Class data and cylinders -/

/-- A class of the sliced family: its stage (`none` = core-only), core condition `F`, stage
conditions `A i` and their depths `d i`. -/
structure SClass (Ω₀ : Type) (Y : ℕ → Type) where
  /-- `none` for a core-only class, `some k` for a class processed at stage `k`. -/
  stage : Option ℕ
  /-- The condition on the core. -/
  F : Finset Ω₀
  /-- The condition on stage `i`. -/
  A : (i : ℕ) → Finset (Y i)
  /-- The depth of the prefix condition at stage `i`. -/
  d : ℕ → ℕ

variable {Ω₀ : Type} {Y : ℕ → Type}

/-- Membership in the cylinder `F × A 0 × ⋯ × A (k-1)`. -/
def inCyl (F : Finset Ω₀) (A : (i : ℕ) → Finset (Y i)) : (k : ℕ) → Space Ω₀ Y k → Prop
  | 0 => fun x => x ∈ F
  | k + 1 => fun p => inCyl F A k p.1 ∧ p.2 ∈ A k

open Classical in
/-- The indicator of a finite set of core points. -/
noncomputable def ind (F : Finset Ω₀) (ω : Ω₀) : ℝ := if ω ∈ F then 1 else 0

theorem ind_01 (F : Finset Ω₀) (ω : Ω₀) : ind F ω = 0 ∨ ind F ω = 1 := by
  unfold ind; split_ifs <;> simp

theorem ind_nonneg (F : Finset Ω₀) (ω : Ω₀) : 0 ≤ ind F ω := by
  unfold ind; split_ifs <;> norm_num

variable [∀ k, DecidableEq (Y k)]

open Classical in
/-- The cylinder function of `NDCS.AlignChain` with the core indicator is the indicator of the
cylinder. -/
theorem cyl_ind (F : Finset Ω₀) (A : (i : ℕ) → Finset (Y i)) :
    ∀ k x, cyl (ind F) A k x = if inCyl F A k x then 1 else 0
  | 0, x => by
    show ind F x = _
    by_cases h : x ∈ F
    · rw [if_pos (show inCyl F A 0 x from h)]; unfold ind; exact if_pos h
    · rw [if_neg (show ¬ inCyl F A 0 x from h)]; unfold ind; exact if_neg h
  | k + 1, p => by
    simp only [cyl, inCyl]
    rw [cyl_ind F A k p.1]
    by_cases h1 : inCyl F A k p.1 <;> by_cases h2 : p.2 ∈ A k <;> simp [h1, h2]

variable {ι : Type*}

/-- Some core-only class of the family contains the core point `ω`. -/
def coreCov (I : Finset ι) (cls : ι → SClass Ω₀ Y) (ω : Ω₀) : Prop :=
  ∃ l ∈ I, (cls l).stage = none ∧ ω ∈ (cls l).F

open Classical in
/-- The `μ₀`-mass of the core-only union. -/
noncomputable def coreMass [Fintype Ω₀] (μ₀ : Ω₀ → ℝ) (I : Finset ι) (cls : ι → SClass Ω₀ Y) : ℝ :=
  ∑ ω, if coreCov I cls ω then μ₀ ω else 0

open Classical in
/-- The part of stage `k` covered given the past `x`: the union of the sets `A k` of the stage-`k`
classes whose cylinder contains `x`. -/
noncomputable def coverAt (I : Finset ι) (cls : ι → SClass Ω₀ Y) (k : ℕ) (x : Space Ω₀ Y k) :
    Finset (Y k) :=
  (I.filter (fun l => (cls l).stage = some k ∧ inCyl (cls l).F (cls l).A k x)).biUnion
    (fun l => (cls l).A k)

/-- The effective depth used in the alignment: the given depth at the earlier stages of a staged
class, and `0` (no condition) elsewhere. -/
def effD (c : SClass Ω₀ Y) (i : ℕ) : ℕ :=
  match c.stage with
  | some k => if i < k then c.d i else 0
  | none => 0

omit [∀ k, DecidableEq (Y k)] in
theorem effD_of_stage {c : SClass Ω₀ Y} {k : ℕ} (h : c.stage = some k) (i : ℕ) :
    effD c i = if i < k then c.d i else 0 := by
  simp [effD, h]

/-! ## Coverage leaves nothing uncovered -/

section unc

variable (I : Finset ι) (cls : ι → SClass Ω₀ Y)

/-- Points not yet covered avoid every class processed so far. -/
theorem unc_not_in :
    ∀ k x, Unc (fun ω => ¬ coreCov I cls ω) (coverAt I cls) k x →
      ∀ l ∈ I, ((cls l).stage = none ∨ ∃ s < k, (cls l).stage = some s) →
        ¬ inCyl (cls l).F (cls l).A k x
  | 0, x, hx, l, hl, hst, hin => by
    rcases hst with h | ⟨s, hs, _⟩
    · exact hx ⟨l, hl, h, hin⟩
    · omega
  | k + 1, p, hx, l, hl, hst, hin => by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hin1, hin2⟩ := hin
    rcases hst with h | ⟨s, hs, hsl⟩
    · exact unc_not_in k p.1 hx1 l hl (Or.inl h) hin1
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | rfl
      · exact unc_not_in k p.1 hx1 l hl (Or.inr ⟨s, hs', hsl⟩) hin1
      · apply hx2
        classical
        unfold coverAt
        exact mem_biUnion.mpr ⟨l, mem_filter.mpr ⟨hl, hsl, hin1⟩, hin2⟩

/-- **Coverage leaves nothing uncovered.** If the family covers `Space Ω₀ Y K` and all its stages are
below `K`, no point is uncovered after `K` stages. -/
theorem no_unc (K : ℕ) (hstage : ∀ l ∈ I, ∀ s, (cls l).stage = some s → s < K)
    (hcov : ∀ x : Space Ω₀ Y K, ∃ l ∈ I, inCyl (cls l).F (cls l).A K x) :
    ∀ x, ¬ Unc (fun ω => ¬ coreCov I cls ω) (coverAt I cls) K x := by
  intro x hx
  obtain ⟨l, hl, hin⟩ := hcov x
  refine unc_not_in I cls K x hx l hl ?_ hin
  rcases h : (cls l).stage with _ | s
  · exact Or.inl rfl
  · exact Or.inr ⟨s, hstage l hl s h, rfl⟩

end unc

/-! ## The criterion -/

section criterion

variable [Fintype Ω₀] [∀ k, Fintype (Y k)] [∀ k, Nonempty (Y k)]
variable (μ₀ : Ω₀ → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hμ1 : ∑ x, μ₀ x = 1)
variable (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k ∧ δ k < 1)
variable (I : Finset ι) (cls : ι → SClass Ω₀ Y) (K : ℕ)
variable (hstage : ∀ l ∈ I, ∀ s, (cls l).stage = some s → s < K)
variable (hcov : ∀ x : Space Ω₀ Y K, ∃ l ∈ I, inCyl (cls l).F (cls l).A K x)

include hμ₀ hμ1 hδ hstage hcov in
/-- **Slice criterion.** The mass outside the core-only union is at most the sum of the expected
hits of the stages. -/
theorem slice_criterion :
    1 - coreMass μ₀ I cls ≤ ∑ k ∈ range K, stageHit μ₀ (coverAt I cls) δ k := by
  classical
  have h := distortion_criterion μ₀ (fun ω => ¬ coreCov I cls ω) (coverAt I cls) δ hμ₀ hδ K
    (no_unc I cls K hstage hcov)
  refine le_of_eq_of_le ?_ h
  unfold uncMass coreMass
  rw [← hμ1, ← sum_sub_distrib]
  apply sum_congr rfl
  intro ω _
  by_cases hc : coreCov I cls ω
  · rw [if_pos hc, if_neg (show ¬ Unc (fun ω => ¬ coreCov I cls ω) (coverAt I cls) 0 ω from
      fun h => h hc)]
    ring
  · rw [if_neg hc, if_pos (show Unc (fun ω => ¬ coreCov I cls ω) (coverAt I cls) 0 ω from hc),
      sub_zero]
    rfl

/-! ### The replacement tails -/

/-- The replacement tail at a stage with prime `q`, exponent `e` and point mass bound `a`:
`1` at `0`, `a / q^(b-1)` for `1 ≤ b ≤ e`, and `0` beyond `e`. -/
noncomputable def tailU (a : ℝ) (q e : ℕ) (b : ℕ) : ℝ :=
  if b = 0 then 1 else if b ≤ e then a / (q : ℝ) ^ (b - 1) else 0

omit [Fintype Ω₀] [∀ k, Fintype (Y k)] [∀ k, Nonempty (Y k)] [∀ k, DecidableEq (Y k)] in
theorem tailU_nonneg (a : ℝ) (ha : 0 ≤ a) (q e b : ℕ) : 0 ≤ tailU a q e b := by
  unfold tailU; split_ifs
  · norm_num
  · exact div_nonneg ha (by positivity)
  · norm_num

omit [Fintype Ω₀] [∀ k, Fintype (Y k)] [∀ k, Nonempty (Y k)] [∀ k, DecidableEq (Y k)] in
theorem tailU_antitone (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (q e : ℕ) (hq : 1 ≤ q) :
    Antitone (tailU a q e) := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  intro b b' hbb
  have hb'1 : ∀ c, a / (q : ℝ) ^ c ≤ a := fun c =>
    div_le_self ha0 (one_le_pow₀ hqr)
  unfold tailU
  by_cases hb' : b' = 0
  · have : b = 0 := by omega
    simp [hb', this]
  by_cases hb : b = 0
  · simp only [hb, if_true, hb', if_false]
    split_ifs
    · exact (hb'1 _).trans ha1
    · norm_num
  simp only [hb, hb', if_false]
  by_cases he' : b' ≤ e
  · rw [if_pos he', if_pos (le_trans hbb he')]
    apply div_le_div_of_nonneg_left ha0 (by positivity)
    exact pow_le_pow_right₀ hqr (by omega)
  · rw [if_neg he']
    split_ifs
    · positivity
    · exact le_rfl

omit [Fintype Ω₀] [∀ k, Fintype (Y k)] [∀ k, Nonempty (Y k)] [∀ k, DecidableEq (Y k)] in
theorem tailU_zero (a : ℝ) (q e : ℕ) : tailU a q e 0 = 1 := by simp [tailU]

omit [Fintype Ω₀] [∀ k, Fintype (Y k)] [∀ k, Nonempty (Y k)] [∀ k, DecidableEq (Y k)] in
theorem tailU_top (a : ℝ) (q e : ℕ) : tailU a q e (e + 1) = 0 := by simp [tailU]

/-- The paper's `a_i = 1 / (q_i (1 - δ_i))`. -/
noncomputable def aq (q : ℕ → ℕ) (δ : ℕ → ℝ) (i : ℕ) : ℝ := 1 / ((q i : ℝ) * (1 - δ i))

/-- The replacement tails `u_i = tailU a_i q_i e_i`. -/
noncomputable def uTail (q e : ℕ → ℕ) (δ : ℕ → ℝ) (i : ℕ) : ℕ → ℝ := tailU (aq q δ i) (q i) (e i)

/-! ### The prefix bound for the classes -/

variable (q e : ℕ → ℕ) (hq : ∀ i, 1 ≤ q i) (hY : ∀ i, Fintype.card (Y i) = q i ^ e i)
variable (hqδ : ∀ i, 1 ≤ (q i : ℝ) * (1 - δ i))
variable (hpre : ∀ l ∈ I, ∀ k, (cls l).stage = some k → ∀ i ≤ k,
  (cls l).d i ≤ e i ∧ ((cls l).A i).card ≤ q i ^ (e i - (cls l).d i))

omit [Fintype Ω₀] in
include hδ hq hY hpre in
/-- Every class at stage `k` has, at every stage `i`, conditional probability at most the tail at its
effective depth. -/
theorem class_weight_le (k : ℕ) (C : (k : ℕ) → Space Ω₀ Y k → Finset (Y k)) :
    ∀ l ∈ I.filter (fun l => (cls l).stage = some k), ∀ i (x : Space Ω₀ Y i),
      ∑ y ∈ (cls l).A i, weight (δ i) (C i x) y ≤ uTail q e δ i (effD (cls l) i) := by
  intro l hl i x
  rw [mem_filter] at hl
  rw [effD_of_stage hl.2]
  have hδ0 := (hδ i).1
  have hδ1 := (hδ i).2
  have htot : ∑ y ∈ (cls l).A i, weight (δ i) (C i x) y ≤ 1 := by
    rw [← sum_weight (δ i) (C i x) hδ0 hδ1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun y _ _ => weight_nonneg _ _ hδ0 hδ1 y)
  by_cases hik : i < k
  · rw [if_pos hik]
    rcases Nat.eq_zero_or_pos ((cls l).d i) with h0 | hpos
    · rw [h0]; unfold uTail; rw [tailU_zero]; exact htot
    · obtain ⟨hde, hcard⟩ := hpre l hl.1 k hl.2 i hik.le
      have hw := prefix_weight_le (δ i) hδ0 hδ1 (C i x) ((cls l).A i) (q i) (e i) ((cls l).d i)
        (hq i) (hY i) hde hcard
      refine hw.trans (le_of_eq ?_)
      unfold uTail tailU aq
      rw [if_neg (by omega), if_pos hde]
      obtain ⟨d', hd'⟩ : ∃ d', (cls l).d i = d' + 1 := ⟨(cls l).d i - 1, by omega⟩
      rw [hd', Nat.add_sub_cancel, pow_succ]
      have hqr : (0 : ℝ) < q i := by exact_mod_cast hq i
      have h1δ : (0 : ℝ) < 1 - δ i := by linarith
      field_simp
  · rw [if_neg hik]; unfold uTail; rw [tailU_zero]; exact htot

/-! ### The aligned criterion -/

include hμ₀ hμ1 hδ hstage hcov hq hY hqδ hpre in
/-- **Aligned slice criterion.** Coverage forces
`1 ≤ μ₀(core-only union) + ∑_{k<K} rep_k / (1 - δ_k)`, where `rep_k` is the aligned expectation of
`(∑_ℓ w_ℓ 1[ℓ active] - δ_k)₊` over the stage-`k` classes, with `w_ℓ = |A_ℓ k| / |Y k|` and the
replacement tails `uTail`. -/
theorem slice_criterion_aligned :
    1 ≤ coreMass μ₀ I cls + ∑ k ∈ range K,
      rep (mu μ₀ (coverAt I cls) δ) (uTail q e δ) (fun i => e i + 1)
        (I.filter (fun l => (cls l).stage = some k)) (fun l => ind (cls l).F)
        (fun l => effD (cls l)) (δ k) k ({()} : Finset Unit) (fun _ => 1)
        (fun _ l => (((cls l).A k).card : ℝ) / Fintype.card (Y k)) / (1 - δ k) := by
  have h := slice_criterion μ₀ hμ₀ hμ1 δ hδ I cls K hstage hcov
  have h2 : ∑ k ∈ range K, stageHit μ₀ (coverAt I cls) δ k ≤ ∑ k ∈ range K,
      rep (mu μ₀ (coverAt I cls) δ) (uTail q e δ) (fun i => e i + 1)
        (I.filter (fun l => (cls l).stage = some k)) (fun l => ind (cls l).F)
        (fun l => effD (cls l)) (δ k) k ({()} : Finset Unit) (fun _ => 1)
        (fun _ l => (((cls l).A k).card : ℝ) / Fintype.card (Y k)) / (1 - δ k) := by
    apply sum_le_sum
    intro k _
    have ha0 : ∀ i, 0 ≤ aq q δ i := fun i => by
      unfold aq; have := hqδ i; positivity
    have ha1 : ∀ i, aq q δ i ≤ 1 := fun i => by
      unfold aq; rw [div_le_one (by linarith [hqδ i])]; exact hqδ i
    apply stageHit_le_rep μ₀ hμ₀ (coverAt I cls) δ hδ (uTail q e δ) (fun i => e i + 1)
      (fun i => tailU_antitone _ (ha0 i) (ha1 i) _ _ (hq i))
      (fun i b => tailU_nonneg _ (ha0 i) _ _ _)
      (fun i => tailU_zero _ _ _)
      (fun i => tailU_top _ _ _)
      _ (fun l => ind (cls l).F) (fun l x => ind_01 _ x) (fun l => (cls l).A)
      (fun l => effD (cls l))
      (class_weight_le δ hδ I cls q e hq hY hpre k (coverAt I cls)) k (fun l => (cls l).A k)
    intro x y hy
    classical
    unfold coverAt at hy
    obtain ⟨l, hl, hyl⟩ := mem_biUnion.mp hy
    rw [mem_filter] at hl
    refine ⟨l, mem_filter.mpr ⟨hl.1, hl.2.1⟩, ?_, hyl⟩
    rw [cyl_ind, if_pos hl.2.2]
  linarith

end criterion

/-! ## Monotonicity of `rep` in the weights -/

section repMono

variable [Fintype Ω₀] [∀ k, Fintype (Y k)]

omit [∀ k, DecidableEq (Y k)] in
/-- `rep` is monotone in the weights. -/
theorem rep_mono (m : (k : ℕ) → Space Ω₀ Y k → ℝ) (hm : ∀ x, 0 ≤ m 0 x) (u : ℕ → ℕ → ℝ)
    (B : ℕ → ℕ) (hanti : ∀ i, Antitone (u i)) (s : Finset ι) (core : ι → Ω₀ → ℝ)
    (hcore : ∀ l x, 0 ≤ core l x) (d : ι → ℕ → ℕ) (c : ℝ) :
    ∀ (K : ℕ) {τ : Type} (T : Finset τ) (ν : τ → ℝ) (W W' : τ → ι → ℝ),
      (∀ j ∈ T, 0 ≤ ν j) → (∀ j ∈ T, ∀ l ∈ s, W j l ≤ W' j l) →
      rep m u B s core d c K T ν W ≤ rep m u B s core d c K T ν W'
  | 0, τ, T, ν, W, W', hν, hW => by
    simp only [rep]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hm x)
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (hν j hj)
    apply max_le_max _ le_rfl
    apply sub_le_sub_right
    apply sum_le_sum
    intro l hl
    exact mul_le_mul_of_nonneg_right (hW j hj l hl) (hcore l x)
  | K + 1, τ, T, ν, W, W', hν, hW => by
    simp only [rep]
    apply rep_mono m hm u B hanti s core hcore d c K
    · intro p hp
      rw [mem_product] at hp
      exact mul_nonneg (hν _ hp.1) (by linarith [hanti K (Nat.le_succ p.2)])
    · intro p hp l hl
      rw [mem_product] at hp
      exact mul_le_mul_of_nonneg_right (hW _ hp.1 l hl) (by split_ifs <;> norm_num)

end repMono

/-! ## The criterion with the paper's weights `q^{-b}` -/

section powWeights

variable [Fintype Ω₀] [∀ k, Fintype (Y k)] [∀ k, Nonempty (Y k)]
variable (μ₀ : Ω₀ → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hμ1 : ∑ x, μ₀ x = 1)
variable (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k ∧ δ k < 1)
variable (I : Finset ι) (cls : ι → SClass Ω₀ Y) (K : ℕ)
variable (hstage : ∀ l ∈ I, ∀ s, (cls l).stage = some s → s < K)
variable (hcov : ∀ x : Space Ω₀ Y K, ∃ l ∈ I, inCyl (cls l).F (cls l).A K x)
variable (q e : ℕ → ℕ) (hq : ∀ i, 1 ≤ q i) (hY : ∀ i, Fintype.card (Y i) = q i ^ e i)
variable (hqδ : ∀ i, 1 ≤ (q i : ℝ) * (1 - δ i))
variable (hpre : ∀ l ∈ I, ∀ k, (cls l).stage = some k → ∀ i ≤ k,
  (cls l).d i ≤ e i ∧ ((cls l).A i).card ≤ q i ^ (e i - (cls l).d i))

include hμ₀ hμ1 hδ hstage hcov hq hY hqδ hpre in
/-- **Slice criterion with the paper's weights.** Coverage forces
`1 ≤ μ₀(core-only union) + ∑_{k<K} rep_k / (1 - δ_k)` where the stage-`k` class `ℓ` has weight
`q_k^{-b_ℓ}`, `b_ℓ = d_ℓ k` its exponent at `q_k`. -/
theorem slice_criterion_pow :
    1 ≤ coreMass μ₀ I cls + ∑ k ∈ range K,
      rep (mu μ₀ (coverAt I cls) δ) (uTail q e δ) (fun i => e i + 1)
        (I.filter (fun l => (cls l).stage = some k)) (fun l => ind (cls l).F)
        (fun l => effD (cls l)) (δ k) k ({()} : Finset Unit) (fun _ => 1)
        (fun _ l => 1 / (q k : ℝ) ^ (cls l).d k) / (1 - δ k) := by
  have h := slice_criterion_aligned μ₀ hμ₀ hμ1 δ hδ I cls K hstage hcov q e hq hY hqδ hpre
  refine h.trans (add_le_add le_rfl (sum_le_sum fun k _ => ?_))
  apply div_le_div_of_nonneg_right _ (by linarith [(hδ k).2])
  apply rep_mono _ (fun x => hμ₀ x) _ _
    (fun i => tailU_antitone _ (by unfold aq; have := hqδ i; positivity)
      (by unfold aq; rw [div_le_one (by linarith [hqδ i])]; exact hqδ i) _ _ (hq i))
    _ _ (fun l x => ind_nonneg _ x)
  · intro j _; norm_num
  · intro j _ l hl
    rw [mem_filter] at hl
    obtain ⟨hde, hcard⟩ := hpre l hl.1 k hl.2 k le_rfl
    have hqr : (0 : ℝ) < q k := by exact_mod_cast hq k
    rw [hY k, div_le_div_iff₀ (by exact_mod_cast pow_pos (hq k) _) (pow_pos hqr _), one_mul]
    have hc : (((cls l).A k).card : ℝ) ≤ (q k : ℝ) ^ (e k - (cls l).d k) := by
      exact_mod_cast hcard
    have hpow : ((q k ^ e k : ℕ) : ℝ) = (q k : ℝ) ^ (e k - (cls l).d k) * (q k : ℝ) ^ (cls l).d k := by
      rw [← pow_add, Nat.sub_add_cancel hde]; push_cast; ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

end powWeights

/-! ## From coverage of `ℤ` to coverage of the coordinates -/

section crt

variable (coreRes : Ω₀ → ℕ → ℕ) (cs : Finset ℕ) (q : ℕ → ℕ) (res : (k : ℕ) → Y k → ℕ)

/-- The residues of a point: the core residues at the core primes, overwritten at `q k` by the
residue of the `k`-th stage coordinate. -/
def resVec : (k : ℕ) → Space Ω₀ Y k → ℕ → ℕ
  | 0 => fun ω => coreRes ω
  | k + 1 => fun p => Function.update (resVec k p.1) (q k) (res k p.2)

variable [Fintype Ω₀] [∀ k, Fintype (Y k)]

open Classical in
/-- The core condition of the class `b (mod n)`. -/
noncomputable def crtF (n : ℕ) (b : ℤ) : Finset Ω₀ :=
  univ.filter (fun ω => ∀ p ∈ cs, (coreRes ω p : ℤ) ≡ b [ZMOD ((p ^ n.factorization p : ℕ) : ℤ)])

open Classical in
/-- The stage-`k` condition of the class `b (mod n)`. -/
noncomputable def crtA (n : ℕ) (b : ℤ) (k : ℕ) : Finset (Y k) :=
  univ.filter (fun y => (res k y : ℤ) ≡ b [ZMOD ((q k ^ n.factorization (q k) : ℕ) : ℤ)])

omit [∀ k, DecidableEq (Y k)] in
theorem inCyl_of_res (n : ℕ) (b : ℤ) (K : ℕ) (hcs : ∀ k < K, q k ∉ cs)
    (hinj : ∀ j < K, ∀ k < K, q j = q k → j = k) :
    ∀ k ≤ K, ∀ x : Space Ω₀ Y k,
      (∀ p ∈ cs ∪ (range k).image q,
        (resVec coreRes q res k x p : ℤ) ≡ b [ZMOD ((p ^ n.factorization p : ℕ) : ℤ)]) →
      inCyl (crtF coreRes cs n b) (crtA q res n b) k x
  | 0, _, x, h => by
    classical
    have key : ∀ ω : Ω₀, (∀ p ∈ cs,
        (coreRes ω p : ℤ) ≡ b [ZMOD ((p ^ n.factorization p : ℕ) : ℤ)]) →
        ω ∈ crtF coreRes cs n b := fun ω hω => by
      unfold crtF; rw [mem_filter]; exact ⟨mem_univ _, hω⟩
    exact key x (fun p hp => h p (mem_union_left _ hp))
  | k + 1, hk, x, h => by
    classical
    refine ⟨inCyl_of_res n b K hcs hinj k (by omega) x.1 ?_, ?_⟩
    · intro p hp
      have hpk : p ≠ q k := by
        rintro rfl
        rcases mem_union.mp hp with hp | hp
        · exact hcs k (by omega) hp
        · obtain ⟨j, hj, hjq⟩ := mem_image.mp hp
          have := hinj j (by simp at hj; omega) k (by omega) hjq
          simp at hj; omega
      have := h p (by
        rcases mem_union.mp hp with hp | hp
        · exact mem_union_left _ hp
        · refine mem_union_right _ ?_
          obtain ⟨j, hj, hjq⟩ := mem_image.mp hp
          exact mem_image.mpr ⟨j, by simp at hj ⊢; omega, hjq⟩)
      simpa [resVec, Function.update_of_ne hpk] using this
    · simp only [crtA, mem_filter, mem_univ, true_and]
      have := h (q k) (mem_union_right _ (mem_image.mpr ⟨k, by simp, rfl⟩))
      simpa [resVec] using this

omit [∀ k, DecidableEq (Y k)] in
/-- **CRT bridge to the coordinates.** If the classes `b_i (mod n_i)`, `i ∈ I`, cover `ℤ`, then the
cylinders `crtF × ∏ crtA` cover `Space Ω₀ Y K`, provided the core primes and the stage primes
`q 0, …, q (K-1)` are distinct primes. -/
theorem cover_space {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (hcov : CoversFam I n b)
    (K : ℕ) (hcsP : ∀ p ∈ cs, p.Prime) (hqP : ∀ k < K, (q k).Prime) (hcs : ∀ k < K, q k ∉ cs)
    (hinj : ∀ j < K, ∀ k < K, q j = q k → j = k) (x : Space Ω₀ Y K) :
    ∃ i ∈ I, inCyl (crtF coreRes cs (n i) (b i)) (crtA q res (n i) (b i)) K x := by
  classical
  have hP : ∀ p ∈ cs ∪ (range K).image q, p.Prime := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hcsP p hp
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
      exact hqP j (by simpa using hj)
  obtain ⟨i, hi, hr⟩ := cover_tuple I n b hcov (cs ∪ (range K).image q) hP
    (fun p => I.sup (fun i => (n i).factorization p))
    (fun i hi p _ => le_sup (f := fun i => (n i).factorization p) hi) (resVec coreRes q res K x)
  exact ⟨i, hi, inCyl_of_res coreRes cs q res (n i) (b i) K hcs hinj K le_rfl x hr⟩

end crt

end Slice

end NDCS
