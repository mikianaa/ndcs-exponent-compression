/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 5: the probabilistic glue for the grid cases (without caps)

This file chains the comparison of Section 4 with the counts of Section 5 for the grid cases (one small
centre `5t, 5f, 7f, 7n, 7m`, two centres `57, 511, 5g, 7g, gg`, the `3,5` grids). It proves:

> **`grid_criterion`.** For a covering family of classes on a grid slice satisfying the abstract grid
> hypotheses `GridHyp`,
> `1 ≤ coreMass + ∑_{k<K} E_I E_{Y} φ_{q_k}(H(I) ∏_{i<k} 2^{Y_i})`,

i.e. `1 ≤ (core-only charge) + ∑_k E_rows E φ_{q_k}(h_row 2^{J'})` with `J' = ∑_{i<k} Y_i`.
Contrapositively a certified total below one excludes coverage, and the right side is in the form
evaluated by the certificate program `NDCS.GridCert` (see `NDCS/GridCaseCert.lean` for the bridge to
`GridCert.exactGo`).

## The data (paper, Sections 4 and 5)

* The core is `Space Unit Rc nC`: the remaining digits at the core positions `i < nC`, `r_i = |Rc i|`,
  with the uniform product measure `mCore` (`NDCS/GridCaseCore.lean`).
* The stages `k < K` have prime `q k`, exponent bound `e k` (the coordinate `Y k` has `q_k^{e_k}`
  points), `P k ∈ {q_k, q_k - 1}` and `t k ≤ P k`. The distortion parameter is `δ_k = t_k / (2 P_k)`
  (`deltaS`) and `a_k = 1 / (q_k (1 - δ_k)) = 2P_k/(q_k D_k)` (`Slice.aq`).
* The classes `cls l`, `l ∈ I`, are `Slice.SClass`es: a stage (or core-only), a core condition `F`,
  stage conditions `A i` with depths `d i` (the exponent of `q_i` in the modulus).
* The grid structure: each staged class has a core part `cpart l` (the core positions of its modulus)
  and a core condition which is a cylinder with at most one digit at each position of its core part
  (`core_cyl`, `core_digit`), and a key `key l` (its list and its factor `m` without `q_k`). Classes
  with the same key share their exponents at the earlier stages and their core part (`key_prev`) and
  have distinct exponents at their own stage (`key_exp`).
* The count (`count`): at stage `k`, given core indicators `βc ∈ {0,1}` and exponent bounds `β` at the
  earlier stages, the number of keys having a class with `d i ≤ β_i` for `i < k` and `βc_c = 1` on its
  core part is at most `H(βc) ∏_{i<k} (1 + β_i)`, with `H(I) = 1 + ∑_{S ∈ parts} m_S ∏_{c ∈ S} I_c`
  (`Hr`). This is exactly what `NDCS.envelope_lists` (`NDCS/GridEnvelope.lean`) provides from the
  moduli: every modulus at stage `q` is `(core part)·(ordinary part)·q^b`, at most `m_S` lists contain
  a given modulus with core part `S`, and the ordinary exponents are bounded by `β`. Later rounds
  instantiate `count` per case from `NDCS/TernarySlice.lean`, `NDCS/Routing.lean`, `NDCS/Grid35.lean`.
* The exponent bound `e_i ≤ 1` when `P_i = q_i` (primes `≤ 13`), and the truncation `R_i` of the
  dominating variable `Y_i` with `e_i + 1 ≤ 2^{R_i}` (`R_i = 1`, i.e. a binary `Y_i = X_i`, below `17`).

## The chain

For each stage `k`:
1. `Slice.slice_criterion_pow`: coverage gives `1 ≤ coreMass + ∑_k rep_k / (1 - δ_k)` with weights
   `q_k^{-b}`;
2. `NDCS.rep_eq_Ex`: `rep_k` is `E_core E_X (∑_ℓ q^{-b_ℓ} 1[ℓ aligned-active] - δ_k)₊`;
3. `core_align`: the core digits are aligned to independent indicators `I_i` with `Pr = 1/r_i`;
4. `Ex_comm`: the indicators `I` are put outside;
5. `count_phi` with `fibre_weight` and `count`: pointwise in the integer values, the hit is at most
   `φ_{q_k}(H(I) ∏_{i<k} (1 + X_i))` (`NDCS.sum_le_count_div`, `NDCS.hit_eq_phi`);
6. `stage_majorize`: `1 + X_i` is replaced by `2^{Y_i}` (`NDCS.majorize`, `NDCS.paper_dyadic`).

The hypotheses of `GridHyp` are meant to be the ones stated in the paper; `covers` is to be supplied
by `Slice.cover_space` from an NDCS. Their satisfiability is not proved here: no case has been
instantiated yet (in particular `count` from `NDCS.envelope_lists` and `exp_one`, which needs the
exponents at the primes `≤ 13` to be at most one on the slice).
-/
import NDCS.GridCaseCore
import NDCS.GridCaseStage

namespace NDCS

namespace GridCase

open Finset Slice

set_option linter.unusedSectionVars false

/-! ## Definitions -/

/-- `H(I) = 1 + ∑_{S ∈ parts} m_S ∏_{c ∈ S} I_c`. -/
noncomputable def Hr (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ) (I : ℕ → ℝ) : ℝ :=
  1 + ∑ S ∈ parts, (mult S : ℝ) * ∏ c ∈ S, I c

theorem Hr_nonneg (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ) (I : ℕ → ℝ)
    (hI : ∀ i, 0 ≤ I i) : 0 ≤ Hr parts mult I := by
  unfold Hr
  have : 0 ≤ ∑ S ∈ parts, (mult S : ℝ) * ∏ c ∈ S, I c :=
    sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun c _ => hI c)
  linarith

/-- `δ_k = t_k / (2 P_k)`. -/
noncomputable def deltaS (P t : ℕ → ℕ) (k : ℕ) : ℝ := (t k : ℝ) / (2 * (P k : ℝ))

/-- The law of the paper's `Y_i` (eq:y) with `a_i = 1/(q_i(1-δ_i))`, `x = 1/q_i`, truncated at `R_i`. -/
noncomputable def lawY (q P t R : ℕ → ℕ) (i y : ℕ) : ℝ :=
  piY (aq q (deltaS P t) i) (1 / (q i : ℝ)) (R i) y

/-- **The stage cost** `E_I E_Y φ_{q_k}(H(I) ∏_{i<k} 2^{Y_i})`: the core indicators `I_i`
(`i < nC`, `Pr(I_i = 1) = 1/r_i`) and the variables `Y_i` (`i < k`) are independent. -/
noncomputable def stageCost (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] (nC : ℕ) (q P t R : ℕ → ℕ)
    (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ) (k : ℕ) : ℝ :=
  Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) nC
    (fun I => Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
      (fun v => phi (P k) (t k) (Hr parts mult I * ∏ i ∈ range k, v i)) (fun _ => 1))
    (fun _ => 0)

/-- Scaling commutes with `Ex`. -/
theorem Ex_div (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ) (c : ℝ) :
    ∀ K (f : (ℕ → ℝ) → ℝ) v, Ex π B val K f v / c = Ex π B val K (fun w => f w / c) v
  | 0, f, v => rfl
  | K + 1, f, v => by
    simp only [Ex, sum_div]
    apply sum_congr rfl
    intro b _
    rw [mul_div_assoc, Ex_div π B val c K]

/-! ## The abstract grid hypotheses -/

section hyp

variable {ι : Type*} {κ : Type*} [DecidableEq κ]
variable (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)] [∀ i, Nonempty (Rc i)]
variable (Y : ℕ → Type) [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]

/-- **The abstract grid hypotheses** (without caps), see the module docstring. -/
structure GridHyp (nC K : ℕ) (I : Finset ι) (cls : ι → SClass (Space Unit Rc nC) Y)
    (q e P t R : ℕ → ℕ) (key : ι → κ) (Acore : ι → (i : ℕ) → Finset (Rc i))
    (cpart : ι → Finset ℕ) (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ) : Prop where
  /-- The stage primes are at least two. -/
  q_two : ∀ i, 2 ≤ q i
  /-- The stage coordinate has `q_i^{e_i}` points. -/
  card_Y : ∀ i, Fintype.card (Y i) = q i ^ e i
  /-- `P = q - 1[q ≥ 17]`; only `P ∈ {q, q - 1}` is used. -/
  P_eq : ∀ i, P i = q i ∨ P i + 1 = q i
  /-- `0 ≤ t ≤ P`. -/
  t_le : ∀ i, t i ≤ P i
  /-- Exponent at most one where `P = q` (primes `≤ 13`). -/
  exp_one : ∀ i, q i = P i → e i ≤ 1
  /-- The truncation of `Y_i` covers `1 + X_i`. -/
  R_ge : ∀ i, e i + 1 ≤ 2 ^ R i
  /-- All stages are below `K`. -/
  stage_lt : ∀ l ∈ I, ∀ s, (cls l).stage = some s → s < K
  /-- The stage conditions are residue conditions of depth `d i` (as in `Slice.slice_criterion_pow`). -/
  prefix_ok : ∀ l ∈ I, ∀ k, (cls l).stage = some k → ∀ i ≤ k,
    (cls l).d i ≤ e i ∧ ((cls l).A i).card ≤ q i ^ (e i - (cls l).d i)
  /-- Coverage of the slice. -/
  covers : ∀ x : Space (Space Unit Rc nC) Y K, ∃ l ∈ I, inCyl (cls l).F (cls l).A K x
  /-- The core condition of a staged class is a cylinder on the core positions. -/
  core_cyl : ∀ l ∈ I, ∀ k, (cls l).stage = some k → ∀ ω,
    ω ∈ (cls l).F ↔ inCyl (univ : Finset Unit) (Acore l) nC ω
  /-- At most one digit at each position of the core part. -/
  core_digit : ∀ l ∈ I, ∀ k, (cls l).stage = some k → ∀ i ∈ cpart l, (Acore l i).card ≤ 1
  /-- Core parts are sets of core positions. -/
  cpart_sub : ∀ l ∈ I, cpart l ⊆ range nC
  /-- The parts of `H` are sets of core positions. -/
  parts_sub : ∀ S ∈ parts, S ⊆ range nC
  /-- Classes with the same key share their earlier exponents and their core part. -/
  key_prev : ∀ k, ∀ l ∈ I, ∀ l' ∈ I, (cls l).stage = some k → (cls l').stage = some k →
    key l = key l' → (∀ i < k, (cls l).d i = (cls l').d i) ∧ cpart l = cpart l'
  /-- Classes with the same key have distinct exponents at their stage. -/
  key_exp : ∀ k, ∀ l ∈ I, ∀ l' ∈ I, (cls l).stage = some k → (cls l').stage = some k →
    key l = key l' → (cls l).d k = (cls l').d k → l = l'
  /-- A class processed at stage `k` is divisible by `q_k`. -/
  exp_pos : ∀ k, ∀ l ∈ I, (cls l).stage = some k → 1 ≤ (cls l).d k
  /-- **The count** (the envelope `H ∏ (1 + X_i)`). -/
  count : ∀ k < K, ∀ βc β : ℕ → ℕ, (∀ c, βc c ≤ 1) →
    ((((I.filter fun l => (cls l).stage = some k).filter fun l =>
        (∀ i < k, (cls l).d i ≤ β i) ∧ ∀ c ∈ cpart l, 1 ≤ βc c).image key).card : ℝ) ≤
      Hr parts mult (fun c => (βc c : ℝ)) * ∏ i ∈ range k, (1 + (β i : ℝ))

variable {Rc Y}
variable {nC K : ℕ} {I : Finset ι} {cls : ι → SClass (Space Unit Rc nC) Y}
variable {q e P t R : ℕ → ℕ} {key : ι → κ} {Acore : ι → (i : ℕ) → Finset (Rc i)}
variable {cpart : ι → Finset ℕ} {parts : Finset (Finset ℕ)} {mult : Finset ℕ → ℕ}

theorem GridHyp.P_pos (h : GridHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult) (i : ℕ) :
    1 ≤ P i := by
  have := h.q_two i; rcases h.P_eq i with h' | h' <;> omega

theorem GridHyp.delta_lt (h : GridHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult)
    (i : ℕ) : 0 ≤ deltaS P t i ∧ deltaS P t i < 1 := by
  have hP : (1 : ℝ) ≤ P i := by exact_mod_cast h.P_pos i
  have ht : (t i : ℝ) ≤ P i := by exact_mod_cast h.t_le i
  unfold deltaS
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]; linarith

theorem GridHyp.one_le_qδ (h : GridHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult)
    (i : ℕ) : 1 ≤ (q i : ℝ) * (1 - deltaS P t i) := by
  have hP : (1 : ℝ) ≤ P i := by exact_mod_cast h.P_pos i
  have ht : (t i : ℝ) ≤ P i := by exact_mod_cast h.t_le i
  have hq : (2 : ℝ) ≤ q i := by exact_mod_cast h.q_two i
  have hδ : deltaS P t i ≤ 1 / 2 := by
    unfold deltaS; rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith

theorem GridHyp.aq_mem (h : GridHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult)
    (i : ℕ) : 0 ≤ aq q (deltaS P t) i ∧ aq q (deltaS P t) i ≤ 1 := by
  have := h.one_le_qδ i
  unfold aq
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩

theorem GridHyp.d_pos (h : GridHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult)
    (k : ℕ) : (0 : ℝ) < 2 * (P k : ℝ) - t k := by
  have hP : (1 : ℝ) ≤ P k := by exact_mod_cast h.P_pos k
  have ht : (t k : ℝ) ≤ P k := by exact_mod_cast h.t_le k
  linarith

/-! ## One stage -/

open Classical in
/-- **The bound at one stage, for a general dominating cost `Φ`.** Suppose that `Φ I x` depends on
`I` only through the core positions, that `x ↦ Φ I (c x)` lies below its chords and is nondecreasing
for `I ≥ 0`, `c ≥ 0`, and that `φ_{q_k}(number of active keys) ≤ Φ βc (∏_{i<k} (1 + β_i))` for all
core indicators `βc ∈ {0,1}` and exponent bounds `β`. Then the aligned stage term of
`Slice.slice_criterion_pow` is at most `E_I E_Y Φ I (∏_{i<k} 2^{Y_i})`. Used with
`Φ I x = φ_{q_k}(H(I) x)` (`stage_le`, no caps) and with the cap split of eq:cap
(`NDCS/GridCaseCap.lean`). -/
theorem stage_le_gen (h : GridHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult) (k : ℕ)
    (Φ : (ℕ → ℝ) → ℝ → ℝ) (hΦcongr : ∀ I I' : ℕ → ℝ, (∀ c < nC, I c = I' c) → Φ I = Φ I')
    (hΦchord : ∀ I : ℕ → ℝ, (∀ c, 0 ≤ I c) → ∀ a : ℝ, 0 ≤ a → ∀ hi : ℝ,
      ChordMono (fun x => Φ I (a * x)) 1 hi)
    (hcnt : ∀ βc β : ℕ → ℕ, (∀ c, βc c ≤ 1) →
      phi (P k) (t k) ((((I.filter fun l => (cls l).stage = some k).filter fun l =>
        (∀ i < k, (cls l).d i ≤ β i) ∧ ∀ c ∈ cpart l, 1 ≤ βc c).image key).card : ℝ) ≤
      Φ (fun c => (βc c : ℝ)) (∏ i ∈ range k, (1 + (β i : ℝ)))) :
    rep (mu (mCore Rc nC) (coverAt I cls) (deltaS P t)) (uTail q e (deltaS P t)) (fun i => e i + 1)
        (I.filter (fun l => (cls l).stage = some k)) (fun l => ind (cls l).F)
        (fun l => effD (cls l)) (deltaS P t k) k ({()} : Finset Unit) (fun _ => 1)
        (fun _ l => 1 / (q k : ℝ) ^ (cls l).d k) / (1 - deltaS P t k) ≤
      Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) nC
        (fun I => Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
          (fun v => Φ I (∏ i ∈ range k, v i)) (fun _ => 1)) (fun _ => 0) := by
  set δ := deltaS P t
  set s := I.filter (fun l => (cls l).stage = some k)
  set w : ι → ℝ := fun l => 1 / (q k : ℝ) ^ (cls l).d k
  have hw : ∀ l, 0 ≤ w l := fun l => by simp only [w]; positivity
  have hanti : ∀ i, Antitone (uTail q e δ i) := fun i =>
    tailU_antitone _ (h.aq_mem i).1 (h.aq_mem i).2 _ _ (by have := h.q_two i; omega)
  have hπX : ∀ i, ∀ b ∈ range (e i + 1), 0 ≤ lawX (uTail q e δ) i b := fun i b _ => by
    simp only [lawX]; linarith [hanti i (Nat.le_succ b)]
  have hπC : ∀ i, ∀ b ∈ range 2, 0 ≤ lawC Rc i b := fun i b _ => lawC_nonneg Rc i b
  -- 1. `rep` as an expectation
  rw [rep_eq_Ex (mCore Rc nC) (uTail q e δ) (fun i => e i + 1) s (fun l => ind (cls l).F)
    (fun l => effD (cls l)) (δ k) (mu (mCore Rc nC) (coverAt I cls) δ) rfl (fun _ => 0)]
  simp only [sum_singleton, one_mul]
  -- 2. the core sum inside
  rw [← Ex_sum (lawX (uTail q e δ)) (fun i => e i + 1) (fun _ b => (b : ℝ)) univ (mCore Rc nC)]
  -- 3. align the core
  have h3 : ∀ v : ℕ → ℝ, ∑ ω, mCore Rc nC ω *
      pos (∑ l ∈ s, w l * alignInd (fun l => effD (cls l)) l k v * ind (cls l).F ω - δ k) ≤
      Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) nC
        (fun Ic => pos (∑ l ∈ s, (w l * alignInd (fun l => effD (cls l)) l k v) *
          alignInd (fun l => dcore (cpart l)) l nC Ic - δ k)) (fun _ => 0) := by
    intro v
    refine le_trans (le_of_eq ?_) (core_align Rc nC s
      (fun l => w l * alignInd (fun l => effD (cls l)) l k v)
      (fun l _ => mul_nonneg (hw l) (alignInd_nonneg _ _ _ _)) Acore cpart
      (fun l hl i hi => h.core_digit l (mem_filter.1 hl).1 k (mem_filter.1 hl).2 i hi) (δ k)
      (fun _ => 0))
    apply sum_congr rfl
    intro ω _
    have hin : ∀ l ∈ s, w l * alignInd (fun l => effD (cls l)) l k v * ind (cls l).F ω =
        w l * alignInd (fun l => effD (cls l)) l k v * cyl (fun _ : Unit => (1 : ℝ)) (Acore l) nC ω := by
      intro l hl
      obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
      congr 1
      have hind : ind (univ : Finset Unit) = fun _ => (1 : ℝ) := by funext x; simp [ind]
      rw [← hind, cyl_ind]
      unfold ind
      by_cases hω : ω ∈ (cls l).F
      · rw [if_pos hω, if_pos ((h.core_cyl l hlI k hlk ω).1 hω)]
      · rw [if_neg hω, if_neg (fun hc => hω ((h.core_cyl l hlI k hlk ω).2 hc))]
    rw [sum_congr rfl hin]
  refine (div_le_div_of_nonneg_right (Ex_mono_pt _ _ _ hπX k _
    (fun v => Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) nC
        (fun Ic => pos (∑ l ∈ s, (w l * alignInd (fun l => effD (cls l)) l k v) *
          alignInd (fun l => dcore (cpart l)) l nC Ic - δ k)) (fun _ => 0))
    _ fun β _ => h3 _) (by linarith [(h.delta_lt k).2])).trans ?_
  -- 4. Fubini
  rw [Ex_comm (lawX (uTail q e δ)) (fun i => e i + 1) (fun _ b => (b : ℝ)) (lawC Rc) (fun _ => 2)
    (fun _ b => (b : ℝ)) nC k
    (fun v Ic => pos (∑ l ∈ s, (w l * alignInd (fun l => effD (cls l)) l k v) *
          alignInd (fun l => dcore (cpart l)) l nC Ic - δ k))]
  rw [Ex_div]
  apply Ex_mono_pt _ _ _ hπC nC
  intro βc hβc
  set Ic := fillv (fun _ b => (b : ℝ)) βc nC (fun _ => 0)
  have hIc0 : ∀ i, 0 ≤ Ic i := fun i => by
    simp only [Ic, fillv]; split_ifs <;> simp
  -- the core values restricted to `{0, 1}`
  set βc' : ℕ → ℕ := fun c => if c < nC then βc c else 0
  have hβc' : ∀ c, βc' c ≤ 1 := fun c => by
    simp only [βc']; split_ifs with hc
    · have := hβc c hc; omega
    · omega
  have hIc : ∀ c < nC, Ic c = (βc' c : ℝ) := fun c hc => by
    simp only [Ic, βc', fillv, if_pos hc]
  have hΦI : Φ Ic = Φ (fun c => (βc' c : ℝ)) := hΦcongr _ _ hIc
  rw [Ex_div]
  -- 5. the count, pointwise
  refine le_trans (Ex_le_Ex (lawX (uTail q e δ)) (fun i => e i + 1) (fun _ b => (b : ℝ))
    (fun _ b => 1 + (b : ℝ)) hπX k _
    (fun v => Φ Ic (∏ i ∈ range k, v i)) _ (fun _ => 1) ?_) ?_
  · intro β _
    simp only
    have hprod : ∏ i ∈ range k, fillv (fun _ b => 1 + (b : ℝ)) β k (fun _ => 1) i =
        ∏ i ∈ range k, (1 + (β i : ℝ)) :=
      prod_congr rfl fun i hi => fillv_lt _ _ _ _ (mem_range.1 hi)
    rw [hprod]
    -- the activity of a class
    set cond : ι → Prop := fun l =>
      (∀ i < k, (cls l).d i ≤ β i) ∧ ∀ c ∈ cpart l, 1 ≤ βc' c
    set act : ι → ℝ := fun l => if cond l then 1 else 0
    have hact : ∀ l ∈ s, alignInd (fun l => effD (cls l)) l k
        (fillv (fun _ b => (b : ℝ)) β k (fun _ => 0)) *
        alignInd (fun l => dcore (cpart l)) l nC Ic = act l := by
      intro l hl
      obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
      rw [alignInd_fill _ _ _ _ _ k le_rfl, alignIndC_eq cpart l nC Ic hIc0 (h.cpart_sub l hlI)]
      have e1 : (∀ i < k, effD (cls l) i ≤ β i) ↔ ∀ i < k, (cls l).d i ≤ β i := by
        constructor <;> intro H i hi <;> have := H i hi <;>
          simpa [effD_of_stage hlk, hi] using this
      have e2 : ∏ c ∈ cpart l, (if (1 : ℝ) ≤ Ic c then (1 : ℝ) else 0) =
          if ∀ c ∈ cpart l, 1 ≤ βc' c then 1 else 0 := by
        rw [← prod_boole]
        apply prod_congr rfl
        intro c hc
        rw [hIc c (mem_range.1 (h.cpart_sub l hlI hc))]
        simp only [Nat.one_le_cast]
      rw [e2]
      simp only [act, cond]
      by_cases h1 : ∀ i < k, effD (cls l) i ≤ β i
      · by_cases h2 : ∀ c ∈ cpart l, 1 ≤ βc' c
        · rw [if_pos h1, if_pos h2, if_pos ⟨e1.1 h1, h2⟩, one_mul]
        · rw [if_pos h1, if_neg h2, if_neg (fun H => h2 H.2), mul_zero]
      · rw [if_neg h1, zero_mul, if_neg (fun H : (∀ i < k, (cls l).d i ≤ β i) ∧
          ∀ c ∈ cpart l, 1 ≤ βc' c => h1 (e1.2 H.1))]
    have hsum : ∑ l ∈ s, w l * alignInd (fun l => effD (cls l)) l k
          (fillv (fun _ b => (b : ℝ)) β k (fun _ => 0)) *
          alignInd (fun l => dcore (cpart l)) l nC Ic =
        ∑ l ∈ s, w l * act l :=
      sum_congr rfl fun l hl => by rw [mul_assoc, hact l hl]
    rw [hsum, show δ k = (t k : ℝ) / (2 * (P k : ℝ)) from rfl, hΦI]
    have hPpos : (0 : ℝ) < P k := by exact_mod_cast h.P_pos k
    refine le_trans (count_phi s w act key (P k) (t k) _ hPpos (by linarith [h.d_pos k])
      ?_ ?_ ?_ le_rfl) ?_
    · -- fibre weights
      intro κ0 _
      apply fibre_weight (q k) (P k) (h.q_two k) (h.P_eq k) _ (fun l => (cls l).d k)
      · intro l hl
        obtain ⟨hl, -⟩ := mem_filter.1 hl
        obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
        exact h.exp_pos k l hlI hlk
      · intro hqP l hl
        obtain ⟨hl, -⟩ := mem_filter.1 hl
        obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
        exact ((h.prefix_ok l hlI k hlk k le_rfl).1).trans (h.exp_one k hqP)
      · intro l hl l' hl' hd
        obtain ⟨hl, hk1⟩ := mem_filter.1 hl
        obtain ⟨hl', hk2⟩ := mem_filter.1 hl'
        obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
        obtain ⟨hlI', hlk'⟩ := mem_filter.1 hl'
        exact h.key_exp k l hlI l' hlI' hlk hlk' (hk1.trans hk2.symm) hd
    · intro l _
      simp only [act]; split_ifs <;> simp
    · intro l hl l' hl' hkey
      obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
      obtain ⟨hlI', hlk'⟩ := mem_filter.1 hl'
      obtain ⟨hd, hc⟩ := h.key_prev k l hlI l' hlI' hlk hlk' hkey
      have : cond l ↔ cond l' := by
        simp only [cond, hc]
        constructor
        · rintro ⟨H1, H2⟩; exact ⟨fun i hi => (hd i hi) ▸ H1 i hi, H2⟩
        · rintro ⟨H1, H2⟩; exact ⟨fun i hi => (hd i hi).symm ▸ H1 i hi, H2⟩
      simp only [act]
      by_cases hl1 : cond l
      · rw [if_pos hl1, if_pos (this.1 hl1)]
      · rw [if_neg hl1, if_neg (fun H => hl1 (this.2 H))]
    · -- the count
      have hf : s.filter (fun l => act l = 1) = s.filter cond := by
        apply filter_congr
        intro l _
        simp only [act]; split_ifs with H <;> simp [H]
      rw [hf]
      exact hcnt βc' β hβc'
  · -- 6. the dyadic majorization
    exact stage_majorize_gen q e R (aq q δ) (Φ Ic) k h.q_two
      (fun i => (h.aq_mem i).1) (fun i => (h.aq_mem i).2) h.R_ge
      (fun c hc hi => hΦchord Ic hIc0 c hc hi)

/-- **The bound at one stage.** The aligned stage term of `Slice.slice_criterion_pow` is at most the
stage cost `E_I E_Y φ_{q_k}(H(I) 2^{J'})`. -/
theorem stage_le (h : GridHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult) (k : ℕ)
    (hk : k < K) :
    rep (mu (mCore Rc nC) (coverAt I cls) (deltaS P t)) (uTail q e (deltaS P t)) (fun i => e i + 1)
        (I.filter (fun l => (cls l).stage = some k)) (fun l => ind (cls l).F)
        (fun l => effD (cls l)) (deltaS P t k) k ({()} : Finset Unit) (fun _ => 1)
        (fun _ l => 1 / (q k : ℝ) ^ (cls l).d k) / (1 - deltaS P t k) ≤
      stageCost Rc nC q P t R parts mult k := by
  apply stage_le_gen h k (fun I x => phi (P k) (t k) (Hr parts mult I * x))
  · intro I I' hII'
    funext x
    unfold Hr
    congr 3
    apply sum_congr rfl
    intro S hS
    congr 1
    exact prod_congr rfl fun c hc => hII' c (mem_range.1 (h.parts_sub S hS hc))
  · intro I hI a ha hi
    have := chordMono_phi_mul (P k) (t k) (Hr parts mult I * a) (h.d_pos k)
      (mul_nonneg (Hr_nonneg _ _ _ hI) ha) 1 hi
    refine (show (fun x => phi (P k) (t k) ((Hr parts mult I * a) * x)) =
      (fun x => phi (P k) (t k) (Hr parts mult I * (a * x))) from ?_) ▸ this
    funext x; rw [mul_assoc]
  · intro βc β hβc
    exact phi_mono _ _ (h.d_pos k) (h.count k hk βc β hβc)

/-! ## The criterion -/

/-- **The grid criterion (without caps).** A covering family on a grid slice satisfying `GridHyp`
forces `1 ≤ coreMass + ∑_{k<K} E_I E_Y φ_{q_k}(H(I) 2^{J'_k})`. -/
theorem grid_criterion (h : GridHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult) :
    1 ≤ coreMass (mCore Rc nC) I cls + ∑ k ∈ range K, stageCost Rc nC q P t R parts mult k := by
  have hc := slice_criterion_pow (mCore Rc nC) (mCore_nonneg Rc nC) (mCore_sum Rc nC)
    (deltaS P t) h.delta_lt I cls K h.stage_lt h.covers q e (fun i => by have := h.q_two i; omega)
    h.card_Y h.one_le_qδ h.prefix_ok
  refine hc.trans (add_le_add le_rfl (sum_le_sum fun k hk => ?_))
  exact stage_le h k (mem_range.1 hk)

end hyp

end GridCase

end NDCS
