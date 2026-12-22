/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Sections 5 and 8: the capped rows of the certificate as core patterns

The certificate program `NDCS/GridRun.lean` averages over the rows `GridRun.ctables rs weights caps`
(the function `tables` of `verify_general.py`, keeping the `restore` lists): one row per pattern
`a < 2^n` (`n = len rs`) of core indicators, with weight `w = ∏_{i inactive} (r_i - 1)`, count
`h = 1 + ∑_i tag_i` (`tag_i = weights[i]` when the bit set of `i + 1` is contained in `a`, else `0`),
restore list `x_i = tag_i` for the parts with a cap (`caps[i] ≠ none`) and `0` otherwise, and
`r = ∑ x_i`. The probabilistic side `NDCS/GridCaseCap.lean` is stated with finite sets of parts:
`parts`, multiplicities `mult`, the capped parts `Kc`, and `H(I) = 1 + ∑_S m_S ∏_{c ∈ S} I_c`,
`R(I) = ∑_{S ∈ Kc} z_S(I)`, `z_S(I) = m_S ∏_{c ∈ S} I_c`.

This file fixes the dictionary between the two:

* `pmask n i`: the part of index `i` (the bit set of `i + 1`, as a set of core positions `< n`);
  `partsOf`, `multOf`, `KcOf`: the parts, multiplicities and capped parts of `(rs, weights, caps)`.
* `ctables_eq`: `ctables rs weights caps` is the list of rows `crow a`, `a < 2^n`, and for
  `len weights < 2^n` (true for every key) the fields of `crow a` are `H`, `R` and the `z_S` at the
  pattern `a` (`crow_h`, `crow_r`, `crow_sel`).
* `row_cost_eq`, `stage_rows_eq`: **at one stage, the row costs of `GridRun.exactCapOn` (uncapped part
  plus the increments of the selected parts) are the `E_rows` average of the capped cost
  `GridCase.capPhi P t parts mult Kc A I (2^j)` of eq:cap**, where `A` is the set of capped parts
  present at the stage and the part `i` is selected iff `pmask n i ∈ A`.
* `Ex_core_capCost`: the expectation over the core indicators of `NDCS/GridCaseCore.lean` is this
  row average divided by `∏ r_i`.

`NDCS/GridBridge.lean` uses these identities to rewrite the capped criterion of `GridCaseCap` in the
form of `GridRun.exactCapOn`.
-/
import NDCS.GridRun
import NDCS.GridCaseCap
import NDCS.GridCaseRows

namespace NDCS

namespace GridBridge

open Finset CertStep GridCert GridCase GridRun

/-! ## Parts -/

/-- The part of index `i`: the bit set of `i + 1`, restricted to the core positions `< n`. -/
def pmask (n i : ℕ) : Finset ℕ := (range n).filter fun c => (i + 1).testBit c

/-- The parts of `weights` (one per index). -/
def partsOf (n wl : ℕ) : Finset (Finset ℕ) := (range wl).image (pmask n)

/-- The multiplicity of a part: the weight of its index. -/
def multOf (n : ℕ) (weights : List ℕ) (S : Finset ℕ) : ℕ :=
  ∑ i ∈ (range weights.length).filter (fun i => pmask n i = S), weights.getD i 0

/-- The index `i` has a cap (`caps[i] ≠ none`). -/
def capd (caps : List (Option ℕ)) (i : ℕ) : Bool := (caps.getD i none).isSome

/-- The capped indices (those with a nonzero restore entry in `ctables`). -/
def capIdx (weights : List ℕ) (caps : List (Option ℕ)) : Finset ℕ :=
  (range (min weights.length caps.length)).filter fun i => capd caps i = true

/-- The capped parts. -/
def KcOf (n : ℕ) (weights : List ℕ) (caps : List (Option ℕ)) : Finset (Finset ℕ) :=
  (capIdx weights caps).image (pmask n)

theorem pmask_sub (n i : ℕ) : pmask n i ⊆ range n := filter_subset _ _

theorem testBit_high (m n c : ℕ) (hm : m < 2 ^ n) (hc : n ≤ c) : m.testBit c = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hc))

theorem pmask_inj (n i i' : ℕ) (hi : i + 1 < 2 ^ n) (hi' : i' + 1 < 2 ^ n)
    (h : pmask n i = pmask n i') : i = i' := by
  have : i + 1 = i' + 1 := by
    apply Nat.eq_of_testBit_eq
    intro c
    by_cases hc : c < n
    · have e := congrArg (fun S => c ∈ S) h
      simp only [pmask, mem_filter, mem_range, hc, true_and, eq_iff_iff] at e
      cases h1 : (i + 1).testBit c <;> cases h2 : (i' + 1).testBit c <;> simp_all
    · rw [testBit_high _ n c hi (by omega), testBit_high _ n c hi' (by omega)]
  omega

/-- The part `i` is contained in the pattern `a`. -/
theorem mask_iff (n i a : ℕ) (hi : i + 1 < 2 ^ n) :
    ((i + 1) &&& a = i + 1) ↔ ∀ c ∈ pmask n i, a.testBit c = true := by
  constructor
  · intro h c hc
    have e := congrArg (fun m => Nat.testBit m c) h
    simp only [Nat.testBit_and] at e
    have hc' := (mem_filter.1 hc).2
    rw [hc'] at e
    simpa using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro c
    rw [Nat.testBit_and]
    by_cases hb : (i + 1).testBit c = true
    · have hcn : c < n := by
        by_contra hcn
        rw [testBit_high _ n c hi (by omega)] at hb
        exact absurd hb (by simp)
      rw [hb, h c (mem_filter.2 ⟨mem_range.2 hcn, hb⟩)]; rfl
    · simp only [Bool.not_eq_true] at hb
      rw [hb]; rfl

theorem prod_bit_pmask (n i a : ℕ) (hi : i + 1 < 2 ^ n) :
    ∏ c ∈ pmask n i, (bit a c : ℝ) = if (i + 1) &&& a = i + 1 then 1 else 0 := by
  have : ∀ c ∈ pmask n i, (bit a c : ℝ) = if a.testBit c = true then 1 else 0 := by
    intro c _; unfold bit; split_ifs <;> simp
  rw [prod_congr rfl this, prod_boole]
  by_cases h : (i + 1) &&& a = i + 1
  · rw [if_pos ((mask_iff n i a hi).1 h), if_pos h]
  · rw [if_neg (fun H => h ((mask_iff n i a hi).2 H)), if_neg h]

theorem multOf_pmask (n : ℕ) (weights : List ℕ) (hw : weights.length < 2 ^ n) (i : ℕ)
    (hi : i < weights.length) : multOf n weights (pmask n i) = weights.getD i 0 := by
  unfold multOf
  refine sum_eq_single_of_mem i (mem_filter.2 ⟨mem_range.2 hi, rfl⟩) ?_
  intro i' hi' hne
  exact absurd (pmask_inj n i' i (by have := (mem_range.1 (mem_filter.1 hi').1); omega)
    (by omega) (mem_filter.1 hi').2) hne

theorem injOn_pmask (n wl : ℕ) (hw : wl < 2 ^ n) (s : Finset ℕ) (hs : s ⊆ range wl) :
    Set.InjOn (pmask n) (s : Set ℕ) := by
  intro i hi i' hi' h
  have h1 := mem_range.1 (hs hi)
  have h2 := mem_range.1 (hs hi')
  exact pmask_inj n i i' (by omega) (by omega) h

theorem capIdx_sub (weights : List ℕ) (caps : List (Option ℕ)) :
    capIdx weights caps ⊆ range weights.length := by
  intro i hi
  have := mem_range.1 (mem_filter.1 hi).1
  exact mem_range.2 (lt_of_lt_of_le this (min_le_left _ _))

/-- `H(I) = 1 + ∑_i w_i ∏_{c ∈ part i} I_c`. -/
theorem Hr_partsOf (n : ℕ) (weights : List ℕ) (hw : weights.length < 2 ^ n) (I : ℕ → ℝ) :
    Hr (partsOf n weights.length) (multOf n weights) I =
      1 + ∑ i ∈ range weights.length, (weights.getD i 0 : ℝ) * ∏ c ∈ pmask n i, I c := by
  unfold Hr partsOf
  rw [sum_image (injOn_pmask n _ hw _ subset_rfl)]
  congr 1
  exact sum_congr rfl fun i hi => by rw [multOf_pmask n weights hw i (mem_range.1 hi)]

theorem zS_pmask (n : ℕ) (weights : List ℕ) (hw : weights.length < 2 ^ n) (I : ℕ → ℝ) (i : ℕ)
    (hi : i < weights.length) :
    zS (multOf n weights) I (pmask n i) = (weights.getD i 0 : ℝ) * ∏ c ∈ pmask n i, I c := by
  unfold zS; rw [multOf_pmask n weights hw i hi]

/-- `R(I) = ∑_{i capped} w_i ∏_{c ∈ part i} I_c`. -/
theorem Rcap_KcOf (n : ℕ) (weights : List ℕ) (caps : List (Option ℕ))
    (hw : weights.length < 2 ^ n) (I : ℕ → ℝ) :
    Rcap (KcOf n weights caps) (multOf n weights) I =
      ∑ i ∈ capIdx weights caps, (weights.getD i 0 : ℝ) * ∏ c ∈ pmask n i, I c := by
  unfold Rcap KcOf
  rw [sum_image (injOn_pmask n _ hw _ (capIdx_sub weights caps))]
  exact sum_congr rfl fun i hi => zS_pmask n weights hw I i
    (mem_range.1 (capIdx_sub weights caps hi))

/-- The capped parts present at a stage (`k ∈ pres S`). -/
theorem sum_zS_present (n : ℕ) (weights : List ℕ) (caps : List (Option ℕ))
    (hw : weights.length < 2 ^ n) (I : ℕ → ℝ) (p : Finset ℕ → Prop) [DecidablePred p] :
    ∑ S ∈ (KcOf n weights caps).filter p, zS (multOf n weights) I S =
      ∑ i ∈ (capIdx weights caps).filter (fun i => p (pmask n i)),
        (weights.getD i 0 : ℝ) * ∏ c ∈ pmask n i, I c := by
  unfold KcOf
  rw [filter_image, sum_image (injOn_pmask n _ hw _
    ((filter_subset _ _).trans (capIdx_sub weights caps)))]
  exact sum_congr rfl fun i hi => zS_pmask n weights hw I i
    (mem_range.1 (capIdx_sub weights caps (mem_filter.1 hi).1))

/-! ## The rows of `ctables` -/

/-- The row of the pattern `a` in `ctables` (the body of `GridRun.ctables`). -/
def crow (rs weights : List ℕ) (caps : List (Option ℕ)) (active : ℕ) : CRow :=
  let w := ((List.range rs.length).map fun i =>
    if active.testBit i then 1 else rs.getD i 0 - 1).prod
  let tags := (List.range weights.length).map fun i =>
    if (i + 1) &&& active = i + 1 then weights.getD i 0 else 0
  let restore := (List.range (min weights.length caps.length)).map fun i =>
    if (caps.getD i none).isSome then tags.getD i 0 else 0
  ⟨w, 1 + tags.sum, restore.sum, restore⟩

theorem ctables_eq (rs weights : List ℕ) (caps : List (Option ℕ)) :
    ctables rs weights caps = (List.range (2 ^ rs.length)).map (crow rs weights caps) := rfl

theorem list_prod_range_map (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, prod_range_succ]; simp

theorem list_sum_range_map_nat (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem getD_map_range (f : ℕ → ℕ) (m i : ℕ) :
    ((List.range m).map f).getD i 0 = if i < m then f i else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl

/-- The full tag of the part `i` at the pattern `a`. -/
def ftag (weights : List ℕ) (a i : ℕ) : ℕ := if (i + 1) &&& a = i + 1 then weights.getD i 0 else 0

theorem crow_w (rs weights : List ℕ) (caps : List (Option ℕ)) (a : ℕ) :
    (crow rs weights caps a).w = rowW rs rs.length a := by
  simp only [crow, rowW]
  exact list_prod_range_map _ _

theorem crow_h (rs weights : List ℕ) (caps : List (Option ℕ)) (a : ℕ) :
    (crow rs weights caps a).h = 1 + ∑ i ∈ range weights.length, ftag weights a i := by
  simp only [crow, ftag]
  rw [list_sum_range_map_nat]

theorem crow_tags (rs weights : List ℕ) (caps : List (Option ℕ)) (a i : ℕ) :
    (crow rs weights caps a).tags.getD i 0 =
      if i ∈ capIdx weights caps then ftag weights a i else 0 := by
  simp only [crow, ftag]
  rw [getD_map_range]
  by_cases hi : i < min weights.length caps.length
  · rw [if_pos hi, getD_map_range, if_pos (lt_of_lt_of_le hi (min_le_left _ _))]
    have hm : (i ∈ capIdx weights caps) ↔ capd caps i = true := by simp [capIdx, hi]
    by_cases hc : capd caps i = true
    · rw [if_pos (hm.2 hc)]; simp only [capd] at hc; rw [if_pos hc]
    · rw [if_neg (mt hm.1 hc)]; simp only [capd, Bool.not_eq_true] at hc; rw [hc]; simp
  · rw [if_neg hi]
    have : i ∉ capIdx weights caps := by simp [capIdx, hi]
    rw [if_neg this]

theorem list_sum_eq_getD (l : List ℕ) : l.sum = ∑ i ∈ range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.sum_cons, ih, List.length_cons, sum_range_succ']; simp [add_comm]

theorem crow_r (rs weights : List ℕ) (caps : List (Option ℕ)) (a : ℕ) :
    (crow rs weights caps a).r = ∑ i ∈ capIdx weights caps, ftag weights a i := by
  have e1 : (crow rs weights caps a).r = (crow rs weights caps a).tags.sum := rfl
  have e2 : (crow rs weights caps a).tags.length = min weights.length caps.length := by
    simp [crow]
  rw [e1, list_sum_eq_getD, e2]
  simp only [crow_tags]
  rw [sum_ite_mem, inter_eq_right.2 (by unfold capIdx; exact filter_subset _ _)]

theorem ftag_cast (n : ℕ) (weights : List ℕ) (hw : weights.length < 2 ^ n) (a i : ℕ)
    (hi : i < weights.length) :
    (ftag weights a i : ℝ) = (weights.getD i 0 : ℝ) * ∏ c ∈ pmask n i, (bit a c : ℝ) := by
  rw [prod_bit_pmask n i a (by omega)]
  unfold ftag
  split_ifs <;> simp

/-! ## The core values at a pattern -/

/-- The core indicators of the pattern `a`. -/
noncomputable def patI (a : ℕ) : ℕ → ℝ := fun c => (bit a c : ℝ)

theorem crow_h_cast (rs weights : List ℕ) (caps : List (Option ℕ))
    (hw : weights.length < 2 ^ rs.length) (a : ℕ) :
    ((crow rs weights caps a).h : ℝ) =
      Hr (partsOf rs.length weights.length) (multOf rs.length weights) (patI a) := by
  rw [crow_h, Hr_partsOf rs.length weights hw]
  push_cast
  congr 1
  exact sum_congr rfl fun i hi => ftag_cast rs.length weights hw a i (mem_range.1 hi)

theorem crow_r_cast (rs weights : List ℕ) (caps : List (Option ℕ))
    (hw : weights.length < 2 ^ rs.length) (a : ℕ) :
    ((crow rs weights caps a).r : ℝ) =
      Rcap (KcOf rs.length weights caps) (multOf rs.length weights) (patI a) := by
  rw [crow_r, Rcap_KcOf rs.length weights caps hw]
  push_cast
  exact sum_congr rfl fun i hi => ftag_cast rs.length weights hw a i
    (mem_range.1 (capIdx_sub weights caps hi))

/-- The selected restore values at a pattern are the `z_S` of the present capped parts. -/
theorem crow_sel (rs weights : List ℕ) (caps : List (Option ℕ))
    (hw : weights.length < 2 ^ rs.length) (a : ℕ) (pres : Finset ℕ → Finset ℕ) (k : ℕ)
    (sel : ℕ → Bool) (hsel : ∀ i, sel i = decide (k ∈ pres (pmask rs.length i))) :
    ∑ i ∈ range weights.length,
        (if sel i then ((crow rs weights caps a).tags.getD i 0 : ℝ) else 0) =
      ∑ S ∈ (KcOf rs.length weights caps).filter (fun S => k ∈ pres S),
        zS (multOf rs.length weights) (patI a) S := by
  rw [sum_zS_present rs.length weights caps hw (patI a) (fun S => k ∈ pres S)]
  have hsub : (capIdx weights caps).filter (fun i => k ∈ pres (pmask rs.length i)) ⊆
      range weights.length := (filter_subset _ _).trans (capIdx_sub weights caps)
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro i hi
    obtain ⟨hic, hk⟩ := mem_filter.1 hi
    rw [hsel, decide_eq_true hk, if_pos rfl, crow_tags, if_pos hic]
    exact ftag_cast rs.length weights hw a i (mem_range.1 (capIdx_sub weights caps hic))
  · intro i _ hi
    rw [hsel]
    by_cases hk : k ∈ pres (pmask rs.length i)
    · rw [decide_eq_true hk, if_pos rfl, crow_tags]
      by_cases hic : i ∈ capIdx weights caps
      · exact absurd (mem_filter.2 ⟨hic, hk⟩) hi
      · rw [if_neg hic]; simp
    · rw [decide_eq_false hk]; simp

/-! ## One row at one stage -/

/-- **One row at one stage, abstractly.** The uncapped row cost plus the increments of the selected
parts is the row weight times `E_j [φ(h 2^j - r) + (T / r)(φ(h 2^j) - φ(h 2^j - r))]`, with `T` the
sum of the selected restore values. -/
theorem row_cost_eq (ρ : CRow) (P t np : ℕ) (ht : t ≤ P) (sel : ℕ → Bool) (s : Finset ℕ)
    (v : ℕ → ℝ) :
    (ρ.w : ℝ) * ∑ j ∈ s, v j * rowPhi t (2 * P - t) ρ.r ρ.h j +
        ∑ i ∈ range np, (if sel i then rowIncr ρ t (2 * P - t) i s v else 0) =
      (ρ.w : ℝ) * ∑ j ∈ s, v j * (phi P t ((ρ.h : ℝ) * 2 ^ j - ρ.r) +
        (∑ i ∈ range np, (if sel i then (ρ.tags.getD i 0 : ℝ) else 0)) / ρ.r *
          (phi P t ((ρ.h : ℝ) * 2 ^ j) - phi P t ((ρ.h : ℝ) * 2 ^ j - ρ.r))) := by
  have hrow : ∀ j, rowPhi t (2 * P - t) ρ.r ρ.h j = phi P t ((ρ.h : ℝ) * 2 ^ j - ρ.r) := by
    intro j
    unfold rowPhi phi
    push_cast [Nat.cast_sub (show t ≤ 2 * P by omega)]
    congr 1; ring_nf
  have hcap : ∀ j, GridRun.capPhi t (2 * P - t) ρ.r ρ.h j =
      phi P t ((ρ.h : ℝ) * 2 ^ j) - phi P t ((ρ.h : ℝ) * 2 ^ j - ρ.r) := by
    intro j
    rw [GridRun.capPhi_eq t P ρ.r ρ.h j (by omega)]
  have hinc : ∑ i ∈ range np, (if sel i then rowIncr ρ t (2 * P - t) i s v else 0) =
      (ρ.w : ℝ) * ((∑ i ∈ range np, (if sel i then (ρ.tags.getD i 0 : ℝ) else 0)) / ρ.r) *
        ∑ j ∈ s, v j * GridRun.capPhi t (2 * P - t) ρ.r ρ.h j := by
    have e : ∀ i ∈ range np, (if sel i then rowIncr ρ t (2 * P - t) i s v else 0) =
        (ρ.w : ℝ) * ((if sel i then (ρ.tags.getD i 0 : ℝ) else 0) / ρ.r) *
          ∑ j ∈ s, v j * GridRun.capPhi t (2 * P - t) ρ.r ρ.h j := by
      intro i _; unfold rowIncr; split_ifs <;> simp
    rw [sum_congr rfl e, ← sum_mul, ← mul_sum, ← sum_div]
  rw [hinc, mul_assoc, ← mul_add]
  congr 1
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [hrow, hcap]
  ring

/-- The capped cost of `GridCase.capPhi` at a pattern, in the coordinates of `crow`. -/
theorem capPhi_crow (rs weights : List ℕ) (caps : List (Option ℕ))
    (hw : weights.length < 2 ^ rs.length) (a : ℕ) (pres : Finset ℕ → Finset ℕ) (k : ℕ)
    (sel : ℕ → Bool) (hsel : ∀ i, sel i = decide (k ∈ pres (pmask rs.length i))) (P t : ℕ)
    (j : ℕ) :
    GridCase.capPhi P t (partsOf rs.length weights.length) (multOf rs.length weights)
        (KcOf rs.length weights caps) ((KcOf rs.length weights caps).filter (fun S => k ∈ pres S))
        (patI a) (2 ^ j) =
      phi P t (((crow rs weights caps a).h : ℝ) * 2 ^ j - (crow rs weights caps a).r) +
        (∑ i ∈ range weights.length,
          (if sel i then ((crow rs weights caps a).tags.getD i 0 : ℝ) else 0)) /
            (crow rs weights caps a).r *
          (phi P t (((crow rs weights caps a).h : ℝ) * 2 ^ j) -
            phi P t (((crow rs weights caps a).h : ℝ) * 2 ^ j - (crow rs weights caps a).r)) := by
  rw [crow_sel rs weights caps hw a pres k sel hsel, crow_h_cast rs weights caps hw,
    crow_r_cast rs weights caps hw]
  unfold GridCase.capPhi
  rw [sum_div, sum_mul]
  congr 1
  apply sum_congr rfl
  intro S _
  ring_nf

/-- **All rows at one stage.** The stage term of `GridRun.exactCapOn` for the rows
`ctables rs weights caps` (with `d = 2P - t`) is `∑_{patterns a} w_a ∑_{j ∈ s} v_j Φ_a(2^j)`, where
`Φ_a = GridCase.capPhi P t parts mult Kc A (I_a)` is the capped cost of eq:cap at the pattern `a`
and `A` the set of capped parts present at the stage. -/
theorem stage_rows_eq (rs weights : List ℕ) (caps : List (Option ℕ))
    (hw : weights.length < 2 ^ rs.length) (P t : ℕ) (ht : t ≤ P) (pres : Finset ℕ → Finset ℕ)
    (k : ℕ) (sel : ℕ → Bool) (hsel : ∀ i, sel i = decide (k ∈ pres (pmask rs.length i)))
    (s : Finset ℕ) (v : ℕ → ℝ) :
    rowsExactOn ((ctables rs weights caps).map CRow.toRow) t (2 * P - t) s v +
        ∑ i ∈ range weights.length,
          (if sel i then partIncr (ctables rs weights caps) t (2 * P - t) i s v else 0) =
      ∑ a ∈ range (2 ^ rs.length), (rowW rs rs.length a : ℝ) * ∑ j ∈ s, v j *
        GridCase.capPhi P t (partsOf rs.length weights.length) (multOf rs.length weights)
          (KcOf rs.length weights caps)
          ((KcOf rs.length weights caps).filter (fun S => k ∈ pres S)) (patI a) (2 ^ j) := by
  -- distribute the increments over the rows
  have hgen : ∀ rows : List CRow,
      rowsExactOn (rows.map CRow.toRow) t (2 * P - t) s v +
        ∑ i ∈ range weights.length,
          (if sel i then partIncr rows t (2 * P - t) i s v else 0) =
      (rows.map fun ρ => (ρ.w : ℝ) * ∑ j ∈ s, v j * rowPhi t (2 * P - t) ρ.r ρ.h j +
        ∑ i ∈ range weights.length,
          (if sel i then rowIncr ρ t (2 * P - t) i s v else 0)).sum := by
    intro rows
    induction rows with
    | nil => simp [rowsExactOn, partIncr]
    | cons ρ ρs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      simp only [rowsExactOn, partIncr, List.map_cons, List.sum_cons, CRow.toRow, List.map_map]
      have : ∀ i ∈ range weights.length,
          (if sel i then rowIncr ρ t (2 * P - t) i s v +
            (ρs.map fun ρ => rowIncr ρ t (2 * P - t) i s v).sum else 0) =
          (if sel i then rowIncr ρ t (2 * P - t) i s v else 0) +
          (if sel i then (ρs.map fun ρ => rowIncr ρ t (2 * P - t) i s v).sum else 0) := by
        intro i _; split_ifs <;> simp
      rw [sum_congr rfl this, sum_add_distrib]
      simp only [Function.comp_def]
      ring
  rw [hgen, ctables_eq, List.map_map, list_sum_range_map]
  apply sum_congr rfl
  intro a _
  simp only [Function.comp]
  rw [row_cost_eq _ P t _ ht, crow_w]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [capPhi_crow rs weights caps hw a pres k sel hsel P t j]

/-! ## The core expectation -/

/-- **The core expectation as the row average.** For a function of the core indicators that only
depends on the positions `< n`, `E_I F(I) = ∑_a w_a F(I_a) / ∏ r_i`. -/
theorem Ex_core_patI (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)]
    [∀ i, Nonempty (Rc i)] (rs : List ℕ)
    (hrs : ∀ i < rs.length, Fintype.card (Rc i) = rs.getD i 0) (F : (ℕ → ℝ) → ℝ)
    (hF : ∀ I I' : ℕ → ℝ, (∀ c < rs.length, I c = I' c) → F I = F I') :
    Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) rs.length F (fun _ => 0) =
      (∑ a ∈ range (2 ^ rs.length), (rowW rs rs.length a : ℝ) * F (patI a)) /
        (normR rs rs.length : ℝ) := by
  rw [Ex_core_patterns, sum_div]
  apply sum_congr rfl
  intro a _
  rw [patW_eq Rc rs rs.length a hrs,
    hF _ (patI a) (fun c hc => by simp only [patI]; exact fillv_lt _ _ _ _ hc)]
  ring

/-- `GridCase.capPhi` with the parts of `partsOf` only depends on the core positions `< n`. -/
theorem capPhi_congr' (n : ℕ) (weights : List ℕ) (caps : List (Option ℕ))
    (A : Finset (Finset ℕ)) (hA : A ⊆ KcOf n weights caps) (P t : ℝ) (I I' : ℕ → ℝ)
    (hI : ∀ c < n, I c = I' c) :
    GridCase.capPhi P t (partsOf n weights.length) (multOf n weights) (KcOf n weights caps) A I =
      GridCase.capPhi P t (partsOf n weights.length) (multOf n weights) (KcOf n weights caps)
        A I' := by
  have hsub : ∀ S ∈ partsOf n weights.length, S ⊆ range n := by
    intro S hS
    obtain ⟨i, -, rfl⟩ := mem_image.1 hS
    exact pmask_sub n i
  have hz : ∀ S ∈ partsOf n weights.length, zS (multOf n weights) I S =
      zS (multOf n weights) I' S := fun S hS => by
    unfold zS; congr 1
    exact prod_congr rfl fun c hc => hI c (mem_range.1 (hsub S hS hc))
  have hK : KcOf n weights caps ⊆ partsOf n weights.length := by
    intro S hS
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hS
    exact mem_image.2 ⟨i, capIdx_sub weights caps hi, rfl⟩
  have hH : Hr (partsOf n weights.length) (multOf n weights) I =
      Hr (partsOf n weights.length) (multOf n weights) I' := by
    unfold Hr; congr 1
    exact sum_congr rfl fun S hS => by have := hz S hS; unfold zS at this; exact this
  have hR : Rcap (KcOf n weights caps) (multOf n weights) I =
      Rcap (KcOf n weights caps) (multOf n weights) I' :=
    sum_congr rfl fun S hS => hz S (hK hS)
  funext x
  unfold GridCase.capPhi
  rw [hH, hR]
  congr 1
  exact sum_congr rfl fun S hS => by rw [hz S (hK (hA hS))]

end GridBridge

end NDCS
