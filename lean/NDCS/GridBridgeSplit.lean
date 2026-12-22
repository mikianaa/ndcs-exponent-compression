/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 8: the capped criterion split into the certificate's stages and the later ones

`NDCS/GridBridge.lean` (`grid_cap_bridge`) states the capped grid criterion with
`GridRun.exactCapOn` over *all* the stages `qs` of the slice. The certificate evaluates
`exactCapOn` only over the stages `k ≤ 2500` (`stagePrimes`, theorem `finite_bound_<key>` of
`NDCS/GridRun<key>.lean`); the later stages are handled by the continuation (Section 8, `after`),
which carries no caps. This file splits the stage list `qs = qs₁ ++ qs₂` accordingly
(ROADMAP, Theorem 4, gap 3 is the bound of the second part).

* `massAfter skip T qs k v`: the exact masses of `J'` after the non-skipped stages of `qs`
  (convolution with the untruncated `CertStep.lawPt` at each stage), as in `exactCapOn`.
* `exactCapOn_append`: `exactCapOn` over `qs₁ ++ qs₂` is `exactCapOn` over `qs₁` plus `exactCapOn`
  over `qs₂` from the masses `massAfter qs₁`.
* `exactCapOn_le_uncapped`: if every row has `∑_i x_i ≤ r` (true for `ctables`, `ctables_hrow`),
  the capped cost is at most the uncapped one, `GridCert.exactOn (uncap rows)`, where `uncap` sets
  `r = 0`: at `r = 0`, `rowPhi t (2P - t) 0 h j = φ_q(h 2^j)` (`GridCert.rowPhi_zero`), the stage cost
  of `NDCS/Stage.lean` without caps.
* `grid_cap_bridge_split`: **the criterion in the form "finite part + later stages"**:
  if for all large `M`
  `exactCapOn rows skip T (len weights) sel (range M) qs₁ k₀ δ₀ / ∏ r_i +
     exactOn (uncap rows) skip T (range M) qs₂ (k₀ + len qs₁) (massAfter skip T qs₁ k₀ δ₀) / ∏ r_i
     ≤ B`
  (`rows = ctables rs weights caps`, `sel = selOf …` over `qs₁ ++ qs₂`), then
  `1 ≤ coreMass + B`.
* `normR_eq_norm`: the normalisation `∏_{i < len rs} r_i` is `GridCert.norm rs = rs.prod`.

The expression bounded by `B` uses only `GridRun.exactCapOn`, `GridCert.exactOn`,
`CertStep.lawPt` (in `massAfter`) and `GridRun.ctables`; it is meant to be identified by unfolding
with the total cost of the agent `GridChain` (finite part by `exactCapOn` on `stagePrimes`, later
stages uncapped with untruncated `lawPt`). The selection hypothesis of `finite_bound_<key>` over
`qs₁ = stagePrimes` is `GridBridge.activeCount_selOf_prefix`.
-/
import NDCS.GridBridge

namespace NDCS

namespace GridBridge

open Finset CertStep GridCert GridCase GridRun Slice

set_option linter.unusedSectionVars false

/-! ## The masses after a list of stages -/

/-- The exact masses of `J'` after the non-skipped stages of `qs` (the first having paper index `k`),
from the masses `v`. -/
noncomputable def massAfter (skip T : List ℕ) : List ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | [], _, v => v
  | q :: qs, k, v =>
    if q ∈ skip then massAfter skip T qs (k + 1) v
    else massAfter skip T qs (k + 1) (conv (lawPt q (stageP q) (stageD T k q)) v)

theorem exactCapOn_append (rows : List CRow) (skip T : List ℕ) (np : ℕ) (sel : ℕ → ℕ → Bool)
    (s : Finset ℕ) : ∀ (qs₁ qs₂ : List ℕ) (k : ℕ) (v : ℕ → ℝ),
    exactCapOn rows skip T np sel s (qs₁ ++ qs₂) k v =
      exactCapOn rows skip T np sel s qs₁ k v +
        exactCapOn rows skip T np sel s qs₂ (k + qs₁.length) (massAfter skip T qs₁ k v)
  | [], qs₂, k, v => by simp [exactCapOn, massAfter]
  | q :: qs, qs₂, k, v => by
    rw [List.cons_append]
    simp only [exactCapOn, massAfter, List.length_cons]
    rw [show k + (qs.length + 1) = k + 1 + qs.length by omega]
    by_cases hq : q ∈ skip
    · rw [if_pos hq, if_pos hq, if_pos hq]
      exact exactCapOn_append rows skip T np sel s qs qs₂ (k + 1) v
    · rw [if_neg hq, if_neg hq, if_neg hq, exactCapOn_append rows skip T np sel s qs qs₂ (k + 1)]
      ring

theorem conv_lawPt_nonneg (T : List ℕ) (k q : ℕ) (hq : 2 ≤ q) (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j)
    (j : ℕ) : 0 ≤ conv (lawPt q (stageP q) (stageD T k q)) v j := by
  obtain ⟨hd, hx⟩ := stage_ok T k q hq
  exact conv_nonneg' _ _ (lawPt_nonneg _ _ _ hq hd hx) hv j

theorem massAfter_nonneg (skip T : List ℕ) : ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ),
    (∀ q ∈ qs, 2 ≤ q) → (∀ j, 0 ≤ v j) → ∀ j, 0 ≤ massAfter skip T qs k v j
  | [], _, _, _, hv, j => hv j
  | q :: qs, k, v, hq, hv, j => by
    simp only [massAfter]
    split_ifs
    · exact massAfter_nonneg skip T qs (k + 1) v (fun q' h => hq q' (List.mem_cons_of_mem _ h)) hv j
    · exact massAfter_nonneg skip T qs (k + 1) _ (fun q' h => hq q' (List.mem_cons_of_mem _ h))
        (conv_lawPt_nonneg T k q (hq q (List.mem_cons_self ..)) v hv) j

/-! ## Dropping the caps -/

/-- The rows with no restored amount (`r = 0`): the uncapped costs `φ_q(h 2^j)`. -/
def uncap (rows : List CRow) : List Row := rows.map fun ρ => ⟨ρ.w, ρ.h, 0⟩

theorem row_le_uncapped (ρ : CRow) (t d np : ℕ) (sel : ℕ → Bool) (s : Finset ℕ) (v : ℕ → ℝ)
    (hv0 : ∀ j, 0 ≤ v j) (hrow : ∑ i ∈ range np, ρ.tags.getD i 0 ≤ ρ.r) :
    (ρ.w : ℝ) * ∑ j ∈ s, v j * rowPhi t d ρ.r ρ.h j +
      ∑ i ∈ range np, (if sel i then rowIncr ρ t d i s v else 0) ≤
      (ρ.w : ℝ) * ∑ j ∈ s, v j * rowPhi t d 0 ρ.h j := by
  set C := ∑ j ∈ s, v j * GridRun.capPhi t d ρ.r ρ.h j
  have hC : 0 ≤ C := sum_nonneg fun j _ => mul_nonneg (hv0 j) (GridRun.capPhi_nonneg _ _ _ _ _)
  have hw : (0 : ℝ) ≤ ρ.w := Nat.cast_nonneg _
  have hsel : ∑ i ∈ range np, (if sel i then rowIncr ρ t d i s v else 0) ≤ ρ.w * C := by
    calc ∑ i ∈ range np, (if sel i then rowIncr ρ t d i s v else 0)
        ≤ ∑ i ∈ range np, rowIncr ρ t d i s v := by
          apply sum_le_sum; intro i _
          have : 0 ≤ rowIncr ρ t d i s v := by unfold rowIncr; positivity
          split_ifs <;> linarith
      _ = ρ.w * ((∑ i ∈ range np, (ρ.tags.getD i 0 : ℝ)) / ρ.r) * C := by
          unfold rowIncr; rw [← sum_mul, ← mul_sum, sum_div]
      _ ≤ ρ.w * 1 * C := by
          apply mul_le_mul_of_nonneg_right _ hC
          apply mul_le_mul_of_nonneg_left _ hw
          rcases Nat.eq_zero_or_pos ρ.r with hr | hr
          · rw [hr]; simp
          · rw [div_le_one (by exact_mod_cast hr)]; exact_mod_cast hrow
      _ = ρ.w * C := by ring
  have hmain : (ρ.w : ℝ) * ∑ j ∈ s, v j * rowPhi t d ρ.r ρ.h j + ρ.w * C =
      (ρ.w : ℝ) * ∑ j ∈ s, v j * rowPhi t d 0 ρ.h j := by
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl; intro j _
    unfold rowPhi GridRun.capPhi
    rw [← mul_add, ← add_div]
    congr 2
    rw [show 2 * (ρ.h : ℝ) * 2 ^ j - t - 2 * ρ.r = (2 * (ρ.h : ℝ) * 2 ^ j - t) - 2 * ρ.r by ring,
      pos_add_min _ _ (Nat.cast_nonneg _)]
    simp
  linarith

theorem rows_le_uncapped (t d np : ℕ) (sel : ℕ → Bool) (s : Finset ℕ) (v : ℕ → ℝ)
    (hv0 : ∀ j, 0 ≤ v j) : ∀ (rows : List CRow),
    (∀ ρ ∈ rows, ∑ i ∈ range np, ρ.tags.getD i 0 ≤ ρ.r) →
    rowsExactOn (rows.map CRow.toRow) t d s v +
      ∑ i ∈ range np, (if sel i then partIncr rows t d i s v else 0) ≤
      rowsExactOn (uncap rows) t d s v
  | [], _ => by simp [rowsExactOn, partIncr, uncap]
  | ρ :: ρs, hrow => by
    have h1 := row_le_uncapped ρ t d np sel s v hv0 (hrow ρ (List.mem_cons_self ..))
    have h2 := rows_le_uncapped t d np sel s v hv0 ρs
      (fun ρ' h => hrow ρ' (List.mem_cons_of_mem _ h))
    have e : ∀ i ∈ range np, (if sel i then partIncr (ρ :: ρs) t d i s v else 0) =
        (if sel i then rowIncr ρ t d i s v else 0) +
          (if sel i then partIncr ρs t d i s v else 0) := by
      intro i _; simp only [partIncr, List.map_cons, List.sum_cons]; split_ifs <;> simp
    rw [sum_congr rfl e, sum_add_distrib]
    simp only [rowsExactOn, uncap, List.map_cons, List.sum_cons, CRow.toRow] at h2 ⊢
    linarith

/-- **The capped cost is at most the uncapped one** (for rows with `∑_i x_i ≤ r`). -/
theorem exactCapOn_le_uncapped (rows : List CRow) (skip T : List ℕ) (np : ℕ)
    (sel : ℕ → ℕ → Bool) (s : Finset ℕ)
    (hrow : ∀ ρ ∈ rows, ∑ i ∈ range np, ρ.tags.getD i 0 ≤ ρ.r) :
    ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ), (∀ q ∈ qs, 2 ≤ q) → (∀ j, 0 ≤ v j) →
    exactCapOn rows skip T np sel s qs k v ≤ exactOn (uncap rows) skip T s qs k v
  | [], _, _, _, _ => by simp [exactCapOn, exactOn]
  | q :: qs, k, v, hq, hv => by
    simp only [exactCapOn, exactOn]
    have hq' : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    split_ifs
    · exact exactCapOn_le_uncapped rows skip T np sel s hrow qs (k + 1) v hq' hv
    · have h1 := rows_le_uncapped (stageT T k (stageP q)) (stageD T k q) np (fun i => sel i k) s v
        hv rows hrow
      have h2 := exactCapOn_le_uncapped rows skip T np sel s hrow qs (k + 1) _ hq'
        (conv_lawPt_nonneg T k q (hq q (List.mem_cons_self ..)) v hv)
      linarith

/-- The rows of `ctables` restore at most their count: `∑_i x_i ≤ r` (in fact `=`). -/
theorem ctables_hrow (rs weights : List ℕ) (caps : List (Option ℕ)) :
    ∀ ρ ∈ ctables rs weights caps, ∑ i ∈ range weights.length, ρ.tags.getD i 0 ≤ ρ.r := by
  intro ρ hρ
  rw [ctables_eq, List.mem_map] at hρ
  obtain ⟨a, -, rfl⟩ := hρ
  rw [crow_r]
  simp only [crow_tags]
  rw [sum_ite_mem, inter_eq_right.2 (capIdx_sub weights caps)]

/-- The normalisation `∏_{i < len rs} r_i` is `GridCert.norm rs`. -/
theorem normR_eq_norm : ∀ rs : List ℕ, normR rs rs.length = GridCert.norm rs
  | [] => by simp [normR, GridCert.norm]
  | x :: xs => by
    have ih := normR_eq_norm xs
    unfold normR GridCert.norm at *
    rw [List.length_cons, prod_range_succ', List.prod_cons, ← ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-! ## The split criterion -/

section split

variable {ι : Type*} {κ : Type*} [DecidableEq κ]
variable {Rc : ℕ → Type} [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)] [∀ i, Nonempty (Rc i)]
variable {Y : ℕ → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]

/-- **The capped criterion split into the certificate's stages `qs₁` and the later stages `qs₂`**,
with the caps dropped on `qs₂`. See the module docstring. -/
theorem grid_cap_bridge_split (rs weights : List ℕ) (caps : List (Option ℕ))
    {K : ℕ} {I : Finset ι} {cls : ι → SClass (Space Unit Rc rs.length) Y}
    {q e P t R : ℕ → ℕ} {key : ι → κ} {Acore : ι → (i : ℕ) → Finset (Rc i)}
    {cpart : ι → Finset ℕ} {pres : Finset ℕ → Finset ℕ} {cap : Finset ℕ → ℕ}
    (h : GridCapHyp Rc Y rs.length K I cls q e P t R key Acore cpart
      (partsOf rs.length weights.length) (multOf rs.length weights)
      (KcOf rs.length weights caps) pres cap)
    (hw : weights.length < 2 ^ rs.length)
    (hrs : ∀ i < rs.length, Fintype.card (Rc i) = rs.getD i 0)
    (skip T qs₁ qs₂ : List ℕ) (k₀ : ℕ) (hK : K = (stagesOf skip T (qs₁ ++ qs₂) k₀).length)
    (hq : ∀ k < K, q k = sq (stagesOf skip T (qs₁ ++ qs₂) k₀) k)
    (hP : ∀ k < K, P k = stageP (q k))
    (ht : ∀ k < K, t k = stt (stagesOf skip T (qs₁ ++ qs₂) k₀) k)
    (hR1 : ∀ k < K, q k = P k → R k = 1)
    (hq2 : ∀ q ∈ qs₁ ++ qs₂, 2 ≤ q)
    (B : ℝ) (M₀ : ℕ)
    (hB : ∀ M ≥ M₀,
      exactCapOn (ctables rs weights caps) skip T weights.length
          (selOf rs.length pres skip (qs₁ ++ qs₂) k₀) (range M) qs₁ k₀ delta0 /
          (normR rs rs.length : ℝ) +
        exactOn (uncap (ctables rs weights caps)) skip T (range M) qs₂ (k₀ + qs₁.length)
          (massAfter skip T qs₁ k₀ delta0) / (normR rs rs.length : ℝ) ≤ B) :
    1 ≤ coreMass (mCore Rc rs.length) I cls + B := by
  refine grid_cap_bridge rs weights caps h hw hrs skip T (qs₁ ++ qs₂) k₀ hK hq hP ht hR1 B M₀
    (fun M hM => le_trans ?_ (hB M hM))
  have hnorm : (0 : ℝ) ≤ normR rs rs.length := Nat.cast_nonneg _
  rw [exactCapOn_append, add_div]
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ hnorm
  apply exactCapOn_le_uncapped _ _ _ _ _ _ (ctables_hrow rs weights caps)
  · exact fun q hq' => hq2 q (List.mem_append_right _ hq')
  · exact massAfter_nonneg skip T qs₁ k₀ delta0 (fun q hq' => hq2 q (List.mem_append_left _ hq'))
      delta0_nonneg

end split

end GridBridge

end NDCS
