/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Sections 5 and 8: the capped grid criterion in the form of the certificate program

`NDCS/GridCaseCap.lean` proves the capped grid criterion (eq:cap) at the level of expectations over
the truncated laws of `Y` and with the stages indexed `0, …, K-1` over the non-skipped primes of the
slice. The certificate `NDCS/GridRun.lean` (and the per-key files `NDCS/GridRun<key>.lean`, theorem
`finite_bound_<key>`) bounds `GridRun.exactCapOn`: the row average (rows `ctables rs weights caps`,
with the restore lists) of the uncapped costs plus the increments of the selected capped parts, along
the exact convolutions of the *untruncated* laws `CertStep.lawPt`, with the paper's stage index
(`k = 3` for `q = 5`, skipped primes counted). This file joins the two (ROADMAP, Theorem 4, gaps 1
and 2).

## Main results

* `grid_cap_bridge`: **the capped criterion in the form of `exactCapOn`.** For a covering family on a
  grid slice satisfying `GridCase.GridCapHyp` with the parts, multiplicities and capped parts of
  `(rs, weights, caps)` (`partsOf`, `multOf`, `KcOf` of `NDCS/GridBridgeRows.lean`), with the stages
  of the slice the non-skipped primes of `qs` from the paper index `k₀` on (as in
  `GridCase.grid_cert_criterion`), and `R_k = 1` where `q_k = P_k`: if for all large `M`
  `exactCapOn (ctables rs weights caps) skip T (len weights) sel (range M) qs k₀ δ₀ / ∏ r_i ≤ B`,
  with the selection `sel = selOf … pres …` ("the part `i` is present at the paper stage `k`"), then
  `1 ≤ coreMass + B`.
* `activeCount_selOf`: the selection satisfies GridRun's hypothesis: every part `i` with a nonzero
  restore value (`keep`) is selected at no more than `caps[i]` non-skipped stages
  (`activeCount skip sel i qs k₀ ≤ (capSizes caps)[i]`), from `pres_card` (`|pres S| ≤ c_S`) and the
  link `cap S ≤ caps[i]`; `activeCount_selOf_prefix` gives the same over any prefix `qs₁` of `qs`
  (e.g. `stagePrimes`, the stages `k ≤ 2500` of the certificate).
* `GridBridge.grid_cap_bridge_split` (in `NDCS/GridBridgeSplit.lean`): **the form for the assembly
  with the continuation.** With `qs = qs₁ ++ qs₂` (the stages of the finite certificate, then the
  later ones): if for all large `M`
  `exactCapOn rows skip T np sel (range M) qs₁ k₀ δ₀ / ∏ r_i +
     GridCert.exactOn (uncap rows) skip T (range M) qs₂ (k₀ + len qs₁) (massAfter skip T qs₁ k₀ δ₀)
       / ∏ r_i ≤ B`,
  then `1 ≤ coreMass + B`. Here `massAfter` are the exact masses of `J'` after the stages of `qs₁`
  (untruncated `lawPt`), and `uncap rows` are the rows with `r = 0`, i.e. at the later stages the
  uncapped cost `E_rows ∑_j Pr(J' = j) φ_q(h 2^j)` (`GridCert.rowPhi_zero`): the caps are simply
  dropped after `qs₁` (`exactCapOn_le_uncapped`, using `∑_i x_i ≤ r` for the rows of `ctables`).
  `NDCS/GridBridge5t.lean` instantiates it with the kernel-checked `finite_bound_5t`.

## How the chain goes

1. `Slice.slice_criterion_pow` and `GridCase.stage_le_gen` with the capped cost
   `Φ_{k,I}(x) = GridCase.capPhi P_k t_k parts mult Kc A_k I x` (`A_k` the capped parts present at
   stage `k`; this is `GridCase.stage_le_cap` before splitting `Φ` into main part and increments).
2. `Ex_trunc_le` (`NDCS/GridBridgeDom.lean`): the truncated `Y`'s are replaced by the full laws `lawPt`, up to an
   error `Pr(J'_k ≥ M) Φ_{k,I}(2^N)` that vanishes as `M → ∞` (`le_of_vanish`).
3. `Ex_core_patI`, `stage_rows_eq` (`NDCS/GridBridgeRows.lean`): the core expectation is the row average over
   `ctables`, and at each stage the row costs are exactly the stage term of `exactCapOn`.
4. `exactCapOn_eq_capList`, `capList_eq_sum`: `exactCapOn` with the paper index (skipped primes
   counted, `cidx`) is the sum over the case stages `0, …, K-1`.

## Use downstream

`finite_bound_<key>` (NDCS/GridRun<key>.lean) bounds `core · W + W · exactCapOn … stagePrimes 3 δ₀`
for every selection with the `activeCount` bound, which `activeCount_selOf_prefix` provides. The
later stages are bounded by the continuation (`NDCS/ContRun.lean`) applied to `massAfter`; the agent
`GridChain` defines the total cost `GridChain.totalCost` as the finite part (`exactCapOn` on the
certificate's stages) followed by the uncapped costs at the later stages with untruncated `lawPt`. The
quantity bounded by `B` in `grid_cap_bridge_split` is written with existing definitions only
(`GridRun.exactCapOn`, `GridCert.exactOn`, `CertStep.lawPt` through `massAfter`) so that a later round
can identify it with `GridChain.totalCost` by unfolding. What is *not* proved here: the instantiation
of `GridCapHyp` for a concrete key (count, caps, presence sets), and that the slice's stage list is
`stagePrimes ++ (later primes)`.
-/
import NDCS.GridBridgeDom
import NDCS.GridBridgeRows

namespace NDCS

namespace GridBridge

open Finset CertStep GridCert GridCase GridRun Slice

set_option linter.unusedSectionVars false

/-! ## The stage index -/

/-- `cidx skip qs k k''`: the number of non-skipped primes of `qs` (the first one having paper index
`k`) with paper index `< k''`, i.e. the case stage index of the paper stage `k''`. -/
def cidx (skip : List ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | q :: qs, k, k'' =>
    if k'' ≤ k then 0 else (if q ∈ skip then 0 else 1) + cidx skip qs (k + 1) k''

/-- **The selection in the paper index**: the part `i` is selected at the paper stage `k''` iff the
case stage index of `k''` lies in `pres (pmask n i)`. -/
def selOf (n : ℕ) (pres : Finset ℕ → Finset ℕ) (skip qs : List ℕ) (k₀ : ℕ) (i k'' : ℕ) : Bool :=
  decide (cidx skip qs k₀ k'' ∈ pres (pmask n i))

/-- `exactCapOn` over an explicit list of stages, with the selection in the case index. -/
noncomputable def capList (rows : List CRow) (np : ℕ) (selC : ℕ → ℕ → Bool) (s : Finset ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ → (ℕ → ℝ) → ℝ
  | [], _, _ => 0
  | x :: st, c, v => rowsExactOn (rows.map CRow.toRow) x.2.1 x.2.2 s v +
      ∑ i ∈ range np, (if selC i c then partIncr rows x.2.1 x.2.2 i s v else 0) +
      capList rows np selC s st (c + 1) (conv (lawPt x.1 (stageP x.1) x.2.2) v)

theorem exactCapOn_eq_capList (rows : List CRow) (skip T : List ℕ) (np : ℕ)
    (sel selC : ℕ → ℕ → Bool) (s : Finset ℕ) : ∀ (qs : List ℕ) (k c : ℕ) (v : ℕ → ℝ),
    (∀ i k'', k ≤ k'' → sel i k'' = selC i (c + cidx skip qs k k'')) →
    exactCapOn rows skip T np sel s qs k v = capList rows np selC s (stagesOf skip T qs k) c v
  | [], _, _, _, _ => rfl
  | q :: qs, k, c, v, hsel => by
    simp only [exactCapOn, stagesOf]
    by_cases hq : q ∈ skip
    · rw [if_pos hq, if_pos hq]
      apply exactCapOn_eq_capList rows skip T np sel selC s qs (k + 1) c v
      intro i k'' hk
      rw [hsel i k'' (by omega)]
      simp only [cidx, if_neg (show ¬ k'' ≤ k by omega), if_pos hq, zero_add]
    · rw [if_neg hq, if_neg hq]
      simp only [capList]
      have h0 : ∀ i, sel i k = selC i c := fun i => by
        rw [hsel i k le_rfl]; simp [cidx]
      simp only [h0]
      congr 1
      apply exactCapOn_eq_capList rows skip T np sel selC s qs (k + 1) (c + 1)
      intro i k'' hk
      rw [hsel i k'' (by omega)]
      simp only [cidx, if_neg (show ¬ k'' ≤ k by omega), if_neg hq]
      congr 1; omega

theorem capList_eq_sum (rows : List CRow) (np : ℕ) (selC : ℕ → ℕ → Bool) (s : Finset ℕ) :
    ∀ (st : List (ℕ × ℕ × ℕ)) (c : ℕ) (v : ℕ → ℝ), capList rows np selC s st c v =
      ∑ m ∈ range st.length, (rowsExactOn (rows.map CRow.toRow) (stt st m) (std st m) s
          (iterConvV (stLaw st) v m) +
        ∑ i ∈ range np, (if selC i (c + m) then
          partIncr rows (stt st m) (std st m) i s (iterConvV (stLaw st) v m) else 0))
  | [], _, _ => by simp [capList]
  | x :: st, c, v => by
    rw [capList, capList_eq_sum rows np selC s st (c + 1), List.length_cons, sum_range_succ']
    have e : ∀ m ∈ range st.length,
        rowsExactOn (rows.map CRow.toRow) (stt st m) (std st m) s
          (iterConvV (stLaw st) (conv (lawPt x.1 (stageP x.1) x.2.2) v) m) +
        ∑ i ∈ range np, (if selC i (c + 1 + m) then partIncr rows (stt st m) (std st m) i s
          (iterConvV (stLaw st) (conv (lawPt x.1 (stageP x.1) x.2.2) v) m) else 0) =
        rowsExactOn (rows.map CRow.toRow) (stt (x :: st) (m + 1)) (std (x :: st) (m + 1)) s
          (iterConvV (stLaw (x :: st)) v (m + 1)) +
        ∑ i ∈ range np, (if selC i (c + (m + 1)) then partIncr rows (stt (x :: st) (m + 1))
          (std (x :: st) (m + 1)) i s (iterConvV (stLaw (x :: st)) v (m + 1)) else 0) := by
      intro m _
      rw [iterConvV_succ, show c + 1 + m = c + (m + 1) by omega]
      rfl
    rw [sum_congr rfl e]
    simp only [add_zero]
    have e0 : iterConvV (stLaw (x :: st)) v 0 = v := rfl
    rw [e0, add_comm]
    rfl

theorem iterConv_congr (p p' : ℕ → ℕ → ℝ) : ∀ m, (∀ i < m, p i = p' i) →
    iterConv p m = iterConv p' m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [iterConv]
    rw [h m (by omega), iterConv_congr p p' m (fun i hi => h i (by omega))]

/-! ## Counting the selected stages -/

theorem activeCount_eq (skip T : List ℕ) (sel selC : ℕ → ℕ → Bool) (i : ℕ) :
    ∀ (qs : List ℕ) (k c : ℕ),
    (∀ k'', k ≤ k'' → sel i k'' = selC i (c + cidx skip qs k k'')) →
    activeCount skip sel i qs k =
      ((range (stagesOf skip T qs k).length).filter (fun m => selC i (c + m) = true)).card
  | [], _, _, _ => by simp [activeCount, stagesOf]
  | q :: qs, k, c, hsel => by
    simp only [activeCount, stagesOf]
    by_cases hq : q ∈ skip
    · rw [if_pos hq, if_pos hq, zero_add]
      apply activeCount_eq skip T sel selC i qs (k + 1) c
      intro k'' hk
      rw [hsel k'' (by omega)]
      simp only [cidx, if_neg (show ¬ k'' ≤ k by omega), if_pos hq, zero_add]
    · rw [if_neg hq, if_neg hq, List.length_cons]
      rw [activeCount_eq skip T sel selC i qs (k + 1) (c + 1) (fun k'' hk => by
        rw [hsel k'' (by omega)]
        simp only [cidx, if_neg (show ¬ k'' ≤ k by omega), if_neg hq]
        congr 1; omega)]
      rw [card_filter, card_filter, sum_range_succ']
      have h0 : sel i k = selC i c := by rw [hsel k le_rfl]; simp [cidx]
      rw [h0, add_zero, add_comm]
      congr 1
      apply sum_congr rfl
      intro m _
      rw [show c + 1 + m = c + (m + 1) by omega]

theorem activeCount_append (skip : List ℕ) (sel : ℕ → ℕ → Bool) (i : ℕ) :
    ∀ (qs₁ qs₂ : List ℕ) (k : ℕ), activeCount skip sel i (qs₁ ++ qs₂) k =
      activeCount skip sel i qs₁ k + activeCount skip sel i qs₂ (k + qs₁.length)
  | [], _, _ => by simp [activeCount]
  | q :: qs, qs₂, k => by
    simp only [List.cons_append, activeCount, activeCount_append skip sel i qs qs₂ (k + 1),
      List.length_cons]
    rw [show k + 1 + qs.length = k + (qs.length + 1) by omega]
    ring

theorem capSizes_getD (caps : List (Option ℕ)) (i : ℕ) :
    (capSizes caps).getD i 0 = (caps.getD i none).getD 0 := by
  unfold capSizes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases caps[i]? <;> rfl

theorem keep_ctables (rs weights : List ℕ) (caps : List (Option ℕ)) (i : ℕ)
    (h : keep (ctables rs weights caps) i = true) : i ∈ capIdx weights caps := by
  unfold keep at h
  rw [List.any_eq_true] at h
  obtain ⟨ρ, hρ, hne⟩ := h
  rw [ctables_eq, List.mem_map] at hρ
  obtain ⟨a, -, rfl⟩ := hρ
  rw [crow_tags] at hne
  by_contra hi
  rw [if_neg hi] at hne
  exact absurd hne (by decide)

section main

variable {ι : Type*} {κ : Type*} [DecidableEq κ]
variable {Rc : ℕ → Type} [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)] [∀ i, Nonempty (Rc i)]
variable {Y : ℕ → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]

/-- **The selection hypothesis of `GridRun`.** Every part with a nonzero restore value is selected at
no more than `caps[i]` non-skipped stages. -/
theorem activeCount_selOf {nC K : ℕ} {I : Finset ι} {cls : ι → SClass (Space Unit Rc nC) Y}
    {q e P t R : ℕ → ℕ} {key : ι → κ} {Acore : ι → (i : ℕ) → Finset (Rc i)}
    {cpart : ι → Finset ℕ} {parts : Finset (Finset ℕ)} {mult : Finset ℕ → ℕ}
    {pres : Finset ℕ → Finset ℕ} {cap : Finset ℕ → ℕ}
    (rs weights : List ℕ) (caps : List (Option ℕ))
    (h : GridCapHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult
      (KcOf rs.length weights caps) pres cap)
    (hcap : ∀ i ∈ capIdx weights caps, cap (pmask rs.length i) ≤ (caps.getD i none).getD 0)
    (skip T qs : List ℕ) (k₀ : ℕ) (hK : K = (stagesOf skip T qs k₀).length)
    (i : ℕ) (hi : keep (ctables rs weights caps) i = true) :
    activeCount skip (selOf rs.length pres skip qs k₀) i qs k₀ ≤ (capSizes caps).getD i 0 := by
  have hic := keep_ctables rs weights caps i hi
  have hS : pmask rs.length i ∈ KcOf rs.length weights caps := mem_image.2 ⟨i, hic, rfl⟩
  rw [activeCount_eq skip T (selOf rs.length pres skip qs k₀)
    (fun i m => decide (m ∈ pres (pmask rs.length i))) i qs k₀ 0
    (fun k'' _ => by simp [selOf]), ← hK, capSizes_getD]
  refine le_trans ?_ ((h.pres_card _ hS).trans (hcap i hic))
  apply card_le_card
  intro m hm
  simpa using (mem_filter.1 hm).2

/-- The selection hypothesis over a prefix `qs₁` of the stage list (e.g. the stages of the finite
certificate). -/
theorem activeCount_selOf_prefix {nC K : ℕ} {I : Finset ι}
    {cls : ι → SClass (Space Unit Rc nC) Y}
    {q e P t R : ℕ → ℕ} {key : ι → κ} {Acore : ι → (i : ℕ) → Finset (Rc i)}
    {cpart : ι → Finset ℕ} {parts : Finset (Finset ℕ)} {mult : Finset ℕ → ℕ}
    {pres : Finset ℕ → Finset ℕ} {cap : Finset ℕ → ℕ}
    (rs weights : List ℕ) (caps : List (Option ℕ))
    (h : GridCapHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult
      (KcOf rs.length weights caps) pres cap)
    (hcap : ∀ i ∈ capIdx weights caps, cap (pmask rs.length i) ≤ (caps.getD i none).getD 0)
    (skip T qs₁ qs₂ : List ℕ) (k₀ : ℕ) (hK : K = (stagesOf skip T (qs₁ ++ qs₂) k₀).length)
    (i : ℕ) (hi : keep (ctables rs weights caps) i = true) :
    activeCount skip (selOf rs.length pres skip (qs₁ ++ qs₂) k₀) i qs₁ k₀ ≤
      (capSizes caps).getD i 0 := by
  have := activeCount_selOf rs weights caps h hcap skip T (qs₁ ++ qs₂) k₀ hK i hi
  rw [activeCount_append] at this
  omega

/-! ## Auxiliary facts on the capped cost -/

theorem capPhi_nonneg (P t : ℝ) (hd : 0 < 2 * P - t) (parts : Finset (Finset ℕ))
    (mult : Finset ℕ → ℕ) (Kc A : Finset (Finset ℕ)) (hA : A ⊆ Kc) (I : ℕ → ℝ)
    (hI : ∀ c, 0 ≤ I c) (x : ℝ) : 0 ≤ GridCase.capPhi P t parts mult Kc A I x := by
  have hz : ∀ S, 0 ≤ zS mult I S := zS_nonneg mult I hI
  have hR0 : 0 ≤ Rcap Kc mult I := sum_nonneg fun S _ => hz S
  have hΘ0 : 0 ≤ ∑ S ∈ A, zS mult I S / Rcap Kc mult I :=
    sum_nonneg fun S _ => div_nonneg (hz S) hR0
  have hΘ1 : ∑ S ∈ A, zS mult I S / Rcap Kc mult I ≤ 1 := by
    rw [← sum_div]
    have hle : ∑ S ∈ A, zS mult I S ≤ Rcap Kc mult I :=
      sum_le_sum_of_subset_of_nonneg hA fun S _ _ => hz S
    rcases hR0.lt_or_eq with hR | hR
    · rw [div_le_one hR]; exact hle
    · rw [← hR, div_zero]; norm_num
  rw [GridCase.capPhi_eq]
  have := phi_nonneg P t hd (Hr parts mult I * x - Rcap Kc mult I)
  have := phi_nonneg P t hd (Hr parts mult I * x - Rcap Kc mult I + Rcap Kc mult I)
  have := sub_nonneg.2 hΘ1
  positivity

theorem capPhi_mono (P t : ℝ) (hd : 0 < 2 * P - t) (parts : Finset (Finset ℕ))
    (mult : Finset ℕ → ℕ) (Kc A : Finset (Finset ℕ)) (hA : A ⊆ Kc) (I : ℕ → ℝ)
    (hI : ∀ c, 0 ≤ I c) (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    GridCase.capPhi P t parts mult Kc A I x ≤ GridCase.capPhi P t parts mult Kc A I y := by
  have := (chordMono_capPhi P t hd parts mult Kc A hA I hI 1 zero_le_one y).2 x y hx hxy le_rfl
  simpa only [one_mul] using this

theorem Ex_smul (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ) (c : ℝ) (K : ℕ)
    (f : (ℕ → ℝ) → ℝ) (v : ℕ → ℝ) :
    Ex π B val K (fun w => c * f w) v = c * Ex π B val K f v := by
  have := Ex_sum π B val ({0} : Finset ℕ) (fun _ => c) (fun _ => f) K v
  simpa only [sum_singleton] using this

theorem vanish_add (f g : ℕ → ℝ) (hf : Vanish f) (hg : Vanish g) : Vanish (fun M => f M + g M) := by
  intro ε hε
  obtain ⟨A, hA⟩ := hf (ε / 2) (by linarith)
  obtain ⟨B, hB⟩ := hg (ε / 2) (by linarith)
  exact ⟨max A B, fun j hj => by
    have := hA j (le_trans (le_max_left _ _) hj)
    have := hB j (le_trans (le_max_right _ _) hj)
    simp only; linarith⟩

theorem vanish_mul (f : ℕ → ℝ) (e : ℝ) (he : 0 ≤ e) (hf : Vanish f) :
    Vanish (fun M => f M * e) := by
  intro ε hε
  obtain ⟨A, hA⟩ := hf (ε / (e + 1)) (by positivity)
  refine ⟨A, fun j hj => ?_⟩
  have h1 : f j * e ≤ ε / (e + 1) * e := mul_le_mul_of_nonneg_right (hA j hj) he
  have h2 : ε / (e + 1) * e ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  simp only; linarith

theorem vanish_sum (K : ℕ) (c : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (he : ∀ m, 0 ≤ e m)
    (hc : ∀ m < K, Vanish (c m)) : Vanish (fun M => ∑ m ∈ range K, c m M * e m) := by
  induction K with
  | zero => intro ε hε; exact ⟨0, fun j _ => by simp; exact hε.le⟩
  | succ K ih =>
    simp only [sum_range_succ]
    exact vanish_add _ _ (ih fun m hm => hc m (by omega)) (vanish_mul _ _ (he K) (hc K (by omega)))

/-! ## The main theorem -/

/-- **The capped grid criterion in the form of the certificate (`GridRun.exactCapOn`).**
See the module docstring. -/
theorem grid_cap_bridge (rs weights : List ℕ) (caps : List (Option ℕ))
    {K : ℕ} {I : Finset ι} {cls : ι → SClass (Space Unit Rc rs.length) Y}
    {q e P t R : ℕ → ℕ} {key : ι → κ} {Acore : ι → (i : ℕ) → Finset (Rc i)}
    {cpart : ι → Finset ℕ} {pres : Finset ℕ → Finset ℕ} {cap : Finset ℕ → ℕ}
    (h : GridCapHyp Rc Y rs.length K I cls q e P t R key Acore cpart
      (partsOf rs.length weights.length) (multOf rs.length weights)
      (KcOf rs.length weights caps) pres cap)
    (hw : weights.length < 2 ^ rs.length)
    (hrs : ∀ i < rs.length, Fintype.card (Rc i) = rs.getD i 0)
    (skip T qs : List ℕ) (k₀ : ℕ) (hK : K = (stagesOf skip T qs k₀).length)
    (hq : ∀ k < K, q k = sq (stagesOf skip T qs k₀) k)
    (hP : ∀ k < K, P k = stageP (q k))
    (ht : ∀ k < K, t k = stt (stagesOf skip T qs k₀) k)
    (hR1 : ∀ k < K, q k = P k → R k = 1)
    (B : ℝ) (M₀ : ℕ)
    (hB : ∀ M ≥ M₀, exactCapOn (ctables rs weights caps) skip T weights.length
        (selOf rs.length pres skip qs k₀) (range M) qs k₀ delta0 / (normR rs rs.length : ℝ) ≤ B) :
    1 ≤ coreMass (mCore Rc rs.length) I cls + B := by
  classical
  set parts := partsOf rs.length weights.length
  set mult := multOf rs.length weights
  set Kc := KcOf rs.length weights caps
  set st := stagesOf skip T qs k₀
  set A : ℕ → Finset (Finset ℕ) := fun m => Kc.filter (fun S => m ∈ pres S)
  set Φ : ℕ → (ℕ → ℝ) → ℝ → ℝ := fun m I x =>
    GridCase.capPhi (P m) (t m) parts mult Kc (A m) I x
  set full := fullLaw q P t
  set N := Ntot R K 0
  have hA : ∀ m, A m ⊆ Kc := fun m => filter_subset _ _
  have hnorm : (0 : ℝ) < normR rs rs.length := by
    unfold normR; push_cast
    exact prod_pos fun i hi => by
      rw [← hrs i (mem_range.1 hi)]; exact_mod_cast Fintype.card_pos
  -- 1. the slice criterion
  have hc := slice_criterion_pow (mCore Rc rs.length) (mCore_nonneg Rc rs.length) (mCore_sum Rc rs.length)
    (deltaS P t) h.delta_lt I cls K h.stage_lt h.covers q e (fun i => by have := h.q_two i; omega)
    h.card_Y h.one_le_qδ h.prefix_ok
  -- 2. each stage is bounded by the capped cost with the truncated `Y`
  have hstage : ∀ m < K, rep (mu (mCore Rc rs.length) (coverAt I cls) (deltaS P t))
      (uTail q e (deltaS P t)) (fun i => e i + 1)
      (I.filter (fun l => (cls l).stage = some m)) (fun l => ind (cls l).F)
      (fun l => effD (cls l)) (deltaS P t m) m ({()} : Finset Unit) (fun _ => 1)
      (fun _ l => 1 / (q m : ℝ) ^ (cls l).d m) / (1 - deltaS P t m) ≤
      Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) rs.length
        (fun I => Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) m
          (fun v => Φ m I (∏ i ∈ range m, v i)) (fun _ => 1)) (fun _ => 0) := by
    intro m hm
    have hd := h.d_pos m
    refine stage_le_gen h.toGridHyp m (Φ m)
      (fun I₁ I₂ hI => capPhi_congr h _ _ (A m) (hA m) I₁ I₂ hI)
      (fun I hI a ha hi => chordMono_capPhi (P m) (t m) hd parts mult Kc (A m) (hA m) I hI a ha hi)
      ?_
    intro βc β hβc
    have hz : ∀ S ∈ Kc, 0 ≤ zS mult (fun c => (βc c : ℝ)) S :=
      fun S _ => zS_nonneg mult _ (fun c => Nat.cast_nonneg _) S
    exact phi_cap_split (P m) (t m) hd Kc (A m) (hA m) (zS mult (fun c => (βc c : ℝ))) hz _ _
      (h.count_cap m hm βc β hβc)
  -- 3. truncated against full laws, and the rows
  have hcong : ∀ m (I I' : ℕ → ℝ), (∀ c < rs.length, I c = I' c) → Φ m I = Φ m I' :=
    fun m I I' hI => capPhi_congr' rs.length weights caps (A m) (hA m) (P m) (t m) I I' hI
  set e_ : ℕ → ℝ := fun m =>
    (∑ a ∈ range (2 ^ rs.length), (rowW rs rs.length a : ℝ) * Φ m (patI a) (2 ^ N)) / (normR rs rs.length : ℝ)
  have hpatI : ∀ a c, 0 ≤ patI a c := fun a c => by unfold patI; positivity
  have he : ∀ m, 0 ≤ e_ m := fun m =>
    div_nonneg (sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _)
      (capPhi_nonneg _ _ (h.d_pos m) _ _ _ _ (hA m) _ (hpatI a) _)) hnorm.le
  have hrow : ∀ m < K, ∀ M ≥ N,
      Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) rs.length
        (fun I => Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) m
          (fun v => Φ m I (∏ i ∈ range m, v i)) (fun _ => 1)) (fun _ => 0) ≤
      (∑ a ∈ range (2 ^ rs.length), (rowW rs rs.length a : ℝ) *
          ∑ j ∈ range M, iterConv full m j * Φ m (patI a) (2 ^ j)) / (normR rs rs.length : ℝ) +
        surv (iterConv full m) M * e_ m := by
    intro m hm M hM
    refine (Ex_mono_pt (lawC Rc) _ _ (fun i b _ => lawC_nonneg Rc i b) rs.length _
      (fun I => ∑ j ∈ range M, iterConv full m j * Φ m I (2 ^ j) +
        surv (iterConv full m) M * Φ m I (2 ^ N)) _ ?_).trans (le_of_eq ?_)
    · intro βc _
      have hI0 : ∀ c, 0 ≤ fillv (fun _ b => (b : ℝ)) βc rs.length (fun _ => 0) c := fun c => by
        simp only [fillv]; split_ifs <;> simp
      exact Ex_trunc_le q P t R m (fun i _ => h.P_pos i) (fun i _ => h.t_le i)
        (fun i _ => h.q_two i) (fun i hi => hR1 i (by omega)) _
        (fun x y hx hxy => capPhi_mono _ _ (h.d_pos m) _ _ _ _ (hA m) _ hI0 x y hx hxy)
        (fun x _ => capPhi_nonneg _ _ (h.d_pos m) _ _ _ _ (hA m) _ hI0 x) N
        (sum_range_lt_Ntot R K 0 m hm.le) M hM
    · rw [Ex_core_patI Rc rs hrs _ (fun I I' hI => by rw [hcong m I I' hI])]
      simp only [e_]
      rw [mul_div_assoc', mul_sum, ← add_div, ← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro a _
      ring
  -- 4. the stage terms are those of `exactCapOn`
  have hmem : ∀ k < K, st.getD k (0, 0, 0) ∈ st := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  have hd : ∀ k < K, std st k = 2 * P k - t k := fun k hk => by
    rw [hP k hk, ht k hk, hq k hk]
    exact stagesOf_d skip T qs k₀ _ (hmem k hk)
  have hsum : ∀ M, exactCapOn (ctables rs weights caps) skip T weights.length
      (selOf rs.length pres skip qs k₀) (range M) qs k₀ delta0 =
      ∑ m ∈ range K, ∑ a ∈ range (2 ^ rs.length), (rowW rs rs.length a : ℝ) *
        ∑ j ∈ range M, iterConv full m j * Φ m (patI a) (2 ^ j) := by
    intro M
    rw [exactCapOn_eq_capList _ skip T _ _ (fun i m => decide (m ∈ pres (pmask rs.length i))) _ qs k₀ 0
      delta0 (fun i k'' _ => by simp [selOf]), capList_eq_sum, ← hK]
    apply sum_congr rfl
    intro m hm
    have hm' := mem_range.1 hm
    have hlaw : iterConvV (stLaw st) delta0 m = iterConv full m := by
      rw [← iterConv_eq]
      apply iterConv_congr
      intro i hi
      have hiK : i < K := by omega
      simp only [stLaw, full, fullLaw]
      rw [← hq i hiK, hd i hiK, ← hP i hiK]
    rw [hlaw, ← ht m hm', hd m hm']
    simp only [zero_add]
    rw [stage_rows_eq rs weights caps hw (P m) (t m) (h.t_le m) pres m _ (fun i => rfl)]
  -- 5. assembly
  have hX : ∀ M ≥ max M₀ N, 1 - coreMass (mCore Rc rs.length) I cls ≤
      B + (∑ m ∈ range K, surv (iterConv full m) M * e_ m) * 1 := by
    intro M hM
    have h1 := hB M (le_trans (le_max_left _ _) hM)
    rw [hsum M, sum_div] at h1
    have h2 : ∑ k ∈ range K, rep (mu (mCore Rc rs.length) (coverAt I cls) (deltaS P t))
        (uTail q e (deltaS P t)) (fun i => e i + 1)
        (I.filter (fun l => (cls l).stage = some k)) (fun l => ind (cls l).F)
        (fun l => effD (cls l)) (deltaS P t k) k ({()} : Finset Unit) (fun _ => 1)
        (fun _ l => 1 / (q k : ℝ) ^ (cls l).d k) / (1 - deltaS P t k) ≤
        ∑ m ∈ range K, ((∑ a ∈ range (2 ^ rs.length), (rowW rs rs.length a : ℝ) *
          ∑ j ∈ range M, iterConv full m j * Φ m (patI a) (2 ^ j)) / (normR rs rs.length : ℝ) +
          surv (iterConv full m) M * e_ m) :=
      sum_le_sum fun m hm => (hstage m (mem_range.1 hm)).trans
        (hrow m (mem_range.1 hm) M (le_trans (le_max_right _ _) hM))
    rw [sum_add_distrib] at h2
    linarith
  have := le_of_vanish _ B 1 _ zero_le_one
    (vanish_sum K (fun m M => surv (iterConv full m) M) e_ he
      (fun m _ => vanish_fullLaw q P t m (fun i _ => h.P_pos i) (fun i _ => h.t_le i)
        (fun i _ => h.q_two i))) (max M₀ N) hX
  linarith

end main

end GridBridge

end NDCS
