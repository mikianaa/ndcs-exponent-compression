/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 8: the grid certificates over all stages (finite part and continuation)

`NDCS/GridRun.lean` bounds the exact capped cost of the stages `p_3, …, p_2500` (the finite part of
`grid()` in `verification/experiments/verify_general.py`), and `NDCS/ContRun.lean` bounds the
backward cost of the continuation past `N = 2500`. This file chains the two: it defines the exact
capped cost over **all** stages and bounds it by explicit integers (ROADMAP, gap 3, and the
numeric half of gap 1).

## The exact quantity (`totalCost`)

For rows `rows` (`ctables rs weights caps`), skipped primes `skip`, schedule `T`, `np` parts, a
selection `sel i k` ("the capped part `i` is present at the stage `k`"), a truncation index `M` and a
list `rest` of further stages (in the certificate `stagesN ++ (stagesJ ++ l₃)`, i.e. all primes
`p_2501, p_2502, …` up to some bound),

`totalCost rows skip T np sel M rest = exactCapOn rows skip T np sel (range M) (stagePrimes ++ rest) 3 δ₀`.

Unfolded (`GridRun.exactCapOn`): the sum over the non-skipped stages `k = 3, 4, …` (`q_k = p_k`,
the stage `k` has `t_k = stageT T k P`, `d_k = 2P - t_k`, `P = stageP q_k`) of

`∑_rows w ∑_{j < M} Pr(J'_k = j) [(2h 2^j - t_k - 2r)₊ / d_k + ∑_{i : sel i k} (x_i / r) min((2h 2^j - t_k)₊, 2r) / d_k]`,

where `J'_k` is the sum of independent variables with the laws `CertStep.lawPt q_s (stageP q_s) d_s`
(**untruncated**) of the previous non-skipped stages `s < k`, started from `J' = 0`. The first term is
the uncapped stage cost with the capped tags `r` restored, the second the cap increments of
`eq:cap` (`GridRun.capPhi_eq`). The restriction `j < M` is a truncation of the expectation: the
cost is nondecreasing in `M`, and the full expected cost is its supremum, so a bound for all
`M ≥ 45` bounds the full cost. The rows are weighted by `w` and not normalised: dividing by
`∏ rs` gives the expectation over the core rows.

After `N` (stages `k ≥ 2501`), `t_k = P = q - 1 = d_k`, and the row cost plus all selected increments is
at most `w · φ_q(h 2^j)` (`rows_stage`, using `∑_i x_i ≤ r`), so the selection there is
irrelevant: **no hypothesis is made on `sel` after `N`**; the cap counts are only required on the
first `2498` stages (`activeCount … stagePrimes 3`), as in `grid()`.

## The chain

* `exactCapOn_append`: the cost over `qs₁ ++ qs₂` is the cost over `qs₁` plus the cost over `qs₂`
  from the law `massAfter … qs₁ … v` of `J'` after `qs₁`.
* (a) `gridCapGo_fst`: the masses of `gridCapGo` dominate the exact masses of `J'_N` (induction
  with `CertStep.step_dominates`); `truncGo_fst`: the first output of `truncGo` bounds
  `W E 8^{J'_N}` restricted to any range `j < M` (`lawPt_moment`, `conv_moment`).
* (c) `post_exact`: past `N`, the exact capped cost is at most `∑_rows w · fwdCost h M rest v`, the
  forward expected uncapped cost with `φ_q(x) = (2x - (q-1))₊/(q-1)`.
* `fwdCost_le_cost`: the forward cost is at most `∑_{j<M} v_j F(h 2^j)`, with the backward cost `F`
  (`Continuation.cost`) of the laws truncated at `M` (below `M` they agree with `lawPt`).
* (b), (d) `post_row`: `W ∑_{j<M} v_j F_{stagesN ++ stagesJ ++ l₃}(h 2^j) ≤ postBound h u m`,
  where `postBound h u m = contTail h u m + ⌈f_24 h m / (W 2^24 4^L)⌉` (`L = length u = 45`). The
  first term is `ContRun.contTail` (kernel table and third-moment tail up to `2^25`, then
  `NDCS.tail_beyond`); the second bounds the cost carried by the masses at `J'_N ≥ L` through the
  proportional bound `W F_{stagesN}(x) ≤ f_24 x / 2^24` of the kernel invariant and
  `E[2^{J'} 1_{J' ≥ L}] ≤ E 8^{J'} / 4^L` (the paper's truncation estimate; Python's
  `96 J m3 < EPS 4^L`).
* `exactCapOn_nonneg`, `totalCost_mono`: the cost is nonnegative and nondecreasing in `M`.
* `chain_total`: for every `M ≥ 45`, every selection with the cap counts on the finite part, and every
  strictly increasing list `l₃` of primes beyond `2^25`,
  `core W + W totalCost ≤ base + extra + acc + ∑_rows w postBound(h, u_N, m_N)`,
  with `(u_N, base, tables) = gridCapGo …` and `(m_N, acc) = truncGo …` of the per-key runs.

The per-key numeric conclusions (`NDCS/GridChainKeys*.lean`) evaluate the right side with
`decide +kernel` and compare it with `∏ rs · upper[key]` of `general17_certificate.json`.

## How this is used downstream

The probabilistic side (the slice criterion through `GridCase*`, to be done in `GridBridge*`) is to show
`1 ≤ (core + totalCost) / ∏ rs` for a slice that would be covered; the per-key theorems here give
`(core + totalCost) / ∏ rs ≤ upper[key] / W < 999/1000`, a contradiction.
-/
import NDCS.GridRun
import NDCS.GridRunPrimes
import NDCS.ContRun

namespace NDCS

namespace GridChain

open Finset CertStep GridCert GridRun Continuation

/-! ### The law of `J'` after a list of stages -/

/-- The masses of `J'` after the stages `qs` (from the stage index `k`), starting from `v`: each
non-skipped stage convolves with its law `lawPt`. -/
noncomputable def massAfter (skip T : List ℕ) : List ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | [], _, v => v
  | q :: qs, k, v =>
    if q ∈ skip then massAfter skip T qs (k + 1) v
    else massAfter skip T qs (k + 1) (conv (lawPt q (stageP q) (stageD T k q)) v)

/-- **The exact capped cost over all stages**: the stages `p_3, …, p_2500` (`stagePrimes`, stage
indices `3, …, 2500`) followed by `rest` (stage indices `2501, …`), from `J' = 0`, on `J' < M`. -/
noncomputable def totalCost (rows : List CRow) (skip T : List ℕ) (np : ℕ) (sel : ℕ → ℕ → Bool)
    (M : ℕ) (rest : List ℕ) : ℝ :=
  exactCapOn rows skip T np sel (range M) (stagePrimes ++ rest) 3 delta0

theorem exactCapOn_append (rows : List CRow) (skip T : List ℕ) (np : ℕ) (sel : ℕ → ℕ → Bool)
    (s : Finset ℕ) : ∀ (qs₁ qs₂ : List ℕ) (k : ℕ) (v : ℕ → ℝ),
    exactCapOn rows skip T np sel s (qs₁ ++ qs₂) k v =
      exactCapOn rows skip T np sel s qs₁ k v +
        exactCapOn rows skip T np sel s qs₂ (k + qs₁.length) (massAfter skip T qs₁ k v)
  | [], qs₂, k, v => by simp [exactCapOn, massAfter]
  | q :: qs, qs₂, k, v => by
    have e : k + (q :: qs).length = k + 1 + qs.length := by simp; omega
    rw [e, List.cons_append]
    by_cases hs : q ∈ skip
    · simp only [exactCapOn, massAfter, if_pos hs]
      exact exactCapOn_append rows skip T np sel s qs qs₂ (k + 1) v
    · simp only [exactCapOn, massAfter, if_neg hs]
      rw [exactCapOn_append rows skip T np sel s qs qs₂ (k + 1)]
      ring

theorem massAfter_smul (skip T : List ℕ) (c : ℝ) : ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ) (j : ℕ),
    massAfter skip T qs k (fun i => c * v i) j = c * massAfter skip T qs k v j
  | [], _, _, _ => rfl
  | q :: qs, k, v, j => by
    by_cases hs : q ∈ skip
    · simp only [massAfter, if_pos hs]; exact massAfter_smul skip T c qs (k + 1) v j
    · simp only [massAfter, if_neg hs]
      have : conv (lawPt q (stageP q) (stageD T k q)) (fun i => c * v i) =
          fun i => c * conv (lawPt q (stageP q) (stageD T k q)) v i := by
        funext i; exact conv_smul _ _ _ _
      rw [this]; exact massAfter_smul skip T c qs (k + 1) _ j

theorem massAfter_nonneg (skip T : List ℕ) : ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ),
    (∀ q ∈ qs, 2 ≤ q) → (∀ j, 0 ≤ v j) → ∀ j, 0 ≤ massAfter skip T qs k v j
  | [], _, _, _, hv, j => hv j
  | q :: qs, k, v, hq, hv, j => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    by_cases hs : q ∈ skip
    · simp only [massAfter, if_pos hs]; exact massAfter_nonneg skip T qs (k + 1) v hqs hv j
    · simp only [massAfter, if_neg hs]
      obtain ⟨hd, hx⟩ := stage_ok T k q hq0
      exact massAfter_nonneg skip T qs (k + 1) _ hqs
        (conv_nonneg _ v (lawPt_nonneg q (stageP q) _ hq0 hd hx) hv) j

/-! ### (a) The final masses and moment of the finite part -/

/-- **The final masses of `gridCapGo` dominate the exact masses** of `J'` after the stages. -/
theorem gridCapGo_fst (rows : List CRow) (skip T zs : List ℕ) :
    ∀ (qs : List ℕ) (k : ℕ) (u : List ℕ) (base : ℕ) (gs : List (List ℕ)) (v : ℕ → ℝ),
      (∀ q ∈ qs, 2 ≤ q) → (∀ i < u.length, v i ≤ u.getD i 0) →
      (gridCapGo rows skip T zs qs k u base gs).1.length = u.length ∧
      ∀ i < u.length, massAfter skip T qs k v i ≤
        ((gridCapGo rows skip T zs qs k u base gs).1.getD i 0 : ℝ)
  | [], _, _, _, _, _, _, hv => ⟨rfl, fun i hi => hv i hi⟩
  | q :: qs, k, u, base, gs, v, hq, hv => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    by_cases hs : q ∈ skip
    · simp only [massAfter, gridCapGo, if_pos hs]
      exact gridCapGo_fst rows skip T zs qs (k + 1) u base gs v hqs hv
    · obtain ⟨hd, hx⟩ := stage_ok T k q hq0
      have hd' : 2 * stageP q - stageT T k (stageP q) = stageD T k q := rfl
      simp only [massAfter, gridCapGo, if_neg hs, force_eq, rowsGo_eq, forceLL_eq,
        forceList_eq, hd']
      set u' := step u q (stageP q) (stageD T k q) 2
      have hlen : u'.length = u.length := step_length _ _ _ _ _
      have hv' : ∀ i < u'.length, conv (lawPt q (stageP q) (stageD T k q)) v i ≤ u'.getD i 0 := by
        intro i hi
        rw [hlen] at hi
        exact step_dominates q (stageP q) _ hq0 hd hx u v hv i hi
      obtain ⟨h1, h2⟩ := gridCapGo_fst rows skip T zs qs (k + 1) u' _ _ _ hqs hv'
      rw [hlen] at h1 h2
      exact ⟨h1, h2⟩

/-- **The first output of `truncGo` bounds the third moment** `∑_{j<M} v_j 8^j` of the exact law of
`J'` after the stages, for every `M`. -/
theorem truncGo_fst (S L W : ℕ) (skip T : List ℕ) (hW : 0 < W) (M : ℕ) :
    ∀ (qs : List ℕ) (k m acc : ℕ) (v : ℕ → ℝ), (∀ q ∈ qs, 3 ≤ q) → (∀ j, 0 ≤ v j) →
      ∑ j ∈ range M, v j * 8 ^ j ≤ m →
      ∑ j ∈ range M, massAfter skip T qs k v j * 8 ^ j ≤
        ((truncGo S L W skip T qs k m acc).1 : ℝ)
  | [], _, _, _, _, _, _, hm => by simpa [massAfter, truncGo] using hm
  | q :: qs, k, m, acc, v, hq, hv0, hm => by
    have hq0 : 3 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 3 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    by_cases hs : q ∈ skip
    · simp only [massAfter, truncGo, if_pos hs]
      exact truncGo_fst S L W skip T hW M qs (k + 1) m acc v hqs hv0 hm
    · obtain ⟨hd, hx⟩ := stage_ok T k q (by omega)
      have hd' : 2 * stageP q - stageT T k (stageP q) = stageD T k q := rfl
      simp only [massAfter, truncGo, if_neg hs, force_eq, hd']
      set d := stageD T k q
      have hp0 := lawPt_nonneg q (stageP q) d (by omega) hd hx
      have hv0' := conv_nonneg _ v hp0 hv0
      have hWR : (0 : ℝ) < W := by exact_mod_cast hW
      have hm' : ∑ j ∈ range M, conv (lawPt q (stageP q) d) v j * 8 ^ j ≤
          (cdiv (m * mass3g W q (stageP q) d) W : ℕ) := by
        refine le_trans (conv_moment _ v hp0 hv0 M) ?_
        refine le_trans ?_ (le_cdiv _ _ hW)
        have h1 := lawPt_moment q (stageP q) d W hq0 hd hx hW M
        have h2 : 0 ≤ ∑ j ∈ range M, v j * 8 ^ j :=
          sum_nonneg fun j _ => mul_nonneg (hv0 j) (by positivity)
        have h3 : 0 ≤ ∑ i ∈ range M, lawPt q (stageP q) d i * 8 ^ i :=
          sum_nonneg fun j _ => mul_nonneg (hp0 j) (by positivity)
        push_cast
        calc (∑ i ∈ range M, lawPt q (stageP q) d i * 8 ^ i) * ∑ j ∈ range M, v j * 8 ^ j
            ≤ ((mass3g W q (stageP q) d : ℝ) / W) * m :=
              mul_le_mul h1 hm h2 (by positivity)
          _ = m * mass3g W q (stageP q) d / W := by ring
      exact truncGo_fst S L W skip T hW M qs (k + 1) _ _ _ hqs hv0' hm'

/-! ### (c) Past `N`: the capped cost is at most the uncapped stage cost -/

/-- One row at one stage: the row cost plus all selected increments is at most
`w ∑_j v_j (2h 2^j - t)₊ / d` (uses `∑_i x_i ≤ r`). -/
theorem row_stage (ρ : CRow) (t d np : ℕ) (sel : ℕ → Bool) (s : Finset ℕ) (v : ℕ → ℝ)
    (hv0 : ∀ j, 0 ≤ v j) (hrow : ∑ i ∈ range np, ρ.tags.getD i 0 ≤ ρ.r) :
    (ρ.w : ℝ) * ∑ j ∈ s, v j * rowPhi t d ρ.r ρ.h j +
      ∑ i ∈ range np, (if sel i then rowIncr ρ t d i s v else 0) ≤
      (ρ.w : ℝ) * ∑ j ∈ s, v j * (pos (2 * (ρ.h : ℝ) * 2 ^ j - t) / d) := by
  set C := ∑ j ∈ s, v j * capPhi t d ρ.r ρ.h j
  have hC : 0 ≤ C := sum_nonneg fun j _ => mul_nonneg (hv0 j) (capPhi_nonneg _ _ _ _ _)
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
      (ρ.w : ℝ) * ∑ j ∈ s, v j * (pos (2 * (ρ.h : ℝ) * 2 ^ j - t) / d) := by
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl; intro j _
    unfold rowPhi capPhi
    rw [← mul_add, ← add_div]
    congr 2
    rw [show 2 * (ρ.h : ℝ) * 2 ^ j - t - 2 * ρ.r = (2 * (ρ.h : ℝ) * 2 ^ j - t) - 2 * ρ.r by ring]
    exact pos_add_min _ _ (Nat.cast_nonneg _)
  linarith

/-- All rows at one stage. -/
theorem rows_stage (t d np : ℕ) (sel : ℕ → Bool) (s : Finset ℕ) (v : ℕ → ℝ)
    (hv0 : ∀ j, 0 ≤ v j) : ∀ (rows : List CRow),
    (∀ ρ ∈ rows, ∑ i ∈ range np, ρ.tags.getD i 0 ≤ ρ.r) →
    rowsExactOn (rows.map CRow.toRow) t d s v +
      ∑ i ∈ range np, (if sel i then partIncr rows t d i s v else 0) ≤
      (rows.map fun ρ => (ρ.w : ℝ) * ∑ j ∈ s, v j * (pos (2 * (ρ.h : ℝ) * 2 ^ j - t) / d)).sum
  | [], _ => by simp [rowsExactOn, partIncr]
  | ρ :: ρs, hrow => by
    have h1 := row_stage ρ t d np sel s v hv0 (hrow ρ (List.mem_cons_self ..))
    have h2 := rows_stage t d np sel s v hv0 ρs (fun ρ' h => hrow ρ' (List.mem_cons_of_mem _ h))
    have e : ∀ i ∈ range np, (if sel i then partIncr (ρ :: ρs) t d i s v else 0) =
        (if sel i then rowIncr ρ t d i s v else 0) + (if sel i then partIncr ρs t d i s v else 0) := by
      intro i _; simp only [partIncr, List.map_cons, List.sum_cons]; split_ifs <;> simp
    rw [sum_congr rfl e, sum_add_distrib]
    simp only [rowsExactOn, List.map_cons, List.sum_cons] at h2 ⊢
    simp only [CRow.toRow] at h2 ⊢
    linarith

/-- **The forward uncapped cost past `N`** for one row with initial count `h`: at each stage `q`
(with `t = d = q - 1`) the expectation of `φ_q(h 2^{J'})` on `J' < M`, then `J'` is convolved with
`lawPt q (q-1) (q-1)` (the law with `a = 2/q`, `x = 1/q`). -/
noncomputable def fwdCost (h M : ℕ) : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | q :: qs, v => ∑ j ∈ range M, v j * phiq q ((h : ℝ) * 2 ^ j) +
      fwdCost h M qs (conv (lawPt q (q - 1) (q - 1)) v)

/-- `t = P` at every stage `k ≥ 501` beyond the schedule. -/
theorem stageT_late (T : List ℕ) (k P : ℕ) (hk : 501 ≤ k) (hT : T.length + 3 ≤ k) :
    stageT T k P = P := by
  unfold stageT staticT
  rw [if_neg (by omega)]
  simp only [if_neg (show ¬ k ≤ 4 by omega), show ¬ (5 ≤ k ∧ k ≤ 8) by omega,
    show ¬ (9 ≤ k ∧ k ≤ 12) by omega, show ¬ (13 ≤ k ∧ k ≤ 20) by omega,
    show ¬ (21 ≤ k ∧ k ≤ 33) by omega, show ¬ (34 ≤ k ∧ k ≤ 56) by omega,
    show ¬ (57 ≤ k ∧ k ≤ 96) by omega, show ¬ (98 ≤ k ∧ k ≤ 166) by omega,
    show ¬ (173 ≤ k ∧ k ≤ 292) by omega, show ¬ (310 ≤ k ∧ k ≤ 500) by omega, if_false]
  exact min_self P

/-- **Past `N` the exact capped cost is at most the forward uncapped cost**, for every selection.
The stages must be `≥ 17` (so `P = q - 1`), not skipped, and the stage index beyond the schedule
and `500`. -/
theorem post_exact (rows : List CRow) (skip T : List ℕ) (np : ℕ) (sel : ℕ → ℕ → Bool) (M : ℕ)
    (hrow : ∀ ρ ∈ rows, ∑ i ∈ range np, ρ.tags.getD i 0 ≤ ρ.r) :
    ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ), (∀ q ∈ qs, 17 ≤ q ∧ q ∉ skip) → 501 ≤ k →
      T.length + 3 ≤ k → (∀ j, 0 ≤ v j) →
      exactCapOn rows skip T np sel (range M) qs k v ≤
        (rows.map fun ρ => (ρ.w : ℝ) * fwdCost ρ.h M qs v).sum
  | [], _, _, _, _, _, _ => by simp [exactCapOn, fwdCost]
  | q :: qs, k, v, hq, hk, hT, hv0 => by
    obtain ⟨hq17, hs⟩ := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 17 ≤ q' ∧ q' ∉ skip := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    have hP : stageP q = q - 1 := by unfold stageP; rw [if_pos hq17]
    have ht : stageT T k (stageP q) = q - 1 := by rw [stageT_late T k _ hk hT, hP]
    have hd : stageD T k q = q - 1 := by unfold stageD; rw [ht, hP]; omega
    simp only [exactCapOn, if_neg hs]
    rw [ht, hd, hP]
    have hd0 : 0 < q - 1 := by omega
    have hx : 2 * (q - 1) ≤ q * (q - 1) := Nat.mul_le_mul_right _ (by omega)
    have hp0 := lawPt_nonneg q (q - 1) (q - 1) (by omega) hd0 hx
    have ih := post_exact rows skip T np sel M hrow qs (k + 1) _ hqs (by omega) (by omega)
      (conv_nonneg _ v hp0 hv0)
    have hst := rows_stage (q - 1) (q - 1) np (fun i => sel i k) (range M) v hv0 rows hrow
    have hphi : ∀ (h j : ℕ), pos (2 * (h : ℝ) * 2 ^ j - ((q - 1 : ℕ) : ℝ)) / ((q - 1 : ℕ) : ℝ) =
        phiq q ((h : ℝ) * 2 ^ j) := by
      intro h j
      rw [phiq_eq, Nat.cast_sub (by omega : 1 ≤ q)]
      push_cast
      congr 2; ring
    simp only [hphi] at hst
    have e : (rows.map fun ρ => (ρ.w : ℝ) * fwdCost ρ.h M (q :: qs) v).sum =
        (rows.map fun ρ => (ρ.w : ℝ) * ∑ j ∈ range M, v j * phiq q ((ρ.h : ℝ) * 2 ^ j)).sum +
        (rows.map fun ρ => (ρ.w : ℝ) *
          fwdCost ρ.h M qs (conv (lawPt q (q - 1) (q - 1)) v)).sum := by
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro ρ _
      simp only [fwdCost]; ring
    rw [e]
    linarith

/-! ### The forward cost and the backward cost -/

theorem conv_swap (p v C : ℕ → ℝ) : ∀ M : ℕ,
    ∑ i ∈ range M, conv p v i * C i =
      ∑ j ∈ range M, v j * ∑ y ∈ range (M - j), p y * C (j + y)
  | 0 => by simp
  | M + 1 => by
    rw [sum_range_succ, conv_swap p v C M]
    have e1 : ∀ j ∈ range (M + 1), v j * ∑ y ∈ range (M + 1 - j), p y * C (j + y) =
        v j * ∑ y ∈ range (M - j), p y * C (j + y) + v j * p (M - j) * C M := by
      intro j hj
      have hj' := mem_range.mp hj
      rw [show M + 1 - j = (M - j) + 1 by omega, sum_range_succ,
        show j + (M - j) = M by omega]
      ring
    rw [sum_congr rfl e1, sum_add_distrib, sum_range_succ (fun j => v j * ∑ y ∈ range (M - j),
      p y * C (j + y)), Nat.sub_self, range_zero, sum_empty, mul_zero, add_zero]
    congr 1
    unfold conv
    rw [sum_mul, ← sum_range_reflect]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show M + 1 - 1 - j = M - j by omega, show M - (M - j) = j by omega]
    ring

theorem lawPt_late (q : ℕ) (hq : 2 ≤ q) (y : ℕ) :
    lawPt q (q - 1) (q - 1) y = ptY (2 / (q : ℝ)) (1 / (q : ℝ)) y := by
  unfold lawPt
  rw [if_neg (by omega)]
  have h1 : (q : ℝ) - 1 ≠ 0 := by have := two_le_q hq; linarith
  have h2 : (q : ℝ) ≠ 0 := by have := two_le_q hq; linarith
  have ha : (2 * ((q - 1 : ℕ) : ℝ)) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) = 2 / q := by
    rw [cast_pred hq]; field_simp
  rw [ha]

/-- **Forward versus backward cost.** With the laws truncated at `M` (`T = fun _ => M`), the forward
cost on `J' < M` is at most the expectation of the backward cost `F(h 2^{J'})` on `J' < M`. -/
theorem fwdCost_le_cost (h M : ℕ) : ∀ (qs : List ℕ) (v : ℕ → ℝ), Stages qs → (∀ j, 0 ≤ v j) →
    fwdCost h M qs v ≤ ∑ j ∈ range M, v j * cost (fun _ => M) qs ((h : ℝ) * 2 ^ j)
  | [], v, _, _ => by simp [fwdCost, cost]
  | q :: qs, v, hl, hv0 => by
    have hq := hl q (by simp)
    have hqs : Stages qs := fun p hp => hl p (by simp [hp])
    have hd0 : 0 < q - 1 := by omega
    have hx : 2 * (q - 1) ≤ q * (q - 1) := Nat.mul_le_mul_right _ (by omega)
    have hp0 := lawPt_nonneg q (q - 1) (q - 1) hq hd0 hx
    have ih := fwdCost_le_cost h M qs _ hqs (conv_nonneg _ v hp0 hv0)
    rw [conv_swap] at ih
    simp only [fwdCost, cost]
    have key : ∀ j ∈ range M,
        v j * ∑ y ∈ range (M - j), lawPt q (q - 1) (q - 1) y *
          cost (fun _ => M) qs ((h : ℝ) * 2 ^ (j + y)) ≤
        v j * EY q M (fun y => cost (fun _ => M) qs ((h : ℝ) * 2 ^ j * 2 ^ y)) := by
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hv0 j)
      unfold EY
      calc ∑ y ∈ range (M - j), lawPt q (q - 1) (q - 1) y *
            cost (fun _ => M) qs ((h : ℝ) * 2 ^ (j + y))
          = ∑ y ∈ range (M - j), piY (2 / (q : ℝ)) (1 / (q : ℝ)) M y *
            cost (fun _ => M) qs ((h : ℝ) * 2 ^ j * 2 ^ y) := by
            apply sum_congr rfl; intro y hy
            have hy' : y < M := by have := mem_range.mp hy; omega
            rw [lawPt_late q hq, pow_add, ← mul_assoc]
            unfold piY ptY; rw [if_pos hy']
        _ ≤ ∑ y ∈ range (M + 1), piY (2 / (q : ℝ)) (1 / (q : ℝ)) M y *
            cost (fun _ => M) qs ((h : ℝ) * 2 ^ j * 2 ^ y) := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro y hy; simp only [mem_range] at hy ⊢; omega
            · intro y _ _
              exact mul_nonneg (piq_nonneg hq M y) (cost_nonneg _ qs hqs _)
    have hs := sum_le_sum key
    calc ∑ j ∈ range M, v j * phiq q ((h : ℝ) * 2 ^ j) +
          fwdCost h M qs (conv (lawPt q (q - 1) (q - 1)) v)
        ≤ ∑ j ∈ range M, v j * phiq q ((h : ℝ) * 2 ^ j) +
          ∑ j ∈ range M, v j * EY q M (fun y => cost (fun _ => M) qs ((h : ℝ) * 2 ^ j * 2 ^ y)) := by
          linarith
      _ = _ := by rw [← sum_add_distrib]; apply sum_congr rfl; intro j _; ring

/-! ### (b), (d) The continuation, including the masses at `J'_N ≥ L` -/

open ContRun in
/-- The scaled bound for the cost of all stages past `N` of a row with initial count `h`, given the
scaled masses `u` (length `L`) and the scaled third moment `m` of `J'_N`:
`contTail h u m` (`NDCS/ContRun.lean`; the masses `J'_N < L` and the third-moment tail beyond `p_J`)
plus `⌈f_24 h m / (W 2^24 4^L)⌉` (the masses at `J'_N ≥ L` through the kernel stages, with the
proportional bound `W F(x) ≤ f_24 x / 2^24` of the kernel table `f = T1 0`). -/
def postBound (h : ℕ) (u : List ℕ) (m : ℕ) : ℕ :=
  contTail h u m + cdiv ((T1 0).getD 24 0 * h * m) (Wsc * 2 ^ 24 * 4 ^ u.length)

open ContRun in
/-- **The continuation past `N` for one row.** If `W v_j ≤ u_j` for `j < L = length u` and
`W ∑_{j<M} v_j 8^j ≤ m` (`M ≥ L`), then `W ∑_{j<M} v_j F(h 2^j) ≤ postBound h u m`, where `F` is the
backward cost (laws truncated at `M`) of all stages `p_2501, …` (`stagesN`, `stagesJ` and any
strictly increasing list `l₃` of primes beyond `2^25`). Unlike `ContRun.continuation_bound`, the sum
runs over all `j < M`, not only `j < L`. -/
theorem post_row (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (u : List ℕ) (v : ℕ → ℝ) (hv0 : ∀ j, 0 ≤ v j)
    (hvu : ∀ j < u.length, (Wsc : ℝ) * v j ≤ u.getD j 0)
    (M : ℕ) (hM : u.length ≤ M) (m : ℕ) (hm : (Wsc : ℝ) * ∑ j ∈ range M, v j * 8 ^ j ≤ m)
    (h : ℕ) (hh : 1 ≤ h) :
    (Wsc : ℝ) * ∑ j ∈ range M, v j * cost (fun _ => M) (stagesN ++ (stagesJ ++ l₃)) ((h : ℝ) * 2 ^ j)
      ≤ postBound h u m := by
  rw [← l1_eq_nth, ← l2_eq]
  set T : ℕ → ℕ := fun _ => M with hTdef
  have hs1 := l1_stages3.stages
  have hs3 : Stages l₃ := fun q hq => by have := (h₃p q hq).2; omega
  have hs23 : Stages (l2 ++ l₃) := by
    intro q hq; rw [List.mem_append] at hq; rcases hq with hq | hq
    · exact l2_stages3.stages q hq
    · exact hs3 q hq
  have hW : (0 : ℝ) < Wsc := by exact_mod_cast Wsc_pos
  have inv : KInv Wsc T l1 24 (T1 0) := by
    have := krun_zero_inv Wsc_pos T 24 l1 hs1
    rwa [krun_l1] at this
  have hC := Ctail_sound T l₃ h₃ h₃p
  have hpt : ∀ j ∈ range M, (Wsc : ℝ) * (v j * cost T (l1 ++ (l2 ++ l₃)) ((h : ℝ) * 2 ^ j)) ≤
      v j * ((Wsc : ℝ) * cost T l1 ((h : ℝ) * 2 ^ j)) +
        (Ctail : ℝ) * (h : ℝ) ^ 3 * (v j * 8 ^ j) := by
    intro j _
    have hvj := hv0 j
    have hx : (0 : ℝ) ≤ (h : ℝ) * 2 ^ j := by positivity
    have h1 := cost_append_le T (l2 ++ l₃) hs23 l1 hs1 _ hx
    have hx3 : ((h : ℝ) * 2 ^ j) ^ 3 = (h : ℝ) ^ 3 * 8 ^ j := by
      rw [mul_pow, ← pow_mul, mul_comm j 3, pow_mul]; norm_num
    have e1 : (Wsc : ℝ) * (v j * cost T (l1 ++ (l2 ++ l₃)) ((h : ℝ) * 2 ^ j))
        ≤ v j * ((Wsc : ℝ) * cost T l1 ((h : ℝ) * 2 ^ j))
          + v j * ((h : ℝ) ^ 3 * 8 ^ j) * ((Wsc : ℝ) * mom T l1 * Kc T (l2 ++ l₃)) := by
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hW.le hvj)
      rw [hx3] at this
      nlinarith
    have e3 : v j * ((h : ℝ) ^ 3 * 8 ^ j) * ((Wsc : ℝ) * mom T l1 * Kc T (l2 ++ l₃))
        ≤ (Ctail : ℝ) * (h : ℝ) ^ 3 * (v j * 8 ^ j) := by
      have : (0 : ℝ) ≤ v j * ((h : ℝ) ^ 3 * 8 ^ j) := mul_nonneg hvj (by positivity)
      have := mul_le_mul_of_nonneg_left hC this
      linarith
    linarith
  have hsum := sum_le_sum hpt
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hsum
  have hsplit := sum_range_add_sum_Ico
    (fun j => v j * ((Wsc : ℝ) * cost T l1 ((h : ℝ) * 2 ^ j))) hM
  -- the masses `J'_N < L`
  have hlow : ∑ j ∈ range u.length, v j * ((Wsc : ℝ) * cost T l1 ((h : ℝ) * 2 ^ j)) ≤
      ((∑ j ∈ range u.length, u.getD j 0 * tailValue (T1 0) 24 h j : ℕ) : ℝ) / Wsc := by
    push_cast; rw [sum_div]; apply sum_le_sum; intro j hj
    have hj' := mem_range.mp hj
    have h2 := tailValue_sound inv hs1 h j hh
    have hvu' : v j ≤ (u.getD j 0 : ℝ) / Wsc := by
      rw [le_div_iff₀ hW]; linarith [hvu j hj']
    calc v j * ((Wsc : ℝ) * cost T l1 ((h : ℝ) * 2 ^ j))
        ≤ v j * (tailValue (T1 0) 24 h j : ℝ) := mul_le_mul_of_nonneg_left h2 (hv0 j)
      _ ≤ (u.getD j 0 : ℝ) / Wsc * (tailValue (T1 0) 24 h j : ℝ) :=
          mul_le_mul_of_nonneg_right hvu' (Nat.cast_nonneg _)
      _ = _ := by ring
  have hmom : ∑ j ∈ range M, v j * 8 ^ j ≤ (m : ℝ) / Wsc := by
    rw [le_div_iff₀ hW]; linarith
  -- the masses `J'_N ≥ L`
  have hhigh : ∑ j ∈ Ico u.length M, v j * ((Wsc : ℝ) * cost T l1 ((h : ℝ) * 2 ^ j)) ≤
      (((T1 0).getD 24 0 * h * m : ℕ) : ℝ) / ((Wsc * 2 ^ 24 * 4 ^ u.length : ℕ) : ℝ) := by
    have hp : ∀ j ∈ Ico u.length M, v j * ((Wsc : ℝ) * cost T l1 ((h : ℝ) * 2 ^ j)) ≤
        (((T1 0).getD 24 0 : ℝ) * h / 2 ^ 24) * (v j * 2 ^ j) := by
      intro j _
      have h3 := inv.prop ((h : ℝ) * 2 ^ j) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (hv0 j)
      calc _ ≤ v j * (((T1 0).getD 24 0 : ℝ) * ((h : ℝ) * 2 ^ j) / 2 ^ 24) := h4
        _ = _ := by ring
    refine (sum_le_sum hp).trans ?_
    rw [← mul_sum]
    have ht := tail_two_le v hv0 u.length M
    have hc : (0 : ℝ) ≤ ((T1 0).getD 24 0 : ℝ) * h / 2 ^ 24 := by positivity
    calc (((T1 0).getD 24 0 : ℝ) * h / 2 ^ 24) * ∑ j ∈ Ico u.length M, v j * 2 ^ j
        ≤ (((T1 0).getD 24 0 : ℝ) * h / 2 ^ 24) * (((m : ℝ) / Wsc) / 4 ^ u.length) := by
          apply mul_le_mul_of_nonneg_left _ hc
          exact ht.trans (div_le_div_of_nonneg_right hmom (by positivity))
      _ = _ := by push_cast; field_simp; ring
  -- the third-moment tail
  have hcube : (Ctail : ℝ) * (h : ℝ) ^ 3 * ∑ j ∈ range M, v j * 8 ^ j ≤
      ((h ^ 3 * m * Ctail : ℕ) : ℝ) / Wsc := by
    push_cast
    rw [le_div_iff₀ hW]
    have hCh : (0 : ℝ) ≤ (Ctail : ℝ) * (h : ℝ) ^ 3 :=
      mul_nonneg (Nat.cast_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_left hm hCh
    nlinarith
  have hA := le_cdiv (∑ j ∈ range u.length, u.getD j 0 * tailValue (T1 0) 24 h j) Wsc Wsc_pos
  have hB := le_cdiv (h ^ 3 * m * Ctail) Wsc Wsc_pos
  have hD := le_cdiv ((T1 0).getD 24 0 * h * m) (Wsc * 2 ^ 24 * 4 ^ u.length)
    (Nat.mul_pos (Nat.mul_pos Wsc_pos (by positivity)) (by positivity))
  unfold postBound contTail
  push_cast at hA hB hD ⊢
  push_cast at hlow hhigh hcube
  linarith

/-! ### The assembly -/

theorem list_sum_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem list_mul_sum {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    c * (l.map f).sum = (l.map fun a => c * f a).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

theorem cast_map_sum {α : Type*} (l : List α) (f g : α → ℕ) :
    (((l.map fun a => f a * g a).sum : ℕ) : ℝ) = (l.map fun a => (f a : ℝ) * (g a : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih]

theorem stagePrimes_length : stagePrimes.length = 2498 := by
  simp [stagePrimes, Sieve.primes2500_length]

/-! ### Monotonicity in the truncation index -/

theorem exactCapOn_nonneg (rows : List CRow) (skip T : List ℕ) (np : ℕ) (sel : ℕ → ℕ → Bool)
    (s : Finset ℕ) : ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ), (∀ q ∈ qs, 2 ≤ q) → (∀ j, 0 ≤ v j) →
      0 ≤ exactCapOn rows skip T np sel s qs k v
  | [], _, _, _, _ => by simp [exactCapOn]
  | q :: qs, k, v, hq, hv0 => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    by_cases hs : q ∈ skip
    · simp only [exactCapOn, if_pos hs]
      exact exactCapOn_nonneg rows skip T np sel s qs (k + 1) v hqs hv0
    · simp only [exactCapOn, if_neg hs]
      obtain ⟨hd, hx⟩ := stage_ok T k q hq0
      have h1 : 0 ≤ rowsExactOn (rows.map CRow.toRow) (stageT T k (stageP q)) (stageD T k q) s v := by
        unfold rowsExactOn
        apply List.sum_nonneg
        intro x hx'
        obtain ⟨ρ, _, rfl⟩ := List.mem_map.mp hx'
        exact mul_nonneg (Nat.cast_nonneg _)
          (sum_nonneg fun j _ => mul_nonneg (hv0 j) (rowPhi_nonneg _ _ _ _ _))
      have h2 : 0 ≤ ∑ i ∈ range np, (if sel i k then
          partIncr rows (stageT T k (stageP q)) (stageD T k q) i s v else 0) := by
        apply sum_nonneg; intro i _
        split_ifs
        · unfold partIncr
          apply List.sum_nonneg
          intro x hx'
          obtain ⟨ρ, _, rfl⟩ := List.mem_map.mp hx'
          unfold rowIncr
          exact mul_nonneg (by positivity)
            (sum_nonneg fun j _ => mul_nonneg (hv0 j) (capPhi_nonneg _ _ _ _ _))
        · exact le_rfl
      have h3 := exactCapOn_nonneg rows skip T np sel s qs (k + 1) _ hqs
        (conv_nonneg _ v (lawPt_nonneg q (stageP q) _ hq0 hd hx) hv0)
      linarith

/-- `totalCost` is nondecreasing in the truncation index `M`. -/
theorem totalCost_mono (rows : List CRow) (skip T : List ℕ) (np : ℕ) (sel : ℕ → ℕ → Bool)
    (rest : List ℕ) (hrest : ∀ q ∈ rest, 2 ≤ q) {M M' : ℕ} (hMM : M ≤ M') :
    totalCost rows skip T np sel M rest ≤ totalCost rows skip T np sel M' rest := by
  unfold totalCost
  rw [exactCapOn_split rows skip T np sel M M' hMM]
  have : 0 ≤ exactCapOn rows skip T np sel (Ico M M') (stagePrimes ++ rest) 3 delta0 := by
    apply exactCapOn_nonneg
    · intro q hq
      rcases List.mem_append.mp hq with h | h
      · have := stagePrimes_ge q h; omega
      · exact hrest q h
    · intro j; unfold delta0; split_ifs <;> norm_num
  linarith

open ContRun in
/-- The stages past `N`: all at least `22308`. -/
theorem rest_ge (l₃ : List ℕ) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) :
    ∀ q ∈ stagesN ++ (stagesJ ++ l₃), 22308 ≤ q := by
  intro q hq
  rw [← l1_eq_nth, ← l2_eq] at hq
  simp only [List.mem_append] at hq
  rcases hq with hq | hq | hq
  · exact (mem_l1.mp hq).1
  · have := (mem_l2.mp hq).1; omega
  · have := (h₃p q hq).2; omega

open ContRun in
/-- **The capped grid cost over all stages, bounded by the kernel runs.** Let
`(u_N, base, tables) = gridCapGo …` (the finite part from `initial`, as in the per-key files
`NDCS/GridRun<key>.lean`) and `(m_N, acc) = truncGo …`. For every `M ≥ 45`, every selection `sel`
whose capped parts are present at no more than `c_i` of the first `2498` stages (nothing is assumed
past `N`), and every strictly increasing list `l₃` of primes beyond `2^25`,

`core W + W totalCost ≤ base + extra + acc + ∑_rows w postBound(h, u_N, m_N)`. -/
theorem chain_total (rows : List CRow) (skip T zs cs Cs : List ℕ) (core : ℕ) (st : State)
    (mN acc : ℕ)
    (hrun : gridCapGo rows skip T zs stagePrimes 3 (initial Wsc 45) (core * Wsc) (initTables Cs) = st)
    (htr : truncGo (rowsS rows) 45 Wsc skip T stagePrimes 3 Wsc 0 = (mN, acc))
    (hcs : cs.length = zs.length) (hCs : ∀ i < zs.length, cs.getD i 0 ≤ Cs.getD i 0)
    (hCl : zs.length ≤ Cs.length)
    (hrow : ∀ ρ ∈ rows, ∑ i ∈ range zs.length, ρ.tags.getD i 0 ≤ ρ.r)
    (hh : ∀ ρ ∈ rows, 1 ≤ ρ.h) (hskip : ∀ q ∈ skip, q < 22308) (hT : T.length ≤ 498)
    (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < zs.length, keep rows i = true → activeCount skip sel i stagePrimes 3 ≤ cs.getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) (hM : 45 ≤ M) :
    (core * Wsc : ℝ) + Wsc * totalCost rows skip T zs.length sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      (st.2.1 : ℝ) + extraOf cs st.2.2 + acc +
        ((rows.map fun ρ => ρ.w * postBound ρ.h st.1 mN).sum : ℕ) := by
  set rest := stagesN ++ (stagesJ ++ l₃) with hrest
  have hWR : (0 : ℝ) < Wsc := by exact_mod_cast Wsc_pos
  unfold totalCost
  rw [exactCapOn_append, stagePrimes_length]
  -- the finite part
  have hfin := grid_total rows skip T zs cs Cs core Wsc 45 Wsc_pos (by norm_num) stagePrimes 3
    stagePrimes_ge hcs hCs hCl hrow sel hsel M hM
  rw [hrun, htr] at hfin
  dsimp only at hfin
  -- the law of `J'_N`
  set vN := massAfter skip T stagePrimes 3 delta0 with hvN
  have hq2 : ∀ q ∈ stagePrimes, 2 ≤ q := fun q h => by have := stagePrimes_ge q h; omega
  have hδ : ∀ j, 0 ≤ delta0 j := fun j => by unfold delta0; split_ifs <;> norm_num
  have hvN0 : ∀ j, 0 ≤ vN j := massAfter_nonneg skip T stagePrimes 3 delta0 hq2 hδ
  have hscale : ∀ j, massAfter skip T stagePrimes 3 (fun i => (Wsc : ℝ) * delta0 i) j =
      Wsc * vN j := fun j => massAfter_smul skip T _ stagePrimes 3 delta0 j
  -- (a) the masses
  obtain ⟨hlen, hdom⟩ := gridCapGo_fst rows skip T zs stagePrimes 3 (initial Wsc 45) (core * Wsc)
    (initTables Cs) (fun j => (Wsc : ℝ) * delta0 j) hq2
    (by
      intro i _
      cases i with
      | zero => simp [initial, delta0]
      | succ i =>
        simp only [delta0, if_neg (Nat.succ_ne_zero i), mul_zero]
        exact Nat.cast_nonneg _)
  rw [hrun, initial_length Wsc 45 (by norm_num)] at hlen hdom
  simp only [hscale] at hdom
  -- (a) the moment
  have hmom := truncGo_fst (rowsS rows) 45 Wsc skip T Wsc_pos M stagePrimes 3 Wsc 0
    (fun j => (Wsc : ℝ) * delta0 j) (fun q h => stagePrimes_ge q h)
    (fun j => mul_nonneg hWR.le (hδ j))
    (by
      rw [sum_eq_single_of_mem 0 (by simp; omega)]
      · simp [delta0]
      · intro j _ hj; simp [delta0, hj])
  rw [htr] at hmom
  dsimp only at hmom
  simp only [hscale] at hmom
  have hmom' : (Wsc : ℝ) * ∑ j ∈ range M, vN j * 8 ^ j ≤ mN := by
    rw [mul_sum]; refine le_trans (le_of_eq ?_) hmom
    apply sum_congr rfl; intro j _; ring
  -- (c) past `N`
  have hrestq : ∀ q ∈ rest, 17 ≤ q ∧ q ∉ skip := by
    intro q hq
    have := rest_ge l₃ h₃p q hq
    refine ⟨by omega, fun hs => ?_⟩
    have := hskip q hs; omega
  have hpost := post_exact rows skip T zs.length sel M hrow rest (3 + 2498) vN hrestq
    (by norm_num) (by omega) hvN0
  have hstages : Stages rest := fun q hq => by have := rest_ge l₃ h₃p q hq; omega
  -- (b), (d) each row
  have hrows : ∀ ρ ∈ rows, (Wsc : ℝ) * ((ρ.w : ℝ) * fwdCost ρ.h M rest vN) ≤
      (ρ.w : ℝ) * (postBound ρ.h st.1 mN : ℝ) := by
    intro ρ hρ
    have h1 := fwdCost_le_cost ρ.h M rest vN hstages hvN0
    have h2 := post_row l₃ h₃ h₃p st.1 vN hvN0
      (fun j hj => by rw [hlen] at hj; exact hdom j hj) M (by rw [hlen]; exact hM) mN hmom'
      ρ.h (hh ρ hρ)
    have hw : (0 : ℝ) ≤ ρ.w := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h1 hWR.le
    calc (Wsc : ℝ) * ((ρ.w : ℝ) * fwdCost ρ.h M rest vN)
        = (ρ.w : ℝ) * ((Wsc : ℝ) * fwdCost ρ.h M rest vN) := by ring
      _ ≤ (ρ.w : ℝ) * (postBound ρ.h st.1 mN : ℝ) :=
          mul_le_mul_of_nonneg_left (this.trans h2) hw
  have hsumrows := list_sum_le rows _ _ hrows
  rw [← list_mul_sum] at hsumrows
  rw [cast_map_sum rows (fun ρ => ρ.w) (fun ρ => postBound ρ.h st.1 mN), mul_add]
  have hpostW := mul_le_mul_of_nonneg_left hpost hWR.le
  linarith only [hfin, hpostW, hsumrows]

end GridChain

end NDCS
