/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Sections 5.2, 7 and 8: the continuation for `multiple()` and `large()` (generic part)

The programs `multiple()` and `large()` of `verification/experiments/verify_general.py` add to their
finite parts (`NDCS/MixedProg.lean`) the continuation past the stage `N = 2500`:

* `multiple()`: for each row `(w, h, e)`, `w` times the cost beyond `N` at the input
  `h 2^{J' + G_1 + … + G_e}`;
* `large()`: `tail(ns)[4]`, the cost beyond `N` at `4 · 2^{J'}` ("for the tail use the original bound of
  four copies").

This file proves the generic facts needed to bound them with `ContRun.continuation_bound`:

* `lawGo`: the exact law of `J'` after a list of stages (non-skipped stages convolve with
  `CertStep.lawPt`); `multGo_masses`, `largeGo_masses`: the final mass lists of the programs dominate
  it below their length (`largeGo` steps `a` at every stage).
* `lawGo_moment`: the moment program `GridRun.truncGo` (first component, `m ← ⌈m · mass3/W⌉`)
  bounds `∑_{j<M} W Pr(J' = j) 8^j`.
* `shift_moment`: `∑_{j<M} (geom * v)_j 8^j ≤ (16/9) ∑_{j<M} v_j 8^j` (`E 8^G = 16/9`); `momE m e =
  ⌈m 16^e / 9^e⌉` is the moment bound after `e` geometric factors (the factor `(B-1)^e/(B-8)^e`
  of the Python code).
* `row_tail`: for the masses `a` at `N` and a moment bound `m`, `W` times the expected cost beyond
  `N` at `h 2^{J' + G_1 + … + G_e}`, restricted to `J' + … < length a`, is at most
  `contTail h (pick a (shift a) (shift (shift a)) e) (momE m e)`.

The per-key numbers are in `NDCS/MixedTail.lean`.
-/
import NDCS.MixedLemmas
import NDCS.ContRun

namespace NDCS

namespace Mixed

open Finset CertStep GridCert GridRun ContRun Continuation

/-- The exact law (scaled masses) of `J'` after the stages `qs` from the stage index `k`. -/
noncomputable def lawGo (skip T : List ℕ) : List ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | [], _, v => v
  | q :: qs, k, v => if q ∈ skip then lawGo skip T qs (k + 1) v else
      lawGo skip T qs (k + 1) (conv (lawPt q (stageP q) (stageD T k q)) v)

theorem lawGo_smul (skip T : List ℕ) (c : ℝ) : ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ),
    lawGo skip T qs k (fun i => c * v i) = fun i => c * lawGo skip T qs k v i
  | [], _, _ => rfl
  | q :: qs, k, v => by
    simp only [lawGo]
    split_ifs
    · exact lawGo_smul skip T c qs (k + 1) v
    · rw [conv_smul']; exact lawGo_smul skip T c qs (k + 1) _

theorem lawGo_nonneg (skip T : List ℕ) : ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ),
    (∀ q ∈ qs, 2 ≤ q) → (∀ j, 0 ≤ v j) → ∀ j, 0 ≤ lawGo skip T qs k v j
  | [], _, _, _, hv => hv
  | q :: qs, k, v, hq, hv => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    simp only [lawGo]
    split_ifs
    · exact lawGo_nonneg skip T qs (k + 1) v hqs hv
    · obtain ⟨hd, hx⟩ := stage_ok T k q hq0
      exact lawGo_nonneg skip T qs (k + 1) _ hqs
        (conv_nonneg _ _ (lawPt_nonneg q _ _ hq0 hd hx) hv)

/-- The final masses of `multGo` dominate the exact law. -/
theorem multGo_masses (rows : List MRow) (skip T : List ℕ) :
    ∀ (qs : List ℕ) (k : ℕ) (a : List ℕ) (tot : ℕ) (v : ℕ → ℝ), (∀ q ∈ qs, 2 ≤ q) →
      (∀ i < a.length, v i ≤ a.getD i 0) →
      (multGo rows skip T qs k a tot).1.length = a.length ∧
      ∀ i < a.length, lawGo skip T qs k v i ≤ ((multGo rows skip T qs k a tot).1.getD i 0 : ℝ)
  | [], _, _, _, _, _, hv => ⟨rfl, hv⟩
  | q :: qs, k, a, tot, v, hq, hv => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    simp only [lawGo, multGo, force_eq, forceList_eq]
    split_ifs with hs
    · exact multGo_masses rows skip T qs (k + 1) a tot v hqs hv
    · obtain ⟨hd, hx⟩ := stage_ok T k q hq0
      have hd' : 2 * stageP q - stageT T k (stageP q) = stageD T k q := rfl
      rw [hd']
      have hlen := step_length a q (stageP q) (stageD T k q) 2
      rw [← hlen]
      exact multGo_masses rows skip T qs (k + 1) (step a q (stageP q) (stageD T k q) 2) _
        (conv (lawPt q (stageP q) (stageD T k q)) v) hqs (fun i hi => by
          rw [hlen] at hi
          exact step_dominates q (stageP q) _ hq0 hd hx a v hv i hi)

/-- The final masses `a` of `largeGo` dominate the exact law over all stages. -/
theorem largeGo_masses (T : List ℕ) (x y : ℕ) :
    ∀ (qs : List ℕ) (k : ℕ) (a b : List ℕ) (before reg heavy : ℕ) (v : ℕ → ℝ),
      (∀ q ∈ qs, 2 ≤ q) → (∀ i < a.length, v i ≤ a.getD i 0) →
      (largeGo T x y qs k a b before reg heavy).1.length = a.length ∧
      ∀ i < a.length, lawGo [] T qs k v i ≤ ((largeGo T x y qs k a b before reg heavy).1.getD i 0 : ℝ)
  | [], _, _, _, _, _, _, _, _, hv => ⟨rfl, hv⟩
  | q :: qs, k, a, b, before, reg, heavy, v, hq, hv => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    simp only [lawGo, largeGo, force_eq, forceList_eq, List.not_mem_nil, if_false]
    obtain ⟨hd, hx⟩ := stage_ok T k q hq0
    have hd' : 2 * stageP q - stageT T k (stageP q) = stageD T k q := rfl
    rw [hd']
    have hlen := step_length a q (stageP q) (stageD T k q) 2
    rw [← hlen]
    exact largeGo_masses T x y qs (k + 1) (step a q (stageP q) (stageD T k q) 2) _ _ _ _
      (conv (lawPt q (stageP q) (stageD T k q)) v) hqs (fun i hi => by
        rw [hlen] at hi
        exact step_dominates q (stageP q) _ hq0 hd hx a v hv i hi)

/-- **The moment program.** If `v ≥ 0` and `∑_{j<M} v_j 8^j ≤ m`, the first component of
`truncGo` after the stages bounds the moment of the exact law. -/
theorem lawGo_moment (S L W : ℕ) (hW : 0 < W) (skip T : List ℕ) (M : ℕ) :
    ∀ (qs : List ℕ) (k m acc : ℕ) (v : ℕ → ℝ), (∀ q ∈ qs, 3 ≤ q) → (∀ j, 0 ≤ v j) →
      ∑ j ∈ range M, v j * 8 ^ j ≤ m →
      ∑ j ∈ range M, lawGo skip T qs k v j * 8 ^ j ≤ ((truncGo S L W skip T qs k m acc).1 : ℝ)
  | [], _, _, _, _, _, _, hm => by simpa [lawGo, truncGo] using hm
  | q :: qs, k, m, acc, v, hq, hv0, hm => by
    have hq0 : 3 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 3 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    by_cases hs : q ∈ skip
    · simp only [lawGo, truncGo, if_pos hs]
      exact lawGo_moment S L W hW skip T M qs (k + 1) m acc v hqs hv0 hm
    · obtain ⟨hd, hx⟩ := stage_ok T k q (by omega)
      have hd' : 2 * stageP q - stageT T k (stageP q) = stageD T k q := rfl
      simp only [lawGo, truncGo, if_neg hs, force_eq, hd']
      set d := stageD T k q
      have hp0 := lawPt_nonneg q (stageP q) d (by omega) hd hx
      have hv0' := conv_nonneg _ v hp0 hv0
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
      exact lawGo_moment S L W hW skip T M qs (k + 1) _ _ _ hqs hv0' hm'

/-- `E 8^G = 16/9`: the moment of `J' + G`. -/
theorem shift_moment (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) (M : ℕ) :
    ∑ j ∈ range M, conv geom v j * 8 ^ j ≤ 16 / 9 * ∑ j ∈ range M, v j * 8 ^ j := by
  refine le_trans (conv_moment geom v geom_nonneg hv M) ?_
  have h2 : 0 ≤ ∑ j ∈ range M, v j * 8 ^ j := sum_nonneg fun j _ => mul_nonneg (hv j) (by positivity)
  exact mul_le_mul_of_nonneg_right (geom_eight_partial M) h2

theorem shiftN_nonneg (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) : ∀ e j, 0 ≤ shiftN e v j
  | 0, j => hv j
  | e + 1, j => conv_nonneg _ _ geom_nonneg (fun i => shiftN_nonneg v hv e i) j

theorem shiftN_moment (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) (M : ℕ) : ∀ e,
    ∑ j ∈ range M, shiftN e v j * 8 ^ j ≤ (16 / 9) ^ e * ∑ j ∈ range M, v j * 8 ^ j
  | 0 => by simp [shiftN]
  | e + 1 => by
    simp only [shiftN]
    refine le_trans (shift_moment _ (shiftN_nonneg v hv e) M) ?_
    have := shiftN_moment v hv M e
    rw [pow_succ]
    nlinarith

/-- The moment bound after `e` geometric factors: `⌈m 16^e / 9^e⌉`. -/
def momE (m e : ℕ) : ℕ := cdiv (m * 16 ^ e) (9 ^ e)

/-- **The continuation for one row.** For masses `a` at the stage `N` dominating `W v`, a moment
bound `W ∑ v_j 8^j ≤ m`, `e ≤ 2` geometric factors and a count `h ≥ 1`: `W` times the expected cost
of all stages beyond `N` (`stagesN`, `stagesJ` and any further increasing list `l₃` of primes beyond
`2^25`) at `h 2^{J' + G_1 + … + G_e}`, on `J' + … < length a`, is at most
`contTail h (pick a (shift a) (shift (shift a)) e) (momE m e)`. -/
theorem row_tail (T : ℕ → ℕ) (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·))
    (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) (a : List ℕ) (v : ℕ → ℝ) (hv0 : ∀ j, 0 ≤ v j)
    (hva : ∀ i < a.length, (Wsc : ℝ) * v i ≤ a.getD i 0) (m : ℕ)
    (hm : (Wsc : ℝ) * ∑ j ∈ range a.length, v j * 8 ^ j ≤ m) (e : ℕ) (he : e ≤ 2) (h : ℕ)
    (hh : 1 ≤ h) :
    (Wsc : ℝ) * ∑ j ∈ range a.length, shiftN e v j *
        cost T (stagesN ++ (stagesJ ++ l₃)) ((h : ℝ) * 2 ^ j)
      ≤ contTail h (pick a (shift a) (shift (shift a)) e) (momE m e) := by
  obtain ⟨hl, hp⟩ := pick_sound a (fun i => (Wsc : ℝ) * v i) hva e he
  rw [shiftN_smul] at hp
  have hW : (0 : ℝ) < Wsc := by exact_mod_cast Wsc_pos
  have key := continuation_bound T l₃ h₃ h₃p (pick a (shift a) (shift (shift a)) e) (shiftN e v)
    (fun j _ => shiftN_nonneg v hv0 e j) (by rw [hl]; exact hp)
    ((16 / 9) ^ e * ∑ j ∈ range a.length, v j * 8 ^ j) (by rw [hl]; exact shiftN_moment v hv0 _ e)
    (momE m e) (by
      unfold momE
      refine le_trans ?_ (le_cdiv _ _ (by positivity))
      push_cast
      rw [le_div_iff₀ (by positivity)]
      have e1 : (Wsc : ℝ) * ((16 / 9) ^ e * ∑ j ∈ range a.length, v j * 8 ^ j) * 9 ^ e =
          (Wsc * ∑ j ∈ range a.length, v j * 8 ^ j) * 16 ^ e := by
        rw [div_pow]; field_simp
      rw [e1]
      exact mul_le_mul_of_nonneg_right hm (by positivity)) h hh
  rw [hl] at key
  exact key

end Mixed

end NDCS
