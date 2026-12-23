/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Sections 5.2, 7 and 8: the exact costs over all stages and the truncation at `J' ≥ 45`

The certificate theorems for the large centres (`Mixed.T5big.bound`, …, `Mixed.TLarge.small_bound`,
`Mixed.TLarge.large_bound` in `NDCS/MixedTail.lean`) bound

* the exact finite part on `J' < 45` (`Mixed.multEx … 45 stagePrimes 3 δ₀`, `Mixed.heavyEx …`,
  `Mixed.regEx …`), and
* the continuation term `∑_{j < 45} Pr(J'_N = j) F(h 2^j)` with the backward cost
  `F = Continuation.cost T (stagesN ++ (stagesJ ++ l₃))`,

but **not** the mass at `J' ≥ 45` (paper: absorbed in `EPS`). This file makes that part explicit.

## The exact cost over all stages

For a truncation index `M` and a list `l₃` of primes beyond `2^25`, the exact (`W`-free) expected
stage costs over **all** stages `p_3, p_4, …` (`stagePrimes ++ (stagesN ++ (stagesJ ++ l₃))`), from
`J' = 0`, restricted at every stage to `J' < M`, are

* `multAll rows skip M l₃ = multEx rows skip plain M (all stages) 3 δ₀` (`multiple()`, Section 5.2),
* `heavyAll c M l₃ = heavyEx ns M c (all stages) 3 δ₀` (`large()`, centre `p ≥ 17` at the stage `c`),
* `regAll c M l₃ = regEx ns M c (22/198) (all stages) 3 δ₀ δ₀` (`large()`, centre `11`, `13`).

All three are nondecreasing in `M` (`multEx_mono_L`, `heavyEx_mono_L`, `regEx_mono_L`) and the
true expected cost is their supremum over `M`.

## The split

`multAll_split`, `heavyAll_split`, `regAll_split`: for every `M` and every truncation `T` of the laws
in `Continuation.cost`,

`X_All M l₃ = X_45 + X_tail T l₃ + X_trunc T M l₃`

where `X_45` is the finite part on `J' < 45` bounded by the certificate, `X_tail` the continuation
term of `MixedTail.lean` (syntactically the same expression), and

`X_trunc T M l₃ = (finite part on J' < M - finite part on J' < 45) + (exact cost after N on J' < M - X_tail T l₃)`

is the **truncation term**: the mass at `J' ≥ 45` in the finite part (`finTrunc*`, nonnegative,
`finTruncMult_nonneg` …) plus the difference between the exact cost after `N` (from the exact law
`lawAfter … stagePrimes 3 δ₀` of `J'_N`, which equals `Mixed.lawGo …` of `MixedTailGen.lean`,
`vN` there) and its continuation bound on `J'_N < 45`.

**What is needed numerically** (see `NDCS/MixedInstClose.lean`): `X_trunc T M l₃ ≤ R · 10^{-9}`
for some `T` and every `M`, `R` the normalisation (`r₁ r₂` for `multiple()`, `1` for `large()`):
this is the paper's `EPS = 10^33` relative to `W = 10^42`. (Mathematically any bound below
`R (1 - (V - EPS)/W)`, `V` the certificate value, would do; the closing lemmas use `R · 10^{-9}`.)
-/
import NDCS.MixedLemmas
import NDCS.GridRunPrimes
import NDCS.ContRunPrimes
import NDCS.Continuation

namespace NDCS

namespace MixedInst

open Finset CertStep GridCert GridRun Mixed ContRun

/-! ### Nonnegativity -/

theorem conv_lawPt_nonneg (T : List ℕ) (k q : ℕ) (hq : 2 ≤ q) (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) :
    ∀ j, 0 ≤ conv (lawPt q (stageP q) (stageD T k q)) v j := by
  obtain ⟨hd, hx⟩ := stage_ok T k q hq
  exact conv_nonneg _ _ (lawPt_nonneg q _ _ hq hd hx) hv

theorem conv_geom_nonneg (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) : ∀ j, 0 ≤ conv geom v j :=
  conv_nonneg _ _ geom_nonneg hv

theorem shiftN_nonneg : ∀ (e : ℕ) (v : ℕ → ℝ), (∀ j, 0 ≤ v j) → ∀ j, 0 ≤ shiftN e v j
  | 0, _, hv => hv
  | e + 1, v, hv => conv_geom_nonneg _ (shiftN_nonneg e v hv)

theorem delta0_nonneg' (j : ℕ) : 0 ≤ delta0 j := by unfold delta0; split_ifs <;> norm_num

/-! ### Monotonicity in the truncation index -/

theorem cst_mono_L {L L' : ℕ} (hL : L ≤ L') (t d h : ℕ) (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) :
    cst L t d h v ≤ cst L' t d h v := by
  unfold cst
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hL)
    (fun j _ _ => mul_nonneg (hv j) (rowPhi_nonneg _ _ _ _ _))

theorem mrowsEx_mono_L {L L' : ℕ} (hL : L ≤ L') (rows : List MRow) (t d : ℕ) (v : ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j) : mrowsEx rows L t d v ≤ mrowsEx rows L' t d v := by
  unfold mrowsEx
  induction rows with
  | nil => simp
  | cons ρ ρs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := mul_le_mul_of_nonneg_left (cst_mono_L hL t d ρ.h _ (shiftN_nonneg ρ.e v hv))
      (Nat.cast_nonneg ρ.w : (0 : ℝ) ≤ ρ.w)
    linarith

theorem multEx_mono_L {L L' : ℕ} (hL : L ≤ L') (rows : List MRow) (skip T : List ℕ) :
    ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ), (∀ q ∈ qs, 2 ≤ q) → (∀ j, 0 ≤ v j) →
      multEx rows skip T L qs k v ≤ multEx rows skip T L' qs k v
  | [], _, _, _, _ => le_refl _
  | q :: qs, k, v, hq, hv => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    simp only [multEx]
    split_ifs
    · exact multEx_mono_L hL rows skip T qs (k + 1) v hqs hv
    · exact add_le_add (mrowsEx_mono_L hL rows _ _ v hv)
        (multEx_mono_L hL rows skip T qs (k + 1) _ hqs (conv_lawPt_nonneg T k q hq0 v hv))

theorem heavyEx_mono_L {L L' : ℕ} (hL : L ≤ L') (T : List ℕ) (c : ℕ) :
    ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ), (∀ q ∈ qs, 2 ≤ q) → (∀ j, 0 ≤ v j) →
      heavyEx T L c qs k v ≤ heavyEx T L' c qs k v
  | [], _, _, _, _ => le_refl _
  | q :: qs, k, v, hq, hv => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    simp only [heavyEx]
    refine add_le_add ?_ (heavyEx_mono_L hL T c qs (k + 1) _ hqs
      (conv_lawPt_nonneg T k q hq0 v hv))
    split_ifs
    · exact cst_mono_L hL _ _ _ v hv
    · exact cst_mono_L hL _ _ _ v hv
    · have h1 := cst_mono_L hL (stageT T k (stageP q)) (stageD T k q) 1 v hv
      have h5 := cst_mono_L hL (stageT T k (stageP q)) (stageD T k q) 5 _ (conv_geom_nonneg v hv)
      linarith

theorem regEx_mono_L {L L' : ℕ} (hL : L ≤ L') (T : List ℕ) (c : ℕ) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∀ (qs : List ℕ) (k : ℕ) (v w : ℕ → ℝ), (∀ q ∈ qs, 2 ≤ q) → (∀ j, 0 ≤ v j) → (∀ j, 0 ≤ w j) →
      regEx T L c α qs k v w ≤ regEx T L' c α qs k v w
  | [], _, _, _, _, _, _ => le_refl _
  | q :: qs, k, v, w, hq, hv, hw => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    simp only [regEx]
    have hw' : ∀ j, 0 ≤ (if k = 5 then w else conv (lawPt q (stageP q) (stageD T k q)) w) j := by
      split_ifs
      · exact hw
      · exact conv_lawPt_nonneg T k q hq0 w hw
    refine add_le_add ?_ (regEx_mono_L hL T c α hα0 hα1 qs (k + 1) _ _ hqs
      (conv_lawPt_nonneg T k q hq0 v hv) hw')
    split_ifs
    · exact cst_mono_L hL _ _ _ v hv
    · exact cst_mono_L hL _ _ _ v hv
    · have h1 := cst_mono_L hL (stageT T k (stageP q)) (stageD T k q) 1 w hw
      have h5 := cst_mono_L hL (stageT T k (stageP q)) (stageD T k q) 5 w hw
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - α)
      have := mul_le_mul_of_nonneg_left h5 hα0
      linarith

/-! ### The law of `J'` after a list of stages, and splitting the stage list -/

/-- The exact law of `J'` after the stages `qs` (from the stage index `k`); the same recursion as
`Mixed.lawGo` of `NDCS/MixedTailGen.lean` (so `lawAfter skip T qs k v = lawGo skip T qs k v` by
induction on `qs`). -/
noncomputable def lawAfter (skip T : List ℕ) : List ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | [], _, v => v
  | q :: qs, k, v => if q ∈ skip then lawAfter skip T qs (k + 1) v else
      lawAfter skip T qs (k + 1) (conv (lawPt q (stageP q) (stageD T k q)) v)

theorem multEx_append (rows : List MRow) (skip T : List ℕ) (L : ℕ) :
    ∀ (qs₁ qs₂ : List ℕ) (k : ℕ) (v : ℕ → ℝ),
      multEx rows skip T L (qs₁ ++ qs₂) k v =
        multEx rows skip T L qs₁ k v +
          multEx rows skip T L qs₂ (k + qs₁.length) (lawAfter skip T qs₁ k v)
  | [], qs₂, k, v => by simp [multEx, lawAfter]
  | q :: qs, qs₂, k, v => by
    have e : k + (q :: qs).length = k + 1 + qs.length := by simp; omega
    rw [e, List.cons_append]
    by_cases hs : q ∈ skip
    · simp only [multEx, lawAfter, if_pos hs]
      exact multEx_append rows skip T L qs qs₂ (k + 1) v
    · simp only [multEx, lawAfter, if_neg hs]
      rw [multEx_append rows skip T L qs qs₂ (k + 1)]
      ring

theorem heavyEx_append (T : List ℕ) (L c : ℕ) :
    ∀ (qs₁ qs₂ : List ℕ) (k : ℕ) (v : ℕ → ℝ),
      heavyEx T L c (qs₁ ++ qs₂) k v =
        heavyEx T L c qs₁ k v + heavyEx T L c qs₂ (k + qs₁.length) (lawAfter [] T qs₁ k v)
  | [], qs₂, k, v => by simp [heavyEx, lawAfter]
  | q :: qs, qs₂, k, v => by
    have e : k + (q :: qs).length = k + 1 + qs.length := by simp; omega
    rw [e, List.cons_append]
    simp only [heavyEx, lawAfter, List.not_mem_nil, if_false]
    rw [heavyEx_append T L c qs qs₂ (k + 1)]
    ring

/-- The law of `J''` (`J'` without the stage index `5`, `regEx`). -/
noncomputable def lawAfter5 (T : List ℕ) : List ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | [], _, w => w
  | q :: qs, k, w => lawAfter5 T qs (k + 1)
      (if k = 5 then w else conv (lawPt q (stageP q) (stageD T k q)) w)

theorem regEx_append (T : List ℕ) (L c : ℕ) (α : ℝ) :
    ∀ (qs₁ qs₂ : List ℕ) (k : ℕ) (v w : ℕ → ℝ),
      regEx T L c α (qs₁ ++ qs₂) k v w =
        regEx T L c α qs₁ k v w +
          regEx T L c α qs₂ (k + qs₁.length) (lawAfter [] T qs₁ k v) (lawAfter5 T qs₁ k w)
  | [], qs₂, k, v, w => by simp [regEx, lawAfter, lawAfter5]
  | q :: qs, qs₂, k, v, w => by
    have e : k + (q :: qs).length = k + 1 + qs.length := by simp; omega
    rw [e, List.cons_append]
    simp only [regEx, lawAfter, lawAfter5, List.not_mem_nil, if_false]
    rw [regEx_append T L c α qs qs₂ (k + 1)]
    ring

/-! ### The stages after `N` and the continuation term -/

/-- The stages after `N = 2500`: `p_2501, …, p_200000`, the primes in `(p_200000, 2^25)`, then `l₃`. -/
noncomputable def restStages (l₃ : List ℕ) : List ℕ := stagesN ++ (stagesJ ++ l₃)

/-- All stages `p_3, p_4, …` (stage indices from `3`). -/
noncomputable def allStages (l₃ : List ℕ) : List ℕ := stagePrimes ++ restStages l₃

/-- The stage index of the first stage after `N` (`= 2501`). -/
def kN : ℕ := 3 + stagePrimes.length

/-! #### `multiple()` -/

/-- **The exact cost of `multiple()` over all stages**, `J' < M` at every stage (unnormalised). -/
noncomputable def multAll (rows : List MRow) (skip : List ℕ) (M : ℕ) (l₃ : List ℕ) : ℝ :=
  multEx rows skip schedPlain M (allStages l₃) 3 delta0

/-- The exact law of `J'` at `N` for `multiple()` (`T5big.vN` etc. of `MixedTail.lean`). -/
noncomputable def vNmult (skip : List ℕ) : ℕ → ℝ := lawAfter skip schedPlain stagePrimes 3 delta0

/-- The continuation term of `MixedTail.lean` (`T5big.bound`, third summand, without `W`). -/
noncomputable def multTail (rows : List MRow) (vN : ℕ → ℝ) (T : ℕ → ℕ) (l₃ : List ℕ) : ℝ :=
  (rows.map fun ρ => (ρ.w : ℝ) * ∑ j ∈ range 45, shiftN ρ.e vN j *
    Continuation.cost T (stagesN ++ (stagesJ ++ l₃)) ((ρ.h : ℝ) * 2 ^ j)).sum

/-- Truncation in the finite part: the stage costs at `45 ≤ J' < M` of the stages up to `N`. -/
noncomputable def finTruncMult (rows : List MRow) (skip : List ℕ) (M : ℕ) : ℝ :=
  multEx rows skip schedPlain M stagePrimes 3 delta0 - multEx rows skip schedPlain 45 stagePrimes 3 delta0

/-- The exact cost after `N` on `J' < M`. -/
noncomputable def postMult (rows : List MRow) (skip : List ℕ) (M : ℕ) (l₃ : List ℕ) : ℝ :=
  multEx rows skip schedPlain M (restStages l₃) kN (vNmult skip)

/-- **The truncation term of `multiple()`.** -/
noncomputable def multTrunc (rows : List MRow) (skip : List ℕ) (T : ℕ → ℕ) (M : ℕ)
    (l₃ : List ℕ) : ℝ :=
  finTruncMult rows skip M + (postMult rows skip M l₃ - multTail rows (vNmult skip) T l₃)

theorem multAll_split (rows : List MRow) (skip : List ℕ) (T : ℕ → ℕ) (M : ℕ) (l₃ : List ℕ) :
    multAll rows skip M l₃ = multEx rows skip schedPlain 45 stagePrimes 3 delta0 +
      multTail rows (vNmult skip) T l₃ + multTrunc rows skip T M l₃ := by
  unfold multAll allStages multTrunc finTruncMult postMult vNmult kN
  rw [multEx_append]
  ring

theorem finTruncMult_nonneg (rows : List MRow) (skip : List ℕ) {M : ℕ} (hM : 45 ≤ M) :
    0 ≤ finTruncMult rows skip M := by
  unfold finTruncMult
  have := multEx_mono_L hM rows skip schedPlain stagePrimes 3 delta0
    (fun q hq => by have := stagePrimes_ge q hq; omega) delta0_nonneg'
  linarith

theorem multAll_mono (rows : List MRow) (skip : List ℕ) {M M' : ℕ} (hM : M ≤ M') (l₃ : List ℕ)
    (hrest : ∀ q ∈ restStages l₃, 2 ≤ q) :
    multAll rows skip M l₃ ≤ multAll rows skip M' l₃ := by
  unfold multAll
  refine multEx_mono_L hM rows skip schedPlain _ 3 delta0 ?_ delta0_nonneg'
  intro q hq
  unfold allStages at hq
  rcases List.mem_append.1 hq with h | h
  · have := stagePrimes_ge q h; omega
  · exact hrest q h

/-! #### `large()` -/

/-- The exact law of `J'` at `N` for `large()` (`TLarge.vN` of `MixedTail.lean`). -/
noncomputable def vNlarge : ℕ → ℝ := lawAfter [] schedNs stagePrimes 3 delta0

/-- The continuation term of `large()` (`TLarge.tail_bound`, without `W`). -/
noncomputable def largeTail (T : ℕ → ℕ) (l₃ : List ℕ) : ℝ :=
  ∑ j ∈ range 45, vNlarge j * Continuation.cost T (stagesN ++ (stagesJ ++ l₃)) ((4 : ℕ) * 2 ^ j)

/-- **The exact cost of `large()`, centre `p ≥ 17` at the stage `c`, over all stages.** -/
noncomputable def heavyAll (c M : ℕ) (l₃ : List ℕ) : ℝ :=
  heavyEx schedNs M c (allStages l₃) 3 delta0

/-- **The truncation term of `large()`, centre `p ≥ 17`.** -/
noncomputable def heavyTrunc (c : ℕ) (T : ℕ → ℕ) (M : ℕ) (l₃ : List ℕ) : ℝ :=
  (heavyEx schedNs M c stagePrimes 3 delta0 - heavyEx schedNs 45 c stagePrimes 3 delta0) +
    (heavyEx schedNs M c (restStages l₃) kN vNlarge - largeTail T l₃)

theorem heavyAll_split (c : ℕ) (T : ℕ → ℕ) (M : ℕ) (l₃ : List ℕ) :
    heavyAll c M l₃ = heavyEx schedNs 45 c stagePrimes 3 delta0 + largeTail T l₃ +
      heavyTrunc c T M l₃ := by
  unfold heavyAll allStages heavyTrunc vNlarge kN
  rw [heavyEx_append]
  ring

/-- The law of `J''` at `N` (without the stage index `5`). -/
noncomputable def wNlarge : ℕ → ℝ := lawAfter5 schedNs stagePrimes 3 delta0

/-- **The exact cost of `large()`, centre `11` or `13` at the stage `c`, over all stages.** -/
noncomputable def regAll (c M : ℕ) (l₃ : List ℕ) : ℝ :=
  regEx schedNs M c ((22 : ℕ) / (198 : ℕ) : ℝ) (allStages l₃) 3 delta0 delta0

/-- **The truncation term of `large()`, centres `11`, `13`.** -/
noncomputable def regTrunc (c : ℕ) (T : ℕ → ℕ) (M : ℕ) (l₃ : List ℕ) : ℝ :=
  (regEx schedNs M c ((22 : ℕ) / (198 : ℕ) : ℝ) stagePrimes 3 delta0 delta0 -
      regEx schedNs 45 c ((22 : ℕ) / (198 : ℕ) : ℝ) stagePrimes 3 delta0 delta0) +
    (regEx schedNs M c ((22 : ℕ) / (198 : ℕ) : ℝ) (restStages l₃) kN vNlarge wNlarge -
      largeTail T l₃)

theorem regAll_split (c : ℕ) (T : ℕ → ℕ) (M : ℕ) (l₃ : List ℕ) :
    regAll c M l₃ = regEx schedNs 45 c ((22 : ℕ) / (198 : ℕ) : ℝ) stagePrimes 3 delta0 delta0 +
      largeTail T l₃ + regTrunc c T M l₃ := by
  unfold regAll allStages regTrunc vNlarge wNlarge kN
  rw [regEx_append]
  ring

end MixedInst

end NDCS
