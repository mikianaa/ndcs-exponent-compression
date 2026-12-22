/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Sections 5 and 7: the programs `multiple()` and `large()` and their soundness

This file writes in Lean (pure functions on `ℕ`, every intermediate value forced, as in
`NDCS/GridRun.lean`) the two programs of `verification/experiments/verify_general.py` that treat
large centres:

* `multiple(s)` (paper, end of Section 5.2, "For a centre `p ≥ 17` …"): grids whose core contains a
  prime `p ≥ 17`. The positive choice count at such a centre is dominated by `1 + G` with
  `Pr(G ≥ j) = 17^{-j}`, and `1 + 2X_p ≤ 3 · 2^G` (see `NDCS/MixedLemmas.lean`). In the program
  this multiplies `2^{J'}` by `2^G`, i.e. it convolves the masses of `J'` with the law of `G`
  (`geom j = (16/17) 17^{-j}`), computed with upward rounding by `shift`.
  `multGo` is the stage loop of `multiple()` (the variable `tot` without the initial term and
  without the continuation).
* `large(s)` (paper, Section 7, first paragraph): a tripled list centred at `p ≥ 11`.
  `largeGo` is the stage loop of `large()`, returning the final masses and the three accumulated
  values `before`, `reg` and `heavy`.

## Exact quantities

All exact quantities are stated on the retained indices `J' < L` (`L` the length of the mass
lists; the mass at `J' ≥ L` is bounded separately, as for the grids). For a stage `(t, d)` and a
count multiplier `h`, `cst L t d h v = ∑_{j<L} v_j (2h 2^j - t)₊ / d`; if `v_j = W Pr(J' = j)` this
is `W E[φ_q(h 2^{J'}) 1[J' < L]]` with `φ_q(x) = (2x - t)₊/D_q` (`GridCert.rowPhi` with `r = 0`).

* `multEx rows skip T L qs k v`: for each row `(w, h, e)` of the core table, `w` times the cost at
  the count `h 2^{J' + G_1 + … + G_e}` (`shiftN e v`), summed over the non-skipped stages, the
  masses convolved with the stage laws (`CertStep.lawPt`).
* `heavyEx T L c qs k v`: centre `p ≥ 17` at the stage `c`: before `c` the cost at `2^{J'}`, at `c`
  the cost at `4 · 2^{J'}`, after `c` the cost with the multiplier `1` (weight `13/14`) or
  `5 · 2^G` (weight `1/14`); `J'` runs over all stages ("add an ordinary coordinate at the old
  position"). With `c` beyond the list, this is the option "the centre lies beyond the finite
  calculation" (`before`).
* `regEx T L c α qs k v w`: centre `11` or `13` at the stage `c ∈ {5, 6}`, exchanged into position
  `11` afterwards: after `c` the cost is `(1 - α) cost(2^{J''}) + α cost(5 · 2^{J''})` with
  `α = a_11` and `J''` the exponent without the stage `k = 5` (masses `w`).

## Soundness

* `shift_sound`: `conv geom v j ≤ (shift u)_j` for `j < L` if `v ≤ u` below `L`.
* `multGo_sound`: `tot + multEx … ≤ tot_out`.
* `heavy_sound`: for every centre stage `c` with `p_c ≥ 17` (or `c` past the end),
  `W`-scaled `heavyEx ≤ max(before_out, heavy_out)`.
* `reg_sound`: for `c = 5` (`q = 11`) or `c = 6` (`q = 13`), `regEx ≤ reg_out`.

The per-key runs are in `NDCS/MixedRun*.lean`; the mathematical lemmas justifying the exact
quantities (pure powers, prefix masses, the couplings, `a_p ≤ 1/14`) are in
`NDCS/MixedLemmas.lean`.
-/
import NDCS.GridRun

namespace NDCS

namespace Mixed

open Finset CertStep GridCert GridRun

/-! ### The geometric shift -/

/-- `shift` of `verify_general.py`: `carry ← ⌈(carry + 16 z) / 17⌉`, output the carries. -/
def shiftGo : List ℕ → ℕ → List ℕ
  | [], _ => []
  | z :: zs, c => force (cdiv (c + 16 * z) 17) fun c' => c' :: shiftGo zs c'

/-- Multiplication of `2^{J'}` by `2^G`, `Pr(G ≥ j) = 17^{-j}` (upper rounding). -/
def shift (u : List ℕ) : List ℕ := shiftGo u 0

theorem shiftGo_length : ∀ (l : List ℕ) (c : ℕ), (shiftGo l c).length = l.length
  | [], _ => rfl
  | z :: zs, c => by simp [shiftGo, force_eq, shiftGo_length zs]

theorem shift_length (u : List ℕ) : (shift u).length = u.length := shiftGo_length u 0

/-- The point masses of `G`: `Pr(G = j) = (16/17) 17^{-j}`. -/
noncomputable def geom (j : ℕ) : ℝ := 16 / 17 * (1 / 17) ^ j

theorem geom_nonneg (j : ℕ) : 0 ≤ geom j := by unfold geom; positivity

/-- The recursion of the carries (exact). -/
noncomputable def carryR (v : ℕ → ℝ) (X : ℝ) : ℕ → ℝ
  | 0 => (X + 16 * v 0) / 17
  | i + 1 => (carryR v X i + 16 * v (i + 1)) / 17

theorem carryR_succ (v : ℕ → ℝ) (X : ℝ) : ∀ i,
    carryR v X (i + 1) = carryR (fun j => v (j + 1)) (carryR v X 0) i
  | 0 => by simp [carryR]
  | i + 1 => by
    show (carryR v X (i + 1) + 16 * v (i + 1 + 1)) / 17 =
      (carryR (fun j => v (j + 1)) (carryR v X 0) i + 16 * v (i + 1 + 1)) / 17
    rw [carryR_succ v X i]

theorem conv_geom_succ (v : ℕ → ℝ) (j : ℕ) :
    conv geom v (j + 1) = 16 / 17 * v (j + 1) + 1 / 17 * conv geom v j := by
  unfold conv
  rw [sum_range_succ', mul_sum]
  have : ∀ k ∈ range (j + 1), geom (k + 1) * v (j + 1 - (k + 1)) = 1 / 17 * (geom k * v (j - k)) := by
    intro k _
    rw [show j + 1 - (k + 1) = j - k by omega]
    unfold geom; ring
  rw [sum_congr rfl this]
  simp [geom]
  ring

theorem conv_geom_eq (v : ℕ → ℝ) : ∀ j, conv geom v j = carryR v 0 j
  | 0 => by simp [conv, geom, carryR]; ring
  | j + 1 => by
    rw [conv_geom_succ, conv_geom_eq v j, carryR]; ring

theorem shiftGo_sound : ∀ (l : List ℕ) (c : ℕ) (v : ℕ → ℝ) (X : ℝ), X ≤ c →
    (∀ i < l.length, v i ≤ l.getD i 0) →
    ∀ i < l.length, carryR v X i ≤ ((shiftGo l c).getD i 0 : ℝ)
  | [], _, _, _, _, _, i, hi => absurd hi (by simp)
  | z :: zs, c, v, X, hX, hv, i, hi => by
    simp only [shiftGo, force_eq]
    have h0 : carryR v X 0 ≤ (cdiv (c + 16 * z) 17 : ℝ) := by
      refine le_trans ?_ (le_cdiv _ _ (by norm_num))
      have := hv 0 (by simp)
      simp only [List.getD_cons_zero] at this
      simp only [carryR]
      push_cast
      have : (16 : ℝ) * v 0 ≤ 16 * z := by linarith
      apply div_le_div_of_nonneg_right _ (by norm_num)
      linarith
    cases i with
    | zero => simpa using h0
    | succ i =>
      simp only [List.getD_cons_succ]
      rw [carryR_succ]
      exact shiftGo_sound zs _ (fun j => v (j + 1)) _ h0
        (fun i' hi' => by
          have := hv (i' + 1) (by simp; omega)
          simpa using this) i (by simp at hi; omega)

/-- **Soundness of `shift`.** -/
theorem shift_sound (u : List ℕ) (v : ℕ → ℝ) (hv : ∀ i < u.length, v i ≤ u.getD i 0) :
    ∀ j < (shift u).length, conv geom v j ≤ ((shift u).getD j 0 : ℝ) := by
  intro j hj
  rw [conv_geom_eq]
  rw [shift_length] at hj
  exact shiftGo_sound u 0 v 0 (by simp) hv j hj

/-! ### Exact stage costs -/

/-- `∑_{j<L} v_j (2h 2^j - t)₊ / d`. -/
noncomputable def cst (L t d h : ℕ) (v : ℕ → ℝ) : ℝ := ∑ j ∈ range L, v j * rowPhi t d 0 h j

/-- `loss(u, h)` of `large()`: `∑_j u_j (2h 2^j - t)₊`. -/
def loss (u : List ℕ) (h t : ℕ) : ℕ := rowA t 0 u (2 * h) 0

theorem loss_sound (u : List ℕ) (v : ℕ → ℝ) (hv : ∀ i < u.length, v i ≤ u.getD i 0)
    (t d h : ℕ) (hd : 0 < d) : cst u.length t d h v ≤ (loss u h t : ℝ) / d := by
  unfold cst loss
  rw [rowA_eq, zero_add]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  push_cast
  rw [sum_div]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  rw [Nat.sub_zero, natSub_cast']
  unfold rowPhi
  have e : ((2 * h * 2 ^ j : ℕ) : ℝ) = 2 * (h : ℝ) * 2 ^ j := by push_cast; ring
  rw [e]
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  have hp := pos_nonneg (2 * (h : ℝ) * 2 ^ j - t)
  have hvj := hv j hj'
  generalize pos (2 * (h : ℝ) * 2 ^ j - t) = X at hp ⊢
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvj hp) hdR.le

theorem cst_nonneg (L t d h : ℕ) (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) : 0 ≤ cst L t d h v :=
  sum_nonneg fun j _ => mul_nonneg (hv j) (rowPhi_nonneg _ _ _ _ _)

/-! ### `multiple()` -/

/-- A row of the core table of `multiple()`: weight `w`, count `h`, number `e` of geometric
factors (`exp` of the Python code). -/
structure MRow where
  w : ℕ
  h : ℕ
  e : ℕ
  deriving DecidableEq, Repr

/-- `u[exp]` of the Python code. -/
def pick (a a1 a2 : List ℕ) : ℕ → List ℕ
  | 0 => a
  | 1 => a1
  | _ => a2

/-- The rows at one stage: `tot += ⌈w ∑_r u[e]_r (2h 2^r - t)₊ / d⌉`. -/
def mrowsGo (a a1 a2 : List ℕ) (t d : ℕ) : List MRow → ℕ → ℕ
  | [], acc => acc
  | ρ :: ρs, acc =>
    force (acc + cdiv (ρ.w * rowA t 0 (pick a a1 a2 ρ.e) (2 * ρ.h) 0) d) fun acc' =>
      mrowsGo a a1 a2 t d ρs acc'

/-- **The stage loop of `multiple()`.** Returns the final masses and `tot`. -/
def multGo (rows : List MRow) (skip T : List ℕ) : List ℕ → ℕ → List ℕ → ℕ → List ℕ × ℕ
  | [], _, a, tot => (a, tot)
  | q :: qs, k, a, tot =>
    if q ∈ skip then multGo rows skip T qs (k + 1) a tot else
    force (stageP q) fun P =>
    force (stageT T k P) fun t =>
    force (2 * P - t) fun d =>
    forceList (shift a) fun a1 =>
    forceList (shift a1) fun a2 =>
    force (mrowsGo a a1 a2 t d rows tot) fun tot' =>
    forceList (step a q P d 2) fun a' =>
    multGo rows skip T qs (k + 1) a' tot'

/-- `e` geometric factors: the masses of `J' + G_1 + … + G_e`. -/
noncomputable def shiftN : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, v => v
  | e + 1, v => conv geom (shiftN e v)

/-- The exact cost of the rows at one stage. -/
noncomputable def mrowsEx (rows : List MRow) (L t d : ℕ) (v : ℕ → ℝ) : ℝ :=
  (rows.map fun ρ => (ρ.w : ℝ) * cst L t d ρ.h (shiftN ρ.e v)).sum

/-- The exact quantity of `multGo` (truncated at `L`). -/
noncomputable def multEx (rows : List MRow) (skip T : List ℕ) (L : ℕ) :
    List ℕ → ℕ → (ℕ → ℝ) → ℝ
  | [], _, _ => 0
  | q :: qs, k, v =>
    if q ∈ skip then multEx rows skip T L qs (k + 1) v else
    mrowsEx rows L (stageT T k (stageP q)) (stageD T k q) v +
      multEx rows skip T L qs (k + 1) (conv (lawPt q (stageP q) (stageD T k q)) v)

theorem pick_sound (a : List ℕ) (v : ℕ → ℝ) (hv : ∀ i < a.length, v i ≤ a.getD i 0) (e : ℕ)
    (he : e ≤ 2) : (pick a (shift a) (shift (shift a)) e).length = a.length ∧
      ∀ i < a.length, shiftN e v i ≤ (pick a (shift a) (shift (shift a)) e).getD i 0 := by
  have h1 : ∀ i < (shift a).length, conv geom v i ≤ ((shift a).getD i 0 : ℝ) := shift_sound a v hv
  have h2 : ∀ i < (shift (shift a)).length, conv geom (conv geom v) i ≤
      ((shift (shift a)).getD i 0 : ℝ) := shift_sound (shift a) _ h1
  rcases e with _ | _ | _ | e
  · exact ⟨rfl, hv⟩
  · refine ⟨shift_length a, fun i hi => ?_⟩
    exact h1 i (by rw [shift_length]; exact hi)
  · refine ⟨by simp [pick, shift_length], fun i hi => ?_⟩
    exact h2 i (by rw [shift_length, shift_length]; exact hi)
  · omega

theorem mrowsGo_sound (a : List ℕ) (v : ℕ → ℝ) (hv : ∀ i < a.length, v i ≤ a.getD i 0)
    (t d : ℕ) (hd : 0 < d) : ∀ (rows : List MRow), (∀ ρ ∈ rows, ρ.e ≤ 2) → ∀ acc : ℕ,
    (acc : ℝ) + mrowsEx rows a.length t d v ≤
      (mrowsGo a (shift a) (shift (shift a)) t d rows acc : ℝ)
  | [], _, acc => by simp [mrowsEx, mrowsGo]
  | ρ :: ρs, he, acc => by
    simp only [mrowsGo, force_eq]
    have ih := mrowsGo_sound a v hv t d hd ρs (fun r hr => he r (List.mem_cons_of_mem _ hr))
      (acc + cdiv (ρ.w * rowA t 0 (pick a (shift a) (shift (shift a)) ρ.e) (2 * ρ.h) 0) d)
    obtain ⟨hl, hp⟩ := pick_sound a v hv ρ.e (he ρ (List.mem_cons_self ..))
    have hs := loss_sound _ _ (by rw [hl]; exact hp) t d ρ.h hd
    rw [hl] at hs
    unfold loss at hs
    have hc := le_cdiv (ρ.w * rowA t 0 (pick a (shift a) (shift (shift a)) ρ.e) (2 * ρ.h) 0) d hd
    have hw : (0 : ℝ) ≤ ρ.w := Nat.cast_nonneg _
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hm : (ρ.w : ℝ) * cst a.length t d ρ.h (shiftN ρ.e v) ≤
        ((ρ.w * rowA t 0 (pick a (shift a) (shift (shift a)) ρ.e) (2 * ρ.h) 0 : ℕ) : ℝ) / d := by
      push_cast
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hs hw
    simp only [mrowsEx, List.map_cons, List.sum_cons] at ih ⊢
    push_cast at ih hc hm ⊢
    linarith

/-- **Soundness of `multGo`.** If the masses `v` are dominated by `a` below its length `L`, then
`tot` plus the exact truncated cost is at most the program's `tot`. -/
theorem multGo_sound (rows : List MRow) (skip T : List ℕ) (hrows : ∀ ρ ∈ rows, ρ.e ≤ 2) :
    ∀ (qs : List ℕ) (k : ℕ) (a : List ℕ) (tot : ℕ) (v : ℕ → ℝ), (∀ q ∈ qs, 2 ≤ q) →
      (∀ i < a.length, v i ≤ a.getD i 0) →
      (tot : ℝ) + multEx rows skip T a.length qs k v ≤ ((multGo rows skip T qs k a tot).2 : ℝ)
  | [], _, _, _, _, _, _ => by simp [multEx, multGo]
  | q :: qs, k, a, tot, v, hq, hv => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    simp only [multEx, multGo, force_eq, forceList_eq]
    split_ifs with hs
    · exact multGo_sound rows skip T hrows qs (k + 1) a tot v hqs hv
    · obtain ⟨hd, hx⟩ := stage_ok T k q hq0
      have hd' : 2 * stageP q - stageT T k (stageP q) = stageD T k q := rfl
      rw [hd']
      set d := stageD T k q
      set a' := step a q (stageP q) d 2
      have hlen : a'.length = a.length := step_length _ _ _ _ _
      have hv' : ∀ i < a'.length, conv (lawPt q (stageP q) d) v i ≤ a'.getD i 0 := by
        intro i hi
        rw [hlen] at hi
        exact step_dominates q (stageP q) d hq0 hd hx a v hv i hi
      have ih := multGo_sound rows skip T hrows qs (k + 1) a'
        (mrowsGo a (shift a) (shift (shift a)) (stageT T k (stageP q)) d rows tot) _ hqs hv'
      have hc := mrowsGo_sound a v hv (stageT T k (stageP q)) d hd rows hrows tot
      rw [hlen] at ih
      linarith

/-! ### `large()` -/

/-- The state `(a, b, before, reg, heavy)` of `large()`. -/
abbrev LState := List ℕ × List ℕ × ℕ × ℕ × ℕ

/-- **The stage loop of `large()`.** `x / y = a_11` (`x = 2 p0`, `y = q0 d0` with the stage `k = 5`).
At every stage: `start = before + ⌈loss(a, 4)/d⌉`;
`reg ← start` at `k = 5`, `reg ← max(reg + ⌈((y - x) loss(b, 1) + x loss(b, 5))/(y d)⌉, start or 0)`
for `k > 5` (`start` only while `q < 17`);
`heavy ← max(heavy, start)` at `q = 17`, `heavy ← max(heavy + ⌈(13 loss(a, 1) + loss(shift a, 5))/(14 d)⌉, start)`
for `q > 17`; `before += ⌈loss(a, 1)/d⌉`; `a ← step(a)`, `b ← step(b)` except at `k = 5`. -/
def largeGo (T : List ℕ) (x y : ℕ) : List ℕ → ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → LState
  | [], _, a, b, before, reg, heavy => (a, b, before, reg, heavy)
  | q :: qs, k, a, b, before, reg, heavy =>
    force (stageP q) fun P =>
    force (stageT T k P) fun t =>
    force (2 * P - t) fun d =>
    force (loss a 1 t) fun l1 =>
    force (before + cdiv (loss a 4 t) d) fun start =>
    force (if k < 5 then reg else if k = 5 then start else
      max (reg + cdiv ((y - x) * loss b 1 t + x * loss b 5 t) (y * d))
        (if q < 17 then start else 0)) fun reg' =>
    force (if q < 17 then heavy else if q = 17 then max heavy start else
      max (heavy + cdiv (13 * l1 + loss (shift a) 5 t) (14 * d)) start) fun heavy' =>
    force (before + cdiv l1 d) fun before' =>
    forceList (step a q P d 2) fun a' =>
    forceList (if k = 5 then b else step b q P d 2) fun b' =>
    largeGo T x y qs (k + 1) a' b' before' reg' heavy'

/-- Exact quantity for a centre `p ≥ 17` at the stage `c` (or beyond the list). -/
noncomputable def heavyEx (T : List ℕ) (L c : ℕ) : List ℕ → ℕ → (ℕ → ℝ) → ℝ
  | [], _, _ => 0
  | q :: qs, k, v =>
    (if k < c then cst L (stageT T k (stageP q)) (stageD T k q) 1 v
      else if k = c then cst L (stageT T k (stageP q)) (stageD T k q) 4 v
      else 13 / 14 * cst L (stageT T k (stageP q)) (stageD T k q) 1 v +
        1 / 14 * cst L (stageT T k (stageP q)) (stageD T k q) 5 (conv geom v)) +
      heavyEx T L c qs (k + 1) (conv (lawPt q (stageP q) (stageD T k q)) v)

/-- Exact quantity for a centre `11` or `13` at the stage `c`, exchanged into position `11`
afterwards (`w`: the masses without the stage `k = 5`). -/
noncomputable def regEx (T : List ℕ) (L c : ℕ) (α : ℝ) :
    List ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | [], _, _, _ => 0
  | q :: qs, k, v, w =>
    (if k < c then cst L (stageT T k (stageP q)) (stageD T k q) 1 v
      else if k = c then cst L (stageT T k (stageP q)) (stageD T k q) 4 v
      else (1 - α) * cst L (stageT T k (stageP q)) (stageD T k q) 1 w +
        α * cst L (stageT T k (stageP q)) (stageD T k q) 5 w) +
      regEx T L c α qs (k + 1) (conv (lawPt q (stageP q) (stageD T k q)) v)
        (if k = 5 then w else conv (lawPt q (stageP q) (stageD T k q)) w)

/-! #### Monotonicity of the outputs -/

theorem largeGo_before_mono (T : List ℕ) (x y : ℕ) : ∀ (qs : List ℕ) (k : ℕ) (a b : List ℕ)
    (before reg heavy : ℕ), before ≤ (largeGo T x y qs k a b before reg heavy).2.2.1
  | [], _, _, _, _, _, _ => le_refl _
  | q :: qs, k, a, b, before, reg, heavy => by
    simp only [largeGo, force_eq, forceList_eq]
    exact le_trans (Nat.le_add_right _ _) (largeGo_before_mono T x y qs _ _ _ _ _ _)

/-- After the stage `c`, with all remaining `q > 17`: `heavy` grows by at least the exact cost. -/
theorem heavy_after (T : List ℕ) (x y c : ℕ) : ∀ (qs : List ℕ) (k : ℕ) (a b : List ℕ)
    (before reg heavy : ℕ) (v : ℕ → ℝ), c < k → (∀ q ∈ qs, 17 < q) →
    (∀ i < a.length, v i ≤ a.getD i 0) →
    (heavy : ℝ) + heavyEx T a.length c qs k v ≤ (largeGo T x y qs k a b before reg heavy).2.2.2.2
  | [], _, _, _, _, _, _, _, _, _, _ => by simp [heavyEx, largeGo]
  | q :: qs, k, a, b, before, reg, heavy, v, hck, hq, hv => by
    have hq0 : 17 < q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 17 < q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    obtain ⟨hd, hx⟩ := stage_ok T k q (by omega)
    have hd' : 2 * stageP q - stageT T k (stageP q) = stageD T k q := rfl
    simp only [heavyEx, largeGo, force_eq, forceList_eq, hd',
      if_neg (show ¬ k < c by omega), if_neg (show k ≠ c by omega),
      if_neg (show ¬ q < 17 by omega), if_neg (show q ≠ 17 by omega)]
    set t := stageT T k (stageP q)
    set d := stageD T k q
    set a' := step a q (stageP q) d 2
    have hlen : a'.length = a.length := step_length _ _ _ _ _
    have hv' : ∀ i < a'.length, conv (lawPt q (stageP q) d) v i ≤ a'.getD i 0 := by
      intro i hi
      rw [hlen] at hi
      exact step_dominates q (stageP q) d (by omega) hd hx a v hv i hi
    set inc := cdiv (13 * loss a 1 t + loss (shift a) 5 t) (14 * d)
    have h1 := loss_sound a v hv t d 1 hd
    have h5 := loss_sound (shift a) (conv geom v) (shift_sound a v hv) t d 5 hd
    rw [shift_length] at h5
    have hc := le_cdiv (13 * loss a 1 t + loss (shift a) 5 t) (14 * d) (by omega)
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hinc : 13 / 14 * cst a.length t d 1 v + 1 / 14 * cst a.length t d 5 (conv geom v)
        ≤ (inc : ℝ) := by
      refine le_trans ?_ hc
      push_cast
      have e : ((13 : ℝ) * loss a 1 t + loss (shift a) 5 t) / (14 * d) =
          13 / 14 * ((loss a 1 t : ℝ) / d) + 1 / 14 * ((loss (shift a) 5 t : ℝ) / d) := by
        field_simp
      rw [e]
      linarith
    have hm : (heavy : ℝ) + inc ≤ ((max (heavy + inc) (before + cdiv (loss a 4 t) d) : ℕ) : ℝ) := by
      have : heavy + inc ≤ max (heavy + inc) (before + cdiv (loss a 4 t) d) := le_max_left _ _
      exact_mod_cast this
    refine le_trans ?_ (heavy_after T x y c qs (k + 1) a' _ _ _ _
      (conv (lawPt q (stageP q) d) v) (by omega) hqs hv')
    rw [hlen]
    linarith

/-- **Soundness of `heavy` and `before`.** For a centre stage `c` with `p_c ≥ 17` (all later stages
`> 17`, which holds for an increasing list), or with `c` beyond the list, the exact quantity is at
most `max(before_out, heavy_out)`. -/
theorem heavy_sound (T : List ℕ) (x y c : ℕ) : ∀ (qs : List ℕ) (k : ℕ) (a b : List ℕ)
    (before reg heavy : ℕ) (v : ℕ → ℝ), k ≤ c → (∀ q ∈ qs, 2 ≤ q) →
    qs.Pairwise (· < ·) → (k + qs.length ≤ c ∨ 17 ≤ qs.getD (c - k) 0) →
    (∀ i < a.length, v i ≤ a.getD i 0) →
    (before : ℝ) + heavyEx T a.length c qs k v ≤
      max ((largeGo T x y qs k a b before reg heavy).2.2.1 : ℝ)
        ((largeGo T x y qs k a b before reg heavy).2.2.2.2 : ℝ)
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => by simp [heavyEx, largeGo]
  | q :: qs, k, a, b, before, reg, heavy, v, hkc, hq, hsort, hc, hv => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    obtain ⟨hd, hx⟩ := stage_ok T k q hq0
    have hd' : 2 * stageP q - stageT T k (stageP q) = stageD T k q := rfl
    rw [List.pairwise_cons] at hsort
    have hdR : (0 : ℝ) < stageD T k q := by exact_mod_cast hd
    rcases Nat.lt_or_ge k c with hlt | hge
    · -- the centre is later
      simp only [heavyEx, largeGo, force_eq, forceList_eq, hd', if_pos hlt]
      set t := stageT T k (stageP q)
      set d := stageD T k q
      set a' := step a q (stageP q) d 2
      have hlen : a'.length = a.length := step_length _ _ _ _ _
      have hv' : ∀ i < a'.length, conv (lawPt q (stageP q) d) v i ≤ a'.getD i 0 := by
        intro i hi
        rw [hlen] at hi
        exact step_dominates q (stageP q) d hq0 hd hx a v hv i hi
      have hc' : k + 1 + qs.length ≤ c ∨ 17 ≤ qs.getD (c - (k + 1)) 0 := by
        rcases hc with h | h
        · left; simp at h; omega
        · right
          have e : c - k = (c - (k + 1)) + 1 := by omega
          rw [e, List.getD_cons_succ] at h
          exact h
      refine le_trans ?_ (heavy_sound T x y c qs (k + 1) a' _ _ _ _
        (conv (lawPt q (stageP q) d) v) (by omega) hqs hsort.2 hc' hv')
      rw [hlen]
      have h1 := loss_sound a v hv t d 1 hd
      have hc1 := le_cdiv (loss a 1 t) d hd
      push_cast
      linarith
    · -- the centre is here
      have hkc' : k = c := le_antisymm hkc hge
      subst hkc'
      have h17 : 17 ≤ q := by
        rcases hc with h | h
        · simp at h
        · simpa using h
      simp only [heavyEx, largeGo, force_eq, forceList_eq, hd', lt_irrefl, if_false, if_true,
        if_neg (show ¬ q < 17 by omega)]
      set t := stageT T k (stageP q)
      set d := stageD T k q
      set a' := step a q (stageP q) d 2
      have hlen : a'.length = a.length := step_length _ _ _ _ _
      have hv' : ∀ i < a'.length, conv (lawPt q (stageP q) d) v i ≤ a'.getD i 0 := by
        intro i hi
        rw [hlen] at hi
        exact step_dominates q (stageP q) d hq0 hd hx a v hv i hi
      have hgt : ∀ q' ∈ qs, 17 < q' := fun q' h => lt_of_le_of_lt h17 (hsort.1 q' h)
      refine le_trans ?_ (le_trans (heavy_after T x y k qs (k + 1) a' _ _ _ _
        (conv (lawPt q (stageP q) d) v) (by omega) hgt hv') (le_max_right _ _))
      rw [hlen]
      have h4 := loss_sound a v hv t d 4 hd
      have hc4 := le_cdiv (loss a 4 t) d hd
      split_ifs
      · refine le_trans ?_ (add_le_add (Nat.cast_le.mpr (le_max_right _ _)) le_rfl)
        push_cast
        linarith
      · refine le_trans ?_ (add_le_add (Nat.cast_le.mpr (le_max_right _ _)) le_rfl)
        push_cast
        linarith

/-- After the stage `c ≥ 5`: `reg` grows by at least the exact cost. -/
theorem reg_after (T : List ℕ) (x y c : ℕ) (hxy : x ≤ y) (hy : 0 < y) :
    ∀ (qs : List ℕ) (k : ℕ) (a b : List ℕ) (before reg heavy : ℕ) (v w : ℕ → ℝ), c < k → 5 ≤ c →
    (∀ q ∈ qs, 2 ≤ q) → a.length = b.length →
    (∀ i < b.length, w i ≤ b.getD i 0) →
    (reg : ℝ) + regEx T a.length c ((x : ℝ) / y) qs k v w ≤
      (largeGo T x y qs k a b before reg heavy).2.2.2.1
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [regEx, largeGo]
  | q :: qs, k, a, b, before, reg, heavy, v, w, hck, hc5, hq, hab, hw => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    obtain ⟨hd, hx⟩ := stage_ok T k q hq0
    have hd' : 2 * stageP q - stageT T k (stageP q) = stageD T k q := rfl
    simp only [regEx, largeGo, force_eq, forceList_eq, hd',
      if_neg (show ¬ k < c by omega), if_neg (show k ≠ c by omega),
      if_neg (show ¬ k < 5 by omega), if_neg (show k ≠ 5 by omega)]
    set t := stageT T k (stageP q)
    set d := stageD T k q
    set b' := step b q (stageP q) d 2
    have hlen : b'.length = b.length := step_length _ _ _ _ _
    have hw' : ∀ i < b'.length, conv (lawPt q (stageP q) d) w i ≤ b'.getD i 0 := by
      intro i hi
      rw [hlen] at hi
      exact step_dominates q (stageP q) d hq0 hd hx b w hw i hi
    set inc := cdiv ((y - x) * loss b 1 t + x * loss b 5 t) (y * d)
    have h1 := loss_sound b w hw t d 1 hd
    have h5 := loss_sound b w hw t d 5 hd
    rw [← hab] at h1 h5
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hyR : (0 : ℝ) < y := by exact_mod_cast hy
    have hxyR : (x : ℝ) ≤ y := by exact_mod_cast hxy
    have hc := le_cdiv ((y - x) * loss b 1 t + x * loss b 5 t) (y * d) (Nat.mul_pos hy hd)
    have hinc : (1 - (x : ℝ) / y) * cst a.length t d 1 w + (x : ℝ) / y * cst a.length t d 5 w
        ≤ (inc : ℝ) := by
      refine le_trans ?_ hc
      push_cast [Nat.cast_sub hxy]
      have e : (((y : ℝ) - x) * loss b 1 t + x * loss b 5 t) / (y * d) =
          (1 - (x : ℝ) / y) * ((loss b 1 t : ℝ) / d) + (x : ℝ) / y * ((loss b 5 t : ℝ) / d) := by
        field_simp
      rw [e]
      have ha0 : 0 ≤ 1 - (x : ℝ) / y := by rw [sub_nonneg, div_le_one hyR]; exact hxyR
      have ha1 : 0 ≤ (x : ℝ) / y := by positivity
      have := mul_le_mul_of_nonneg_left h1 ha0
      have := mul_le_mul_of_nonneg_left h5 ha1
      linarith
    refine le_trans ?_ (reg_after T x y c hxy hy qs (k + 1) _ _ _ _ _
      (conv (lawPt q (stageP q) d) v) (conv (lawPt q (stageP q) d) w) (by omega) hc5 hqs
      (by rw [step_length, hlen]; exact hab) hw')
    rw [step_length]
    refine le_trans ?_ (add_le_add (Nat.cast_le.mpr (le_max_left _ _)) le_rfl)
    push_cast
    linarith

/-- **Soundness of `reg`.** For a centre at the stage `c ≥ 5` of the list with `p_c < 17`
(in the certificate: `c = 5`, `q = 11`, or `c = 6`, `q = 13`), the exact quantity is at most
`reg_out`. The masses `w` of `b` follow those of `a` except at the stage `5`. -/
theorem reg_sound (T : List ℕ) (x y c : ℕ) (hxy : x ≤ y) (hy : 0 < y) (hc5 : 5 ≤ c) :
    ∀ (qs : List ℕ) (k : ℕ) (a b : List ℕ) (before reg heavy : ℕ) (v w : ℕ → ℝ), k ≤ c →
    (∀ q ∈ qs, 2 ≤ q) → c < k + qs.length → qs.getD (c - k) 0 < 17 → a.length = b.length →
    (∀ i < a.length, v i ≤ a.getD i 0) → (∀ i < b.length, w i ≤ b.getD i 0) →
    (k ≤ 5 → ∀ i, w i = v i) →
    (before : ℝ) + regEx T a.length c ((x : ℝ) / y) qs k v w ≤
      (largeGo T x y qs k a b before reg heavy).2.2.2.1
  | [], k, _, _, _, _, _, _, _, hkc, _, hc, _, _, _, _, _ => by simp at hc; omega
  | q :: qs, k, a, b, before, reg, heavy, v, w, hkc, hq, hc, h17, hab, hv, hw, hvw => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    obtain ⟨hd, hx⟩ := stage_ok T k q hq0
    have hd' : 2 * stageP q - stageT T k (stageP q) = stageD T k q := rfl
    have hdR : (0 : ℝ) < stageD T k q := by exact_mod_cast hd
    rcases Nat.lt_or_ge k c with hlt | hge
    · simp only [regEx, largeGo, force_eq, forceList_eq, hd', if_pos hlt]
      set t := stageT T k (stageP q)
      set d := stageD T k q
      set a' := step a q (stageP q) d 2
      have hlen : a'.length = a.length := step_length _ _ _ _ _
      have hv' : ∀ i < a'.length, conv (lawPt q (stageP q) d) v i ≤ a'.getD i 0 := by
        intro i hi
        rw [hlen] at hi
        exact step_dominates q (stageP q) d hq0 hd hx a v hv i hi
      have hw5 : ∀ i < (if k = 5 then b else step b q (stageP q) d 2).length,
          (if k = 5 then w else conv (lawPt q (stageP q) d) w) i ≤
            (if k = 5 then b else step b q (stageP q) d 2).getD i 0 := by
        intro i hi
        split_ifs at hi ⊢
        · exact hw i hi
        · rw [step_length] at hi
          exact step_dominates q (stageP q) d hq0 hd hx b w hw i hi
      refine le_trans ?_ (reg_sound T x y c hxy hy hc5 qs (k + 1) a' _ _ _ _
        (conv (lawPt q (stageP q) d) v) (if k = 5 then w else conv (lawPt q (stageP q) d) w)
        (by omega) hqs (by simp at hc; omega)
        (by
          have e : c - k = (c - (k + 1)) + 1 := by omega
          rw [e, List.getD_cons_succ] at h17; exact h17)
        (by rw [hlen, hab]; split_ifs <;> simp [step_length]) hv' hw5
        (by
          intro hk i
          rw [if_neg (by omega)]
          unfold conv
          apply sum_congr rfl; intro j _; rw [hvw (by omega)]))
      rw [hlen]
      have h1 := loss_sound a v hv t d 1 hd
      have hc1 := le_cdiv (loss a 1 t) d hd
      push_cast
      linarith
    · have hkc' : k = c := le_antisymm hkc hge
      subst hkc'
      have hq17 : q < 17 := by simpa using h17
      simp only [regEx, largeGo, force_eq, forceList_eq, hd', lt_irrefl, if_false, if_true,
        if_neg (show ¬ k < 5 by omega), if_pos hq17]
      set t := stageT T k (stageP q)
      set d := stageD T k q
      set a' := step a q (stageP q) d 2
      have hlen : a'.length = a.length := step_length _ _ _ _ _
      have h4 := loss_sound a v hv t d 4 hd
      have hc4 := le_cdiv (loss a 4 t) d hd
      by_cases hk5 : k = 5
      · subst hk5
        simp only [if_true]
        refine le_trans ?_ (reg_after T x y 5 hxy hy qs 6 a' b _ _ _
          (conv (lawPt q (stageP q) d) v) w (by omega) (le_refl _) hqs
          (by rw [hlen, hab]) hw)
        rw [hlen]
        push_cast
        linarith
      · simp only [if_neg hk5]
        set b' := step b q (stageP q) d 2
        have hlenb : b'.length = b.length := step_length _ _ _ _ _
        have hw' : ∀ i < b'.length, conv (lawPt q (stageP q) d) w i ≤ b'.getD i 0 := by
          intro i hi
          rw [hlenb] at hi
          exact step_dominates q (stageP q) d hq0 hd hx b w hw i hi
        refine le_trans ?_ (reg_after T x y k hxy hy qs (k + 1) a' b' _ _ _
          (conv (lawPt q (stageP q) d) v) (conv (lawPt q (stageP q) d) w) (by omega) hc5 hqs
          (by rw [hlen, hlenb, hab]) hw')
        rw [hlen]
        refine le_trans ?_ (add_le_add (Nat.cast_le.mpr (le_max_right _ _)) le_rfl)
        push_cast
        linarith

theorem largeGo_append (T : List ℕ) (x y : ℕ) : ∀ (qs₁ qs₂ : List ℕ) (k : ℕ) (a b : List ℕ)
    (before reg heavy : ℕ),
    largeGo T x y (qs₁ ++ qs₂) k a b before reg heavy =
      let s := largeGo T x y qs₁ k a b before reg heavy
      largeGo T x y qs₂ (k + qs₁.length) s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  | [], _, _, _, _, _, _, _ => by simp [largeGo]
  | q :: qs, qs₂, k, a, b, before, reg, heavy => by
    have e : k + (q :: qs).length = k + 1 + qs.length := by simp; omega
    rw [e, List.cons_append]
    simp only [largeGo, force_eq, forceList_eq]
    exact largeGo_append T x y qs qs₂ (k + 1) _ _ _ _ _

/-- Chaining two chunks of `largeGo` given as explicit equations. -/
theorem largeGo_chain (T : List ℕ) (x y : ℕ) (qs₁ qs₂ : List ℕ) (k k' : ℕ)
    (hk : k + qs₁.length = k') (s₀ s₁ s₂ : LState)
    (h₁ : largeGo T x y qs₁ k s₀.1 s₀.2.1 s₀.2.2.1 s₀.2.2.2.1 s₀.2.2.2.2 = s₁)
    (h₂ : largeGo T x y qs₂ k' s₁.1 s₁.2.1 s₁.2.2.1 s₁.2.2.2.1 s₁.2.2.2.2 = s₂) :
    largeGo T x y (qs₁ ++ qs₂) k s₀.1 s₀.2.1 s₀.2.2.1 s₀.2.2.2.1 s₀.2.2.2.2 = s₂ := by
  rw [largeGo_append, h₁, hk, h₂]

theorem multGo_append (rows : List MRow) (skip T : List ℕ) :
    ∀ (qs₁ qs₂ : List ℕ) (k : ℕ) (a : List ℕ) (tot : ℕ),
      multGo rows skip T (qs₁ ++ qs₂) k a tot =
        multGo rows skip T qs₂ (k + qs₁.length) (multGo rows skip T qs₁ k a tot).1
          (multGo rows skip T qs₁ k a tot).2
  | [], _, _, _, _ => by simp [multGo]
  | q :: qs, qs₂, k, a, tot => by
    have e : k + (q :: qs).length = k + 1 + qs.length := by simp; omega
    rw [e, List.cons_append]
    by_cases hs : q ∈ skip
    · simp only [multGo, if_pos hs]
      exact multGo_append rows skip T qs qs₂ (k + 1) a tot
    · simp only [multGo, if_neg hs, force_eq, forceList_eq]
      exact multGo_append rows skip T qs qs₂ (k + 1) _ _

/-- Chaining two chunks of `multGo` given as explicit equations. -/
theorem multGo_chain (rows : List MRow) (skip T : List ℕ) (qs₁ qs₂ : List ℕ) (k k' : ℕ)
    (hk : k + qs₁.length = k') (s₀ s₁ s₂ : List ℕ × ℕ)
    (h₁ : multGo rows skip T qs₁ k s₀.1 s₀.2 = s₁)
    (h₂ : multGo rows skip T qs₂ k' s₁.1 s₁.2 = s₂) :
    multGo rows skip T (qs₁ ++ qs₂) k s₀.1 s₀.2 = s₂ := by
  rw [multGo_append, h₁, hk, h₂]

/-! ### Scaling and the runs from `initial` -/

theorem cst_smul (L t d h : ℕ) (v : ℕ → ℝ) (c : ℝ) :
    cst L t d h (fun i => c * v i) = c * cst L t d h v := by
  unfold cst; rw [mul_sum]; apply sum_congr rfl; intro i _; ring

theorem shiftN_smul (c : ℝ) : ∀ (e : ℕ) (v : ℕ → ℝ),
    shiftN e (fun i => c * v i) = fun i => c * shiftN e v i
  | 0, _ => rfl
  | e + 1, v => by
    funext j
    simp only [shiftN]
    rw [shiftN_smul c e v]
    exact conv_smul _ _ _ _

theorem conv_smul' (p v : ℕ → ℝ) (c : ℝ) :
    conv p (fun i => c * v i) = fun j => c * conv p v j := by
  funext j; exact conv_smul _ _ _ _

theorem mrowsEx_smul (rows : List MRow) (L t d : ℕ) (v : ℕ → ℝ) (c : ℝ) :
    mrowsEx rows L t d (fun i => c * v i) = c * mrowsEx rows L t d v := by
  unfold mrowsEx
  induction rows with
  | nil => simp
  | cons ρ ρs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, shiftN_smul, cst_smul]
    ring

theorem multEx_smul (rows : List MRow) (skip T : List ℕ) (L : ℕ) (c : ℝ) :
    ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ),
      multEx rows skip T L qs k (fun i => c * v i) = c * multEx rows skip T L qs k v
  | [], _, _ => by simp [multEx]
  | q :: qs, k, v => by
    simp only [multEx]
    split_ifs
    · exact multEx_smul rows skip T L c qs (k + 1) v
    · rw [mrowsEx_smul, mul_add, conv_smul', multEx_smul rows skip T L c qs (k + 1)]

theorem heavyEx_smul (T : List ℕ) (L cc : ℕ) (c : ℝ) :
    ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ),
      heavyEx T L cc qs k (fun i => c * v i) = c * heavyEx T L cc qs k v
  | [], _, _ => by simp [heavyEx]
  | q :: qs, k, v => by
    simp only [heavyEx]
    simp only [conv_smul']
    rw [heavyEx_smul T L cc c qs (k + 1)]
    split_ifs <;> simp only [cst_smul] <;> ring

theorem regEx_smul (T : List ℕ) (L cc : ℕ) (α c : ℝ) :
    ∀ (qs : List ℕ) (k : ℕ) (v w : ℕ → ℝ),
      regEx T L cc α qs k (fun i => c * v i) (fun i => c * w i) = c * regEx T L cc α qs k v w
  | [], _, _, _ => by simp [regEx]
  | q :: qs, k, v, w => by
    simp only [regEx]
    have e : (if k = 5 then (fun i => c * w i) else
        conv (lawPt q (stageP q) (stageD T k q)) (fun i => c * w i)) =
        fun i => c * (if k = 5 then w else conv (lawPt q (stageP q) (stageD T k q)) w) i := by
      split_ifs
      · rfl
      · exact conv_smul' _ _ _
    rw [e]
    simp only [conv_smul']
    rw [regEx_smul T L cc α c qs (k + 1)]
    split_ifs <;> simp only [cst_smul] <;> ring

theorem initial_dom (W L : ℕ) :
    ∀ i < (initial W L).length, (W : ℝ) * delta0 i ≤ (initial W L).getD i 0 := by
  intro i _
  cases i with
  | zero => simp [initial, delta0]
  | succ i =>
    simp only [delta0, if_neg (Nat.succ_ne_zero i), mul_zero]
    exact Nat.cast_nonneg _

/-- **`multiple()` from `initial`.** `W` times the exact truncated stage cost (from `J' = 0`) is at
most the program's `tot` (started from `0`). -/
theorem mult_initial (rows : List MRow) (skip T : List ℕ) (hrows : ∀ ρ ∈ rows, ρ.e ≤ 2)
    (W L : ℕ) (hL : 1 ≤ L) (qs : List ℕ) (k : ℕ) (hq : ∀ q ∈ qs, 2 ≤ q) :
    (W : ℝ) * multEx rows skip T L qs k delta0 ≤
      ((multGo rows skip T qs k (initial W L) 0).2 : ℝ) := by
  have h := multGo_sound rows skip T hrows qs k (initial W L) 0 _ hq (initial_dom W L)
  rw [initial_length W L hL, multEx_smul] at h
  simpa using h

/-- **`large()`, centres `p ≥ 17` and beyond the list, from `initial`.** -/
theorem heavy_initial (T : List ℕ) (x y c W L : ℕ) (hL : 1 ≤ L) (qs : List ℕ) (k : ℕ)
    (hkc : k ≤ c) (hq : ∀ q ∈ qs, 2 ≤ q) (hsort : qs.Pairwise (· < ·))
    (hc : k + qs.length ≤ c ∨ 17 ≤ qs.getD (c - k) 0) :
    (W : ℝ) * heavyEx T L c qs k delta0 ≤
      max ((largeGo T x y qs k (initial W L) (initial W L) 0 0 0).2.2.1 : ℝ)
        ((largeGo T x y qs k (initial W L) (initial W L) 0 0 0).2.2.2.2 : ℝ) := by
  have h := heavy_sound T x y c qs k (initial W L) (initial W L) 0 0 0 _ hkc hq hsort hc
    (initial_dom W L)
  rw [initial_length W L hL, heavyEx_smul] at h
  simpa using h

/-- **`large()`, centres `11` and `13`, from `initial`.** -/
theorem reg_initial (T : List ℕ) (x y c W L : ℕ) (hxy : x ≤ y) (hy : 0 < y) (hc5 : 5 ≤ c)
    (hL : 1 ≤ L) (qs : List ℕ) (k : ℕ) (hkc : k ≤ c) (hq : ∀ q ∈ qs, 2 ≤ q)
    (hcl : c < k + qs.length) (h17 : qs.getD (c - k) 0 < 17) :
    (W : ℝ) * regEx T L c ((x : ℝ) / y) qs k delta0 delta0 ≤
      ((largeGo T x y qs k (initial W L) (initial W L) 0 0 0).2.2.2.1 : ℝ) := by
  have h := reg_sound T x y c hxy hy hc5 qs k (initial W L) (initial W L) 0 0 0 _ _ hkc hq hcl
    h17 rfl (initial_dom W L) (initial_dom W L) (fun _ _ => rfl)
  rw [initial_length W L hL, regEx_smul] at h
  simpa using h

end Mixed

end NDCS
