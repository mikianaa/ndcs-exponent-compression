/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 8: the grid certificate program (finite part, uncapped core)

This file writes the function `grid` of `verification/experiments/verify_general.py` as a computable
`ℕ`-valued Lean program, restricted to its *core* (the accumulation of `base`), and proves that it is
an upper bound for the exact stage costs. Caps (the `prices`/`extra` term) and the tails beyond
`N = 2500` (the `after` term) are not treated here; hooks are left for them (see below).

## Stage parameters (`stage(k, s)` of `verify_general.py`)

* `stageP q = q - [q ≥ 17]` (the boundary `B = 17`);
* `staticT k P` is `static(k, P)`;
* `stageT T k P = min P (T[k-3] if k - 3 < len T else static(k, P))`, where `T` is one of the
  schedules `SCHEDULE[s]` (`schedNs`, `schedStar`, `sched5f`, `sched7f`, `schedAb`, `schedC`,
  `schedPlain`);
* `stageD T k q = 2P - t`.

## Rows (`tables(rs, weights, caps)`)

A row is a triple `(w, h, r)`: weight `w`, initial count `h`, restored amount `r` (`r = 0` when no
cap applies). `tables` is a direct transcription of the Python function (the list `restore` is only
kept through its sum `r`); `tables_7n` checks it on case `7n`. The normalisation is `norm = ∏ rs`.

## The program

`gridGo rows skip T qs k u base` runs over the list `qs` of primes, the first being the stage `k`
(`k = 3`, `q = 5` in the certificate). At a stage with `q ∈ skip` nothing happens (also `u` is not
updated: the skipped prime contributes no `Y`). Otherwise, with `(P, t, d)` as above, it adds
`∑_rows ⌈w · ∑_j u_j (2h 2^j - t - 2r)₊ / d⌉` to `base` and replaces `u` by
`CertStep.step u q P d 2`. This is exactly the loop of `grid` without the `inc`/`prices` lines.
All intermediate values are forced (`CertStep.force`), and the new list is rebuilt strictly
(`strictList`), so that the kernel never recomputes a stage.

## The exact quantity and soundness

`exactGo rows skip T L qs k v` is the exact (real) analogue: `v` are exact masses of `J'`; at a
non-skipped stage it adds `∑_rows w ∑_{j < L} v_j · rowPhi t d r h j`, with
`rowPhi t d r h j = (2h 2^j - t - 2r)₊ / d`, and then replaces `v` by the exact convolution
`CertStep.conv (lawPt q P d) v`. Starting from the point mass `δ₀`, the masses at stage `k` are
the iterated convolution of the laws `lawPt q P d` (`Pr(Y ≥ 1) = 2P/(qd)`, then the geometric tail of
ratio `q^{-2}`, or the binary law when `q = P`) over the previous non-skipped stages, i.e. the law of
`J' = ∑ Y` for independent `Y`'s (`NDCS/CertStep.lean`, `NDCS/Dyadic.lean`). Hence

`exactGo rows skip T L qs 3 δ₀ = ∑_{stages k} ∑_rows w · E[rowPhi(J'_k) ; J'_k < L]`.

With `r = 0` and `d = 2P - t`, `rowPhi t d 0 h j = phi P t (h 2^j)` is the cost `φ_q(h 2^{J'})` of
`NDCS/Stage.lean` (`rowPhi_zero`).

* `gridGo_sound`: if `v_j ≤ u_j` for `j < L = length u`, then `base + exactGo … L … v ≤ output`.
* `grid_sound`: from `initial = [W, 0, …, 0]` (length `L`),
  `W · exactGo rows skip T L qs k δ₀ ≤ (gridProgram …).2`; dividing by `W` and by `norm`:
  `grid_sound_norm`: `(core + exactGo … δ₀) / norm ≤ ⌈base / norm⌉ / W`, i.e. `core / norm` plus the
  `E_rows` average (row weights `w / norm`, which add up to `1` for `tables`) of the truncated sum of
  stage costs is at most the program's value `ceil(base, norm) / W` (before `extra`, `after`, `EPS`).

**Truncation.** Only the mass at `J' < L` is claimed. For any `M ≥ L`,
`exactGo M = exactGo L + tailGo L M` (`exactGo_split`), where `tailGo L M` is the same sum over
`L ≤ j < M`. The paper bounds that part separately (by `8^{J'} / 4^L`, the `96 J m_3 < ε 4^L` check of
`tail`); that estimate is not part of this file. Downstream, the stage cost is
`E[rowPhi(J')] = lim_M exactGo M = exactGo L + lim_M tailGo L M`.

**Hooks.** Rows carry `r`, so the costs `(v - 2r)₊` of a capped grid are already covered by
`gridGo_sound` (they are the uncapped part of `grid`); the priced part `min(v, 2r)` and the selection
of the `c` largest prices, and the tails `after`, have to be added by the files that treat caps
(Section 5) and the continuation (Section 8, `kernel`/`tail`).

## Kernel evaluation

`grid7n_100` runs case `7n` (`plain` schedule, rows `tables [3] [4] [none]`, skip `{5, 7}`) over the
stages `k = 3, …, 102` and is checked by `decide +kernel` against the value printed by the Python code
(same loop, `N = 102`). `grid7n_100_exact` turns this into the bound on the exact costs. Measured
with `set_option profiler true`: the kernel check of `grid7n_100_base` takes about `5.1 s`, i.e. about
`51 ms` per stage with `L = 45` and two rows. The full case `7n` value up to `N = 2500`
(`2146576442385492684654765656433414824554440`) is not checked here; it should be split into chunks
of stages, each chunk stated as an equation between explicit lists (`gridGo … u_i base_i = (u_{i+1},
base_{i+1})`) so that the kernel does not hold the whole run in one term.
-/
import NDCS.CertStep
import NDCS.Stage

namespace NDCS

namespace GridCert

open Finset CertStep

/-! ### Stage parameters -/

/-- The boundary `B = 17`: `P = q - 1` for `q ≥ 17`, `P = q` below. -/
def stageP (q : ℕ) : ℕ := if 17 ≤ q then q - 1 else q

/-- `static(k, P)` of `verify_general.py`. -/
def staticT (k P : ℕ) : ℕ :=
  if k ≤ 4 then 2
  else if 5 ≤ k ∧ k ≤ 8 then min 8 P
  else if 9 ≤ k ∧ k ≤ 12 then min 16 P
  else if 13 ≤ k ∧ k ≤ 20 then min 32 P
  else if 21 ≤ k ∧ k ≤ 33 then min 64 P
  else if 34 ≤ k ∧ k ≤ 56 then min 128 P
  else if 57 ≤ k ∧ k ≤ 96 then min 256 P
  else if 98 ≤ k ∧ k ≤ 166 then min 512 P
  else if 173 ≤ k ∧ k ≤ 292 then min 1024 P
  else if 310 ≤ k ∧ k ≤ 500 then min 2048 P
  else P

/-- `t` at stage `k` with schedule `T`: `min(P, T[k-3] if k-3 < len(T) else static(k, P))`. -/
def stageT (T : List ℕ) (k P : ℕ) : ℕ :=
  min P (if k - 3 < T.length then T.getD (k - 3) 0 else staticT k P)

/-- `d = 2P - t`. -/
def stageD (T : List ℕ) (k q : ℕ) : ℕ := 2 * stageP q - stageT T k (stageP q)

/-! The schedules `SCHEDULE` of `verify_general.py`. -/

def schedNs : List ℕ := [2, 2, 4, 4, 4, 6, 8, 10, 12, 14, 18, 22]
def schedStar : List ℕ := [2, 2, 4, 8, 10, 10, 12, 12, 16, 16]
def sched5f : List ℕ :=
  [2, 2, 4, 4, 10, 8, 12, 12, 13, 13, 16] ++ List.replicate 8 32 ++ List.replicate 2 33 ++
    List.replicate 13 72
def sched7f : List ℕ :=
  [2, 2, 4, 8, 10, 8, 12, 12, 13, 16, 16, 16] ++ List.replicate 7 32 ++ List.replicate 2 33 ++
    List.replicate 13 72
def schedAb : List ℕ :=
  [2, 4, 6, 6, 8, 8, 12, 14, 14, 15, 20, 20, 21, 30, 38, 38, 38, 38, 39, 44, 44, 44, 62, 62, 63] ++
    List.replicate 7 86
def schedC : List ℕ :=
  [2, 2, 6, 4, 8, 10, 12, 12, 13, 20, 20, 20, 32, 32, 32, 32, 33, 33, 44, 44, 44, 64] ++
    List.replicate 8 72
def schedPlain : List ℕ := []

theorem stageP_pos (q : ℕ) (hq : 2 ≤ q) : 1 ≤ stageP q := by
  unfold stageP; split_ifs <;> omega

theorem stageT_le (T : List ℕ) (k P : ℕ) : stageT T k P ≤ P := min_le_left _ _

/-- The hypotheses of `CertStep.step_dominates` hold at every stage. -/
theorem stage_ok (T : List ℕ) (k q : ℕ) (hq : 2 ≤ q) :
    0 < stageD T k q ∧ 2 * stageP q ≤ q * stageD T k q := by
  have h1 := stageP_pos q hq
  have h2 := stageT_le T k (stageP q)
  have hd : stageP q ≤ stageD T k q := by unfold stageD; omega
  refine ⟨by omega, ?_⟩
  calc 2 * stageP q ≤ 2 * stageD T k q := Nat.mul_le_mul_left _ hd
    _ ≤ q * stageD T k q := Nat.mul_le_mul_right _ hq

/-! ### Rows -/

/-- A row of `tables`: weight `w`, initial count `h`, restored amount `r` (sum of `restore`). -/
structure Row where
  w : ℕ
  h : ℕ
  r : ℕ
  deriving DecidableEq, Repr

/-- `tables(rs, weights, caps)` of `verify_general.py`. The row with activity bits `active` has
`w = ∏_{i inactive} (rs_i - 1)`, tags `weights_{i-1}` for the nonempty `i ⊆ active` (as bit sets),
`h = 1 + ∑ tags` and `r = ∑` of the tags whose cap is not `none`. -/
def tables (rs weights : List ℕ) (caps : List (Option ℕ)) : List Row :=
  (List.range (2 ^ rs.length)).map fun active =>
    let w := ((List.range rs.length).map fun i =>
      if active.testBit i then 1 else rs.getD i 0 - 1).prod
    let tags := (List.range weights.length).map fun i =>
      if (i + 1) &&& active = i + 1 then weights.getD i 0 else 0
    let r := ((List.range (min weights.length caps.length)).map fun i =>
      if (caps.getD i none).isSome then tags.getD i 0 else 0).sum
    ⟨w, 1 + tags.sum, r⟩

/-- The normalisation `prod(rs)`. -/
def norm (rs : List ℕ) : ℕ := rs.prod

theorem tables_7n : tables [3] [4] [none] = [⟨2, 1, 0⟩, ⟨1, 5, 0⟩] := by decide

/-! ### The program -/

/-- `∑_i l_i (v 2^i - t - 2r)` (truncated subtraction, i.e. `max(0, ·)`), with accumulator. -/
def rowA (t r : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | z :: zs, v, acc =>
    force (acc + z * (v - t - 2 * r)) fun acc' => force (2 * v) fun v' => rowA t r zs v' acc'

/-- `base += ∑_rows ⌈w · a / d⌉`, `a = ∑_j u_j (2h 2^j - t - 2r)₊`. -/
def rowsCost (u : List ℕ) (t d : ℕ) : List Row → ℕ → ℕ
  | [], acc => acc
  | ρ :: ρs, acc =>
    force (acc + cdiv (ρ.w * rowA t ρ.r u (2 * ρ.h) 0) d) fun acc' => rowsCost u t d ρs acc'

/-- Rebuilds a list with every element evaluated (reversing). -/
def revForce : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | a :: as, acc => force a fun a' => revForce as (a' :: acc)

/-- The list rebuilt strictly. -/
def strictList (l : List ℕ) : List ℕ := revForce (revForce l []) []

/-- **The grid program (uncapped core).** Returns the final masses and the accumulated `base`. -/
def gridGo (rows : List Row) (skip T : List ℕ) : List ℕ → ℕ → List ℕ → ℕ → List ℕ × ℕ
  | [], _, u, base => (u, base)
  | q :: qs, k, u, base =>
    if q ∈ skip then gridGo rows skip T qs (k + 1) u base else
    force (stageP q) fun P =>
    force (stageT T k P) fun t =>
    force (2 * P - t) fun d =>
    force (rowsCost u t d rows base) fun base' =>
    gridGo rows skip T qs (k + 1) (strictList (step u q P d 2)) base'

/-- `initial()`: `[W, 0, …, 0]` of length `L`. -/
def initial (W L : ℕ) : List ℕ := W :: List.replicate (L - 1) 0

/-- The program from `initial` with core value `core · W` (`base = core*W` in Python), started at
stage `k` (`k = 3` in the certificate). -/
def gridProgram (rows : List Row) (skip T : List ℕ) (core W L : ℕ) (qs : List ℕ) (k : ℕ) :
    List ℕ × ℕ :=
  gridGo rows skip T qs k (initial W L) (core * W)

/-! ### The exact quantity -/

/-- `rowPhi t d r h j = (2h 2^j - t - 2r)₊ / d`. -/
noncomputable def rowPhi (t d r h j : ℕ) : ℝ :=
  pos (2 * (h : ℝ) * 2 ^ j - t - 2 * r) / d

theorem rowPhi_nonneg (t d r h j : ℕ) : 0 ≤ rowPhi t d r h j :=
  div_nonneg (pos_nonneg _) (Nat.cast_nonneg _)

/-- With `r = 0` and `d = 2P - t` the row cost is the stage cost `φ_q(h 2^j)` of `NDCS.Stage`. -/
theorem rowPhi_zero (t P h j : ℕ) (ht : t ≤ 2 * P) :
    rowPhi t (2 * P - t) 0 h j = phi P t (h * 2 ^ j) := by
  unfold rowPhi phi
  push_cast [Nat.cast_sub ht]
  congr 1
  ring_nf

/-- The rows' exact cost at one stage, on the indices `j ∈ s`. -/
noncomputable def rowsExactOn (rows : List Row) (t d : ℕ) (s : Finset ℕ) (v : ℕ → ℝ) : ℝ :=
  (rows.map fun ρ => (ρ.w : ℝ) * ∑ j ∈ s, v j * rowPhi t d ρ.r ρ.h j).sum

/-- The exact analogue of `gridGo` on the indices in `s` (`s = range L`: truncation at `L`). -/
noncomputable def exactOn (rows : List Row) (skip T : List ℕ) (s : Finset ℕ) :
    List ℕ → ℕ → (ℕ → ℝ) → ℝ
  | [], _, _ => 0
  | q :: qs, k, v =>
    if q ∈ skip then exactOn rows skip T s qs (k + 1) v else
    rowsExactOn rows (stageT T k (stageP q)) (stageD T k q) s v +
      exactOn rows skip T s qs (k + 1) (conv (lawPt q (stageP q) (stageD T k q)) v)

/-- The exact sum of stage costs truncated at `J' < L`. -/
noncomputable def exactGo (rows : List Row) (skip T : List ℕ) (L : ℕ) : List ℕ → ℕ → (ℕ → ℝ) → ℝ :=
  exactOn rows skip T (range L)

/-- The truncated part `L ≤ J' < M`, not claimed by the program. -/
noncomputable def tailGo (rows : List Row) (skip T : List ℕ) (L M : ℕ) : List ℕ → ℕ → (ℕ → ℝ) → ℝ :=
  exactOn rows skip T (Ico L M)

/-- The point mass at `0`: the law of the empty sum `J' = 0`. -/
noncomputable def delta0 (j : ℕ) : ℝ := if j = 0 then 1 else 0

theorem rowsExactOn_union (rows : List Row) (t d : ℕ) (s s' : Finset ℕ) (h : Disjoint s s')
    (v : ℕ → ℝ) :
    rowsExactOn rows t d (s ∪ s') v = rowsExactOn rows t d s v + rowsExactOn rows t d s' v := by
  unfold rowsExactOn
  induction rows with
  | nil => simp
  | cons ρ ρs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, sum_union h]
    ring

theorem exactOn_union (rows : List Row) (skip T : List ℕ) (s s' : Finset ℕ) (h : Disjoint s s') :
    ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ),
      exactOn rows skip T (s ∪ s') qs k v =
        exactOn rows skip T s qs k v + exactOn rows skip T s' qs k v
  | [], _, _ => by simp [exactOn]
  | q :: qs, k, v => by
    simp only [exactOn]
    split_ifs
    · exact exactOn_union rows skip T s s' h qs (k + 1) v
    · rw [rowsExactOn_union _ _ _ _ _ h, exactOn_union rows skip T s s' h qs (k + 1)]
      ring

/-- **Truncation, made explicit.** For `L ≤ M`, the exact sum on `J' < M` is the truncated sum on
`J' < L` (bounded by the program) plus the part `L ≤ J' < M`. -/
theorem exactGo_split (rows : List Row) (skip T : List ℕ) (L M : ℕ) (hLM : L ≤ M)
    (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ) :
    exactGo rows skip T M qs k v = exactGo rows skip T L qs k v + tailGo rows skip T L M qs k v := by
  unfold exactGo tailGo
  rw [← exactOn_union _ _ _ _ _ (disjoint_left.mpr fun a ha hb => by
    simp only [mem_range] at ha; simp only [mem_Ico] at hb; omega)]
  congr 1
  ext j; simp only [mem_range, mem_union, mem_Ico]; omega

/-! ### Linearity in the initial masses -/

theorem conv_smul (p v : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    conv p (fun i => c * v i) j = c * conv p v j := by
  unfold conv; rw [mul_sum]; apply sum_congr rfl; intro i _; ring

theorem rowsExactOn_smul (rows : List Row) (t d : ℕ) (s : Finset ℕ) (v : ℕ → ℝ) (c : ℝ) :
    rowsExactOn rows t d s (fun i => c * v i) = c * rowsExactOn rows t d s v := by
  unfold rowsExactOn
  induction rows with
  | nil => simp
  | cons ρ ρs ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]
    congr 1
    rw [mul_sum, mul_sum, mul_sum]; apply sum_congr rfl; intro i _; ring

theorem exactOn_smul (rows : List Row) (skip T : List ℕ) (s : Finset ℕ) (c : ℝ) :
    ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ),
      exactOn rows skip T s qs k (fun i => c * v i) = c * exactOn rows skip T s qs k v
  | [], _, _ => by simp [exactOn]
  | q :: qs, k, v => by
    simp only [exactOn]
    split_ifs
    · exact exactOn_smul rows skip T s c qs (k + 1) v
    · rw [rowsExactOn_smul, mul_add]
      congr 1
      have : conv (lawPt q (stageP q) (stageD T k q)) (fun i => c * v i) =
          fun j => c * conv (lawPt q (stageP q) (stageD T k q)) v j := by
        funext j; exact conv_smul _ _ _ _
      rw [this, exactOn_smul rows skip T s c qs (k + 1)]

/-! ### Soundness of the pieces -/

theorem rowA_eq (t r : ℕ) : ∀ (l : List ℕ) (v acc : ℕ),
    rowA t r l v acc = acc + ∑ i ∈ range l.length, l.getD i 0 * (v * 2 ^ i - t - 2 * r)
  | [], _, _ => by simp [rowA]
  | z :: zs, v, acc => by
    simp only [rowA, force_eq, rowA_eq t r zs, List.length_cons, sum_range_succ',
      List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    have : ∀ i ∈ range zs.length, zs.getD i 0 * (2 * v * 2 ^ i - t - 2 * r) =
        zs.getD i 0 * (v * 2 ^ (i + 1) - t - 2 * r) := by
      intro i _; rw [pow_succ]; ring_nf
    rw [sum_congr rfl this]; ring

theorem natSub_cast (a t r : ℕ) : (((a - t - 2 * r : ℕ)) : ℝ) = pos ((a : ℝ) - t - 2 * r) := by
  unfold pos
  rcases le_total (t + 2 * r) a with h | h
  · rw [show a - t - 2 * r = a - (t + 2 * r) by omega, Nat.cast_sub h, max_eq_left (by
      have : ((t + 2 * r : ℕ) : ℝ) ≤ a := by exact_mod_cast h
      push_cast at this; linarith)]
    push_cast; ring
  · rw [show a - t - 2 * r = 0 by omega, max_eq_right (by
      have : (a : ℝ) ≤ ((t + 2 * r : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith)]
    simp

/-- One row: the exact truncated cost is below `⌈w a / d⌉`. -/
theorem row_sound (u : List ℕ) (v : ℕ → ℝ) (hv : ∀ i < u.length, v i ≤ u.getD i 0)
    (t d : ℕ) (hd : 0 < d) (ρ : Row) :
    (ρ.w : ℝ) * ∑ j ∈ range u.length, v j * rowPhi t d ρ.r ρ.h j ≤
      (cdiv (ρ.w * rowA t ρ.r u (2 * ρ.h) 0) d : ℕ) := by
  refine le_trans ?_ (le_cdiv _ _ hd)
  rw [rowA_eq, zero_add]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  push_cast
  rw [mul_sum, mul_sum, sum_div]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  rw [natSub_cast]
  unfold rowPhi
  have e : ((2 * ρ.h * 2 ^ j : ℕ) : ℝ) = 2 * (ρ.h : ℝ) * 2 ^ j := by push_cast; ring
  rw [e]
  have hp := pos_nonneg (2 * (ρ.h : ℝ) * 2 ^ j - t - 2 * ρ.r)
  have hw : (0 : ℝ) ≤ ρ.w := Nat.cast_nonneg _
  have hvj := hv j hj'
  generalize pos (2 * (ρ.h : ℝ) * 2 ^ j - t - 2 * ρ.r) = X at hp ⊢
  rw [show (ρ.w : ℝ) * (v j * (X / d)) = (ρ.w * (v j * X)) / d by ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvj hp) hw) hdR.le

theorem rowsCost_sound (u : List ℕ) (v : ℕ → ℝ) (hv : ∀ i < u.length, v i ≤ u.getD i 0)
    (t d : ℕ) (hd : 0 < d) : ∀ (rows : List Row) (acc : ℕ),
    (acc : ℝ) + rowsExactOn rows t d (range u.length) v ≤ (rowsCost u t d rows acc : ℝ)
  | [], acc => by simp [rowsExactOn, rowsCost]
  | ρ :: ρs, acc => by
    simp only [rowsCost, force_eq]
    refine le_trans ?_ (rowsCost_sound u v hv t d hd ρs _)
    have := row_sound u v hv t d hd ρ
    simp only [rowsExactOn, List.map_cons, List.sum_cons] at this ⊢
    push_cast
    linarith

theorem revForce_eq : ∀ (l acc : List ℕ), revForce l acc = l.reverse ++ acc
  | [], acc => by simp [revForce]
  | a :: as, acc => by simp [revForce, force_eq, revForce_eq as]

theorem strictList_eq (l : List ℕ) : strictList l = l := by
  simp [strictList, revForce_eq]

/-- **Soundness of the grid program.** If the exact masses `v` are dominated by the list `u` at
every index below its length `L`, then `base` plus the exact truncated sum of the stage costs is at
most the program's output. -/
theorem gridGo_sound (rows : List Row) (skip T : List ℕ) :
    ∀ (qs : List ℕ) (k : ℕ) (u : List ℕ) (base : ℕ) (v : ℕ → ℝ), (∀ q ∈ qs, 2 ≤ q) →
      (∀ i < u.length, v i ≤ u.getD i 0) →
      (base : ℝ) + exactGo rows skip T u.length qs k v ≤ ((gridGo rows skip T qs k u base).2 : ℝ)
  | [], _, _, _, _, _, _ => by simp [exactGo, exactOn, gridGo]
  | q :: qs, k, u, base, v, hq, hv => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    unfold exactGo
    simp only [exactOn, gridGo, force_eq]
    split_ifs with hs
    · exact gridGo_sound rows skip T qs (k + 1) u base v hqs hv
    · obtain ⟨hd, hx⟩ := stage_ok T k q hq0
      have hd' : 2 * stageP q - stageT T k (stageP q) = stageD T k q := rfl
      rw [hd']
      set d := stageD T k q
      set u' := strictList (step u q (stageP q) d 2)
      have hlen : u'.length = u.length := by simp [u', strictList_eq, step_length]
      have hv' : ∀ i < u'.length, conv (lawPt q (stageP q) d) v i ≤ u'.getD i 0 := by
        intro i hi
        rw [hlen] at hi
        have := step_dominates q (stageP q) d hq0 hd hx u v hv i hi
        simpa [u', strictList_eq] using this
      have ih := gridGo_sound rows skip T qs (k + 1) u'
        (rowsCost u (stageT T k (stageP q)) d rows base) _ hqs hv'
      have hc := rowsCost_sound u v hv (stageT T k (stageP q)) d hd rows base
      unfold exactGo at ih
      rw [hlen] at ih
      linarith

theorem initial_length (W L : ℕ) (hL : 1 ≤ L) : (initial W L).length = L := by
  simp [initial]; omega

/-- **Soundness from `initial`.** `W` times the exact truncated sum of stage costs, started from
`J' = 0`, plus `core · W` is at most the base value of the program. -/
theorem grid_sound (rows : List Row) (skip T : List ℕ) (core W L : ℕ) (hL : 1 ≤ L)
    (qs : List ℕ) (k : ℕ) (hq : ∀ q ∈ qs, 2 ≤ q) :
    (core * W : ℝ) + W * exactGo rows skip T L qs k delta0 ≤
      ((gridProgram rows skip T core W L qs k).2 : ℝ) := by
  have h := gridGo_sound rows skip T qs k (initial W L) (core * W) (fun j => (W : ℝ) * delta0 j) hq
    (by
      intro i hi
      cases i with
      | zero => simp [initial, delta0]
      | succ i =>
        simp only [delta0, if_neg (Nat.succ_ne_zero i), mul_zero]
        exact Nat.cast_nonneg _)
  rw [initial_length W L hL] at h
  unfold exactGo at h ⊢
  rw [exactOn_smul] at h
  push_cast at h
  exact h

/-- **Normalised soundness.** With `norm = ∏ rs > 0` and `W > 0`, the `E_rows` average of the exact
truncated stage costs (row weights `w / norm`), plus `core`, is at most `⌈base / norm⌉ / W`. -/
theorem grid_sound_norm (rows : List Row) (skip T : List ℕ) (core W L nrm : ℕ) (hL : 1 ≤ L)
    (hW : 0 < W) (hn : 0 < nrm) (qs : List ℕ) (k : ℕ) (hq : ∀ q ∈ qs, 2 ≤ q) :
    ((core : ℝ) + exactGo rows skip T L qs k delta0) / nrm ≤
      (cdiv (gridProgram rows skip T core W L qs k).2 nrm : ℝ) / W := by
  have h := grid_sound rows skip T core W L hL qs k hq
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hnR : (0 : ℝ) < nrm := by exact_mod_cast hn
  have h2 := le_cdiv (gridProgram rows skip T core W L qs k).2 nrm hn
  rw [le_div_iff₀ hWR, div_mul_eq_mul_div, div_le_iff₀ hnR]
  have h3 : ((gridProgram rows skip T core W L qs k).2 : ℝ) ≤
      (cdiv (gridProgram rows skip T core W L qs k).2 nrm : ℝ) * nrm := by
    rwa [div_le_iff₀ hnR] at h2
  nlinarith

/-! ### Kernel evaluation: case `7n`, stages `3 ≤ k ≤ 102` -/

/-- The primes `p_3, …, p_102`. -/
def primes100 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
    103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
    199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
    313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431,
    433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557]

theorem primes100_ge_two : ∀ q ∈ primes100, 2 ≤ q := by decide

/-- Case `7n` over the first `100` stages: `W = 10^42`, `L = 45`, `core = 0`. -/
def grid7n_100 : List ℕ × ℕ :=
  gridProgram (tables [3] [4] [none]) [5, 7] schedPlain 0 (10 ^ 42) 45 primes100 3

theorem grid7n_100_base : grid7n_100.2 = 1964219692860103597035134323373812800324913 := by
  decide +kernel

/-- The demonstration, as a statement about the exact costs: for case `7n` over the stages
`3 ≤ k ≤ 102`, the sum of the exact stage costs (truncated at `J' < 45`) is at most
`base / 10^42 ≈ 1.9642`. -/
theorem grid7n_100_exact :
    (10 ^ 42 : ℝ) * exactGo (tables [3] [4] [none]) [5, 7] schedPlain 45 primes100 3 delta0 ≤
      1964219692860103597035134323373812800324913 := by
  have h := grid_sound (tables [3] [4] [none]) [5, 7] schedPlain 0 (10 ^ 42) 45 (by norm_num)
    primes100 3 primes100_ge_two
  have e : (gridProgram (tables [3] [4] [none]) [5, 7] schedPlain 0 (10 ^ 42) 45 primes100 3).2 =
      1964219692860103597035134323373812800324913 := grid7n_100_base
  rw [e] at h
  push_cast at h
  linarith

end GridCert

end NDCS
