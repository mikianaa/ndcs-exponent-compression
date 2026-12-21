/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 8: the full grid program (caps and truncation) and its soundness

`NDCS/GridCert.lean` writes the uncapped core of `grid()` of
`verification/experiments/verify_general.py`. This file adds the two missing pieces and proves the
whole finite part sound:

1. **Caps** (`prices`/`extra` of `grid()`, equation `eq:cap` of the paper). At a non-skipped stage
   each row `(w, h, r, restore)` also computes `b = ∑_j u_j min((2h 2^j - t)₊, 2r)` and adds
   `⌈w · b · x_i / (d r)⌉` to the increment `inc_i` of every part `i` (`x_i = restore_i`). The
   Python code then adds, for every part, the sum of the `c_i` largest increments over the stages.
   Here this sum is maintained online by the dynamic program `dpStep`: a list `g_0, …, g_c` with
   `g_m` the largest sum of at most `m` of the increments seen so far
   (`g'_{m+1} = max(g_{m+1}, g_m + x)`), so that the final `g_c` is the sum of the `c` largest
   increments, i.e. `sum(sorted(z, reverse=True)[:c])` of the Python code. Soundness only uses
   `dpStep_mono` and `dpStep_succ` (any `c` increments add up to at most `g_c`); the equality with
   the Python value is confirmed numerically for every key (the per-key files list both).
2. **Truncation** (the paper's estimate `E[2^j 1_{j ≥ L}] ≤ E[8^j]/4^L` and the check
   `96 J M₃ < 10^{-9} 4^L`). We use a sound alternative that is computed exactly: the program
   `truncGo` carries an upper bound `m` for `W · E 8^{J'}` along the same stages
   (`m ← ⌈m · mass3/W⌉`, `mass3 = mass(q,P,d)[3]` of the Python code) and adds
   `⌈S m / (d 4^L)⌉` per stage, `S = ∑_rows 2 w h`. This bounds all costs carried by the masses at
   `J' ≥ L` (`trunc_sound`), including the capped increments there.

## The exact quantity

For a selection `sel i k` ("the capped part `i` is present at the stage `k`"), the exact (real)
cost is `exactCapOn rows skip T np sel s qs k v`: at every non-skipped stage it adds the uncapped
row costs `∑_rows w ∑_{j ∈ s} v_j (2h 2^j - t - 2r)₊ / d` (as in `GridCert`), and for each part
`i < np` with `sel i k` the increment of `eq:cap`
`∑_rows w (x_i / r) ∑_{j ∈ s} v_j min((2h 2^j - t)₊, 2r) / d`
(`capPhi_eq`: `min((2h2^j - t)₊, 2r)/d = φ(H 2^j) - φ(H 2^j - R)` with `R = r` the sum of the capped
tags of the row, so this is `(z_S / R)(φ(M + R) - φ(M))` with `M = H 2^{J'} - R`). Then the masses
are convolved with the stage law (`CertStep.lawPt`). The rows use `R = r`, `M = H 2^{J'} - R`; by
`GridEnvelope.phi_cap_split` the true stage cost is at most this sum.

## Soundness

* `gridCapGo_sound`: from dominated masses, if each part `i` is selected at most `c_i` times,
  `base + exact + ∑_i g_i[c_i - #selected_i] ≤ base_out + ∑_i g_out,i[c_i]`.
* `gridCap_sound`: from `initial`, `core · W + W · exactCapOn … (range L) … δ₀ ≤ base + extra`.
* `trunc_sound`: `W · exactCapOn … (Ico L M) … δ₀ ≤ acc` for every `M`, provided every row has
  `∑_i x_i ≤ r`.
* `grid_total`: for all `M ≥ L`,
  `core · W + W · exactCapOn … (range M) … δ₀ ≤ base + extra + acc`. This is what the per-key
  files (`NDCS/GridRun5t.lean`, …) instantiate with the kernel-checked values.

`sel` is arbitrary; the hypothesis is only that every part whose tags are not all zero
(`keep rows i`) is selected at most `c_i` times (`activeCount`). For a part without cap (`None`
in the Python tuples) the restore values are zero, so its increments vanish and no hypothesis on
it is needed (`exactCapOn_keep`).

## Kernel evaluation

The programs are pure functions on `ℕ`; no `native_decide` is used. All functions are written in
continuation-passing style with every number forced
(`CertStep.force`) and every list rebuilt from evaluated entries (`forceList`, `forceLL`), so
`decide +kernel` never recomputes a stage. `gridCapGo_append` and `truncGo_append` split a run into
chunks; the per-key files state each chunk as an equation between explicit states.
-/
import NDCS.GridCert

namespace NDCS

namespace GridRun

open Finset CertStep GridCert

/-! ### Rows with restore lists -/

/-- A row of `tables` with its full `restore` list (`tags`): weight `w`, count `h`, `r = ∑ tags`. -/
structure CRow where
  w : ℕ
  h : ℕ
  r : ℕ
  tags : List ℕ
  deriving DecidableEq, Repr

/-- Forget the restore list. -/
def CRow.toRow (ρ : CRow) : Row := ⟨ρ.w, ρ.h, ρ.r⟩

/-- `tables(rs, weights, caps)` of `verify_general.py`, keeping the list `restore`. -/
def ctables (rs weights : List ℕ) (caps : List (Option ℕ)) : List CRow :=
  (List.range (2 ^ rs.length)).map fun active =>
    let w := ((List.range rs.length).map fun i =>
      if active.testBit i then 1 else rs.getD i 0 - 1).prod
    let tags := (List.range weights.length).map fun i =>
      if (i + 1) &&& active = i + 1 then weights.getD i 0 else 0
    let restore := (List.range (min weights.length caps.length)).map fun i =>
      if (caps.getD i none).isSome then tags.getD i 0 else 0
    ⟨w, 1 + tags.sum, restore.sum, restore⟩

theorem ctables_toRow (rs weights : List ℕ) (caps : List (Option ℕ)) :
    (ctables rs weights caps).map CRow.toRow = tables rs weights caps := by
  simp [ctables, tables, CRow.toRow]

/-- The cap sizes: `c` for `some c`, `0` for `none` (an uncapped part has zero increments). -/
def capSizes (caps : List (Option ℕ)) : List ℕ := caps.map fun c => c.getD 0

/-- Part `i` has a nonzero restore value in some row. -/
def keep (rows : List CRow) (i : ℕ) : Bool := rows.any fun ρ => ρ.tags.getD i 0 != 0

/-! ### Strict evaluation helpers -/

/-- Evaluates every entry of a list and passes the rebuilt list on. -/
def forceList {β : Sort _} : List ℕ → (List ℕ → β) → β
  | [], k => k []
  | a :: as, k => force a fun a' => forceList as fun as' => k (a' :: as')

theorem forceList_eq {β : Sort _} : ∀ (l : List ℕ) (k : List ℕ → β), forceList l k = k l
  | [], _ => rfl
  | a :: as, k => by simp only [forceList, force_eq, forceList_eq as]

/-- `forceList` for a list of lists. -/
def forceLL {β : Sort _} : List (List ℕ) → (List (List ℕ) → β) → β
  | [], k => k []
  | l :: ls, k => forceList l fun l' => forceLL ls fun ls' => k (l' :: ls')

theorem forceLL_eq {β : Sort _} : ∀ (l : List (List ℕ)) (k : List (List ℕ) → β), forceLL l k = k l
  | [], _ => rfl
  | a :: as, k => by simp only [forceLL, forceList_eq, forceLL_eq as]

/-! ### One row: the uncapped sum `a` and the capped sum `b` in one pass -/

/-- `b = acc + ∑_i l_i min(v 2^i - t, 2r)` (truncated subtraction). -/
def rowB (t r : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | z :: zs, v, acc => rowB t r zs (2 * v) (acc + z * min (v - t) (2 * r))

/-- Both sums of a row in one pass, passed to the continuation `k a b`. -/
def rowAB {β : Sort _} (t r : ℕ) (k : ℕ → ℕ → β) : List ℕ → ℕ → ℕ → ℕ → β
  | [], _, a, b => k a b
  | z :: zs, v, a, b =>
    force (a + z * (v - t - 2 * r)) fun a' =>
    force (b + z * min (v - t) (2 * r)) fun b' =>
    force (2 * v) fun v' => rowAB t r k zs v' a' b'

/-- `incs_i += ⌈wb · x_i / dr⌉` for every part `i` (entries beyond `tags` have `x_i = 0`). -/
def addIncs (wb dr : ℕ) : List ℕ → List ℕ → List ℕ
  | _, [] => []
  | [], c :: cs => c :: addIncs wb dr [] cs
  | x :: xs, c :: cs => force (c + cdiv (wb * x) dr) fun c' => c' :: addIncs wb dr xs cs

/-- All rows at one stage: `base += ⌈w a / d⌉`, `inc_i += ⌈w b x_i / (d r)⌉`. -/
def rowsGo {β : Sort _} (u : List ℕ) (t d : ℕ) (k : ℕ → List ℕ → β) :
    List CRow → ℕ → List ℕ → β
  | [], base, incs => k base incs
  | ρ :: ρs, base, incs =>
    rowAB t ρ.r (fun a b =>
      force (base + cdiv (ρ.w * a) d) fun base' =>
      forceList (addIncs (ρ.w * b) (d * ρ.r) ρ.tags incs) fun incs' =>
      rowsGo u t d k ρs base' incs') u (2 * ρ.h) 0 0

/-! ### The online selection of the `c` largest increments -/

/-- `g'_{m+1} = max(g_{m+1}, g_m + x)` (the predecessor `g_m` is `p`). -/
def dpGo (x : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | p, g :: gs => max g (p + x) :: dpGo x g gs

/-- One increment `x` added to the table `g_0, …, g_c`. -/
def dpStep (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | g :: gs => g :: dpGo x g gs

/-- `dpStep` for every part. -/
def dpAll : List (List ℕ) → List ℕ → List (List ℕ)
  | [], _ => []
  | g :: gs, incs => dpStep (incs.headD 0) g :: dpAll gs incs.tail

/-! ### The program -/

/-- The state `(u, base, tables)`. -/
abbrev State := List ℕ × ℕ × List (List ℕ)

/-- **The capped grid program.** `zs` is the zero list of increments (one entry per part).
At a stage with `q ∈ skip` nothing happens; otherwise `base` and the increments are accumulated
over the rows, the tables are updated by `dpStep`, and `u ← step(u, q, P, d, 2)`. -/
def gridCapGo (rows : List CRow) (skip T zs : List ℕ) :
    List ℕ → ℕ → List ℕ → ℕ → List (List ℕ) → State
  | [], _, u, base, gs => (u, base, gs)
  | q :: qs, k, u, base, gs =>
    if q ∈ skip then gridCapGo rows skip T zs qs (k + 1) u base gs else
    force (stageP q) fun P =>
    force (stageT T k P) fun t =>
    force (2 * P - t) fun d =>
    rowsGo u t d (fun base' incs =>
      forceLL (dpAll gs incs) fun gs' =>
      forceList (step u q P d 2) fun u' =>
      gridCapGo rows skip T zs qs (k + 1) u' base' gs') rows base zs

/-- The initial tables: `c_i + 1` zeros for every part. -/
def initTables (cs : List ℕ) : List (List ℕ) := cs.map fun c => List.replicate (c + 1) 0

/-- `extra`: the sum over the parts of the entries `g_{c_i}`. -/
def extraOf : List ℕ → List (List ℕ) → ℕ
  | c :: cs, g :: gs => g.getD c 0 + extraOf cs gs
  | _, _ => 0

/-! ### The truncation program -/

/-- `mass(q, P, d)[3]` of `verify_general.py`: an upper bound for `W · E 8^{Y}` at the stage. -/
def mass3g (W q P d : ℕ) : ℕ :=
  if P = q then W + cdiv (7 * W * (2 * P)) (q * d)
  else W + cdiv (7 * W * (2 * P) * ((q - 1) * (q * q - 8) + 4 * (q * q)))
    (q * d * ((q - 1) * (q * q - 8)))

/-- `S = ∑_rows 2 w h`. -/
def rowsS (rows : List CRow) : ℕ := (rows.map fun ρ => ρ.w * (2 * ρ.h)).sum

/-- **The truncation program.** `m` bounds `W · E 8^{J'}`; each non-skipped stage adds
`⌈S m / (d 4^L)⌉` to `acc` and multiplies `m` by `mass3 / W` (rounded up). -/
def truncGo (S L W : ℕ) (skip T : List ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, m, acc => (m, acc)
  | q :: qs, k, m, acc =>
    if q ∈ skip then truncGo S L W skip T qs (k + 1) m acc else
    force (stageP q) fun P =>
    force (stageT T k P) fun t =>
    force (2 * P - t) fun d =>
    force (acc + cdiv (S * m) (d * 4 ^ L)) fun acc' =>
    force (cdiv (m * mass3g W q P d) W) fun m' =>
    truncGo S L W skip T qs (k + 1) m' acc'

/-! ### The exact quantity -/

/-- The increment factor of `eq:cap`: `min((2h 2^j - t)₊, 2r) / d`. -/
noncomputable def capPhi (t d r h j : ℕ) : ℝ := min (pos (2 * (h : ℝ) * 2 ^ j - t)) (2 * r) / d

theorem capPhi_nonneg (t d r h j : ℕ) : 0 ≤ capPhi t d r h j :=
  div_nonneg (le_min (pos_nonneg _) (by positivity)) (Nat.cast_nonneg _)

/-- **`capPhi` is the chord increment of `eq:cap`.** With `d = 2P - t`, `R = r` and
`x = h 2^j` (so `M + R = H 2^{J'}`), `capPhi = φ_q(M + R) - φ_q(M)`. -/
theorem capPhi_eq (t P r h j : ℕ) (ht : t ≤ 2 * P) :
    capPhi t (2 * P - t) r h j = phi P t (h * 2 ^ j) - phi P t (h * 2 ^ j - r) := by
  unfold capPhi phi
  push_cast [Nat.cast_sub ht]
  rw [← sub_div]
  congr 1
  have e : 2 * ((h : ℝ) * 2 ^ j - r) - t = (2 * h * 2 ^ j - t) - 2 * r := by ring
  rw [e, show 2 * ((h : ℝ) * 2 ^ j) = 2 * h * 2 ^ j by ring]
  generalize 2 * (h : ℝ) * 2 ^ j - t = X
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold pos
  rcases le_total X 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by linarith)]; simp
  rcases le_total X (2 * r) with h2 | h2
  · rw [max_eq_left h1, max_eq_right (by linarith), min_eq_left h2]; ring
  · rw [max_eq_left h1, max_eq_left (by linarith), min_eq_right h2]; ring

/-- The increment of one row for the part `i`: `w (x_i / r) ∑_{j ∈ s} v_j capPhi`
(zero when `r = 0`). -/
noncomputable def rowIncr (ρ : CRow) (t d i : ℕ) (s : Finset ℕ) (v : ℕ → ℝ) : ℝ :=
  (ρ.w : ℝ) * ((ρ.tags.getD i 0 : ℝ) / ρ.r) * ∑ j ∈ s, v j * capPhi t d ρ.r ρ.h j

/-- The expected increment of the part `i` at one stage (`E` over the rows, unnormalised). -/
noncomputable def partIncr (rows : List CRow) (t d i : ℕ) (s : Finset ℕ) (v : ℕ → ℝ) : ℝ :=
  (rows.map fun ρ => rowIncr ρ t d i s v).sum

/-- **The exact capped cost** on the indices `s`: uncapped row costs plus the increments of the
selected parts, along the exact convolution of the stage laws. -/
noncomputable def exactCapOn (rows : List CRow) (skip T : List ℕ) (np : ℕ) (sel : ℕ → ℕ → Bool)
    (s : Finset ℕ) : List ℕ → ℕ → (ℕ → ℝ) → ℝ
  | [], _, _ => 0
  | q :: qs, k, v =>
    if q ∈ skip then exactCapOn rows skip T np sel s qs (k + 1) v else
    rowsExactOn (rows.map CRow.toRow) (stageT T k (stageP q)) (stageD T k q) s v +
      ∑ i ∈ range np,
        (if sel i k then partIncr rows (stageT T k (stageP q)) (stageD T k q) i s v else 0) +
      exactCapOn rows skip T np sel s qs (k + 1) (conv (lawPt q (stageP q) (stageD T k q)) v)

/-- The number of non-skipped stages at which the part `i` is selected. -/
def activeCount (skip : List ℕ) (sel : ℕ → ℕ → Bool) (i : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | q :: qs, k =>
    (if q ∈ skip then 0 else if sel i k then 1 else 0) + activeCount skip sel i qs (k + 1)

/-! ### Specifications of the program pieces -/

theorem cdiv_zero_left (D : ℕ) : cdiv 0 D = 0 := by
  unfold cdiv
  rcases Nat.eq_zero_or_pos D with h | h
  · simp [h]
  · exact Nat.div_eq_of_lt (by omega)

theorem rowB_eq (t r : ℕ) : ∀ (l : List ℕ) (v acc : ℕ),
    rowB t r l v acc = acc + ∑ i ∈ range l.length, l.getD i 0 * min (v * 2 ^ i - t) (2 * r)
  | [], _, _ => by simp [rowB]
  | z :: zs, v, acc => by
    simp only [rowB, rowB_eq t r zs, List.length_cons, sum_range_succ',
      List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    have : ∀ i ∈ range zs.length, zs.getD i 0 * min (2 * v * 2 ^ i - t) (2 * r) =
        zs.getD i 0 * min (v * 2 ^ (i + 1) - t) (2 * r) := by
      intro i _; rw [pow_succ]; ring_nf
    rw [sum_congr rfl this]; ring

theorem rowAB_eq {β : Sort _} (t r : ℕ) (k : ℕ → ℕ → β) : ∀ (l : List ℕ) (v a b : ℕ),
    rowAB t r k l v a b = k (rowA t r l v a) (rowB t r l v b)
  | [], _, _, _ => rfl
  | z :: zs, v, a, b => by simp only [rowAB, rowA, rowB, force_eq, rowAB_eq t r k zs]

theorem addIncs_length (wb dr : ℕ) : ∀ (xs cs : List ℕ), (addIncs wb dr xs cs).length = cs.length
  | _, [] => by cases ‹List ℕ› <;> rfl
  | [], c :: cs => by simp [addIncs, addIncs_length wb dr [] cs]
  | x :: xs, c :: cs => by simp [addIncs, force_eq, addIncs_length wb dr xs cs]

theorem addIncs_getD (wb dr : ℕ) : ∀ (xs cs : List ℕ) (i : ℕ), i < cs.length →
    (addIncs wb dr xs cs).getD i 0 = cs.getD i 0 + cdiv (wb * xs.getD i 0) dr
  | _, [], i, h => absurd h (by simp)
  | [], c :: cs, 0, _ => by simp [addIncs, cdiv_zero_left]
  | [], c :: cs, i + 1, h => by
    simp only [addIncs, List.getD_cons_succ]
    exact addIncs_getD wb dr [] cs i (by simpa using h)
  | x :: xs, c :: cs, 0, _ => by simp [addIncs, force_eq]
  | x :: xs, c :: cs, i + 1, h => by
    simp only [addIncs, force_eq, List.getD_cons_succ]
    exact addIncs_getD wb dr xs cs i (by simpa using h)

/-- The increments after all rows (non-CPS form of `rowsGo`). -/
def incsGo (u : List ℕ) (t d : ℕ) : List CRow → List ℕ → List ℕ
  | [], incs => incs
  | ρ :: ρs, incs =>
    incsGo u t d ρs (addIncs (ρ.w * rowB t ρ.r u (2 * ρ.h) 0) (d * ρ.r) ρ.tags incs)

theorem rowsGo_eq {β : Sort _} (u : List ℕ) (t d : ℕ) (k : ℕ → List ℕ → β) :
    ∀ (rows : List CRow) (base : ℕ) (incs : List ℕ),
      rowsGo u t d k rows base incs =
        k (rowsCost u t d (rows.map CRow.toRow) base) (incsGo u t d rows incs)
  | [], _, _ => rfl
  | ρ :: ρs, base, incs => by
    simp only [rowsGo, rowAB_eq, force_eq, forceList_eq, rowsGo_eq u t d k ρs, List.map_cons,
      rowsCost, incsGo, CRow.toRow]

theorem incsGo_length (u : List ℕ) (t d : ℕ) : ∀ (rows : List CRow) (incs : List ℕ),
    (incsGo u t d rows incs).length = incs.length
  | [], _ => rfl
  | ρ :: ρs, incs => by simp only [incsGo, incsGo_length u t d ρs, addIncs_length]

theorem incsGo_getD (u : List ℕ) (t d : ℕ) : ∀ (rows : List CRow) (incs : List ℕ) (i : ℕ),
    i < incs.length →
    (incsGo u t d rows incs).getD i 0 = incs.getD i 0 +
      (rows.map fun ρ => cdiv (ρ.w * rowB t ρ.r u (2 * ρ.h) 0 * ρ.tags.getD i 0) (d * ρ.r)).sum
  | [], _, _, _ => by simp [incsGo]
  | ρ :: ρs, incs, i, hi => by
    simp only [incsGo, List.map_cons, List.sum_cons]
    rw [incsGo_getD u t d ρs _ i (by rw [addIncs_length]; exact hi), addIncs_getD _ _ _ _ i hi]
    ring

theorem natSub_cast' (a t : ℕ) : (((a - t : ℕ)) : ℝ) = pos ((a : ℝ) - t) := by
  have := natSub_cast a t 0
  simpa using this

/-- One row: the exact increment of a part is below the program's increment. -/
theorem rowIncr_le (u : List ℕ) (v : ℕ → ℝ) (hv : ∀ i < u.length, v i ≤ u.getD i 0)
    (t d : ℕ) (hd : 0 < d) (i : ℕ) (ρ : CRow) :
    rowIncr ρ t d i (range u.length) v ≤
      (cdiv (ρ.w * rowB t ρ.r u (2 * ρ.h) 0 * ρ.tags.getD i 0) (d * ρ.r) : ℝ) := by
  unfold rowIncr
  rcases Nat.eq_zero_or_pos ρ.r with hr | hr
  · rw [hr]; simp
  have hdr : 0 < d * ρ.r := Nat.mul_pos hd hr
  refine le_trans ?_ (le_cdiv _ _ hdr)
  rw [rowB_eq, zero_add]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hrR : (0 : ℝ) < ρ.r := by exact_mod_cast hr
  push_cast
  have hsum : ∑ j ∈ range u.length, v j * capPhi t d ρ.r ρ.h j ≤
      (∑ j ∈ range u.length, (u.getD j 0 : ℝ) *
        min (((2 * ρ.h * 2 ^ j - t : ℕ) : ℝ)) (2 * ρ.r)) / d := by
    rw [sum_div]
    apply sum_le_sum
    intro j hj
    rw [natSub_cast']
    unfold capPhi
    have e : ((2 * ρ.h * 2 ^ j : ℕ) : ℝ) = 2 * (ρ.h : ℝ) * 2 ^ j := by push_cast; ring
    rw [e]
    have hc : 0 ≤ min (pos (2 * (ρ.h : ℝ) * 2 ^ j - t)) (2 * ρ.r) :=
      le_min (pos_nonneg _) (by positivity)
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hv j (mem_range.mp hj)) hc) hdR.le
  have hfac : (0 : ℝ) ≤ ρ.w * ((ρ.tags.getD i 0 : ℝ) / ρ.r) := by positivity
  calc (ρ.w : ℝ) * ((ρ.tags.getD i 0 : ℝ) / ρ.r) * ∑ j ∈ range u.length, v j * capPhi t d ρ.r ρ.h j
      ≤ ρ.w * ((ρ.tags.getD i 0 : ℝ) / ρ.r) * ((∑ j ∈ range u.length, (u.getD j 0 : ℝ) *
        min (((2 * ρ.h * 2 ^ j - t : ℕ) : ℝ)) (2 * ρ.r)) / d) :=
        mul_le_mul_of_nonneg_left hsum hfac
    _ = _ := by
        field_simp

theorem partIncr_le (u : List ℕ) (v : ℕ → ℝ) (hv : ∀ i < u.length, v i ≤ u.getD i 0)
    (t d : ℕ) (hd : 0 < d) (i : ℕ) : ∀ rows : List CRow,
    partIncr rows t d i (range u.length) v ≤
      (((rows.map fun ρ => cdiv (ρ.w * rowB t ρ.r u (2 * ρ.h) 0 * ρ.tags.getD i 0)
        (d * ρ.r)).sum : ℕ) : ℝ)
  | [] => by simp [partIncr]
  | ρ :: ρs => by
    have h1 := rowIncr_le u v hv t d hd i ρ
    have h2 := partIncr_le u v hv t d hd i ρs
    simp only [partIncr, List.map_cons, List.sum_cons] at h2 ⊢
    rw [Nat.cast_add]
    linarith

/-! ### The tables -/

theorem dpGo_length (x : ℕ) : ∀ (p : ℕ) (gs : List ℕ), (dpGo x p gs).length = gs.length
  | _, [] => rfl
  | _, g :: gs => by simp [dpGo, dpGo_length x g gs]

theorem dpStep_length (x : ℕ) : ∀ g : List ℕ, (dpStep x g).length = g.length
  | [] => rfl
  | g :: gs => by simp [dpStep, dpGo_length]

theorem dpGo_getD (x : ℕ) : ∀ (gs : List ℕ) (p m : ℕ), m < gs.length →
    (dpGo x p gs).getD m 0 = max (gs.getD m 0) ((p :: gs).getD m 0 + x)
  | [], _, _, h => absurd h (by simp)
  | g :: gs, p, 0, _ => by simp [dpGo]
  | g :: gs, p, m + 1, h => by
    simp only [dpGo, List.getD_cons_succ]
    exact dpGo_getD x gs g m (by simpa using h)

theorem dpStep_mono (x : ℕ) : ∀ (g : List ℕ) (m : ℕ), g.getD m 0 ≤ (dpStep x g).getD m 0
  | [], _ => le_rfl
  | g :: gs, 0 => by simp [dpStep]
  | g :: gs, m + 1 => by
    simp only [dpStep, List.getD_cons_succ]
    rcases lt_or_ge m gs.length with h | h
    · rw [dpGo_getD x gs g m h]; exact le_max_left _ _
    · have : gs.getD m 0 = 0 := by simp [List.getElem?_eq_none h]
      rw [this]; exact Nat.zero_le _

theorem dpStep_succ (x : ℕ) : ∀ (g : List ℕ) (m : ℕ), m + 1 < g.length →
    g.getD m 0 + x ≤ (dpStep x g).getD (m + 1) 0
  | [], _, h => absurd h (by simp)
  | g :: gs, m, h => by
    simp only [dpStep, List.getD_cons_succ]
    rw [dpGo_getD x gs g m (by simpa using h)]
    exact le_max_right _ _

theorem dpAll_getD : ∀ (gs : List (List ℕ)) (incs : List ℕ) (i : ℕ),
    (dpAll gs incs).getD i [] = dpStep (incs.getD i 0) (gs.getD i [])
  | [], _, _ => by simp [dpAll, dpStep]
  | g :: gs, incs, 0 => by cases incs <;> simp [dpAll]
  | g :: gs, incs, i + 1 => by
    simp only [dpAll, List.getD_cons_succ]
    rw [dpAll_getD gs incs.tail i]
    cases incs <;> simp

/-! ### Soundness of the capped program -/

theorem activeCount_cons_le (skip : List ℕ) (sel : ℕ → ℕ → Bool) (i q : ℕ) (qs : List ℕ)
    (k : ℕ) : activeCount skip sel i qs (k + 1) ≤ activeCount skip sel i (q :: qs) k := by
  simp only [activeCount]; omega

/-- **Soundness of the capped grid program.** If the exact masses `v` are dominated by `u` below
its length, the tables have more than `c_i` entries, and every part `i` is selected at most `c_i`
times, then `base`, the exact capped cost and the table entries `g_i[c_i - #selected_i]` add up to
at most the final `base` plus the final entries `g_i[c_i]`. -/
theorem gridCapGo_sound (rows : List CRow) (skip T zs cs : List ℕ) (sel : ℕ → ℕ → Bool) :
    ∀ (qs : List ℕ) (k : ℕ) (u : List ℕ) (base : ℕ) (gs : List (List ℕ)) (v : ℕ → ℝ),
      (∀ q ∈ qs, 2 ≤ q) →
      (∀ i < u.length, v i ≤ u.getD i 0) →
      (∀ i < zs.length, cs.getD i 0 < (gs.getD i []).length) →
      (∀ i < zs.length, activeCount skip sel i qs k ≤ cs.getD i 0) →
      (base : ℝ) + exactCapOn rows skip T zs.length sel (range u.length) qs k v +
        ∑ i ∈ range zs.length,
          ((gs.getD i []).getD (cs.getD i 0 - activeCount skip sel i qs k) 0 : ℝ)
      ≤ ((gridCapGo rows skip T zs qs k u base gs).2.1 : ℝ) +
        ∑ i ∈ range zs.length,
          (((gridCapGo rows skip T zs qs k u base gs).2.2.getD i []).getD (cs.getD i 0) 0 : ℝ)
  | [], _, _, _, _, _, _, _, _, _ => by simp [exactCapOn, gridCapGo, activeCount]
  | q :: qs, k, u, base, gs, v, hq, hv, hgs, hcnt => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    by_cases hs : q ∈ skip
    · have hc' : ∀ i < zs.length, activeCount skip sel i qs (k + 1) ≤ cs.getD i 0 := by
        intro i hi; have := hcnt i hi; simp only [activeCount, if_pos hs] at this; omega
      have ih := gridCapGo_sound rows skip T zs cs sel qs (k + 1) u base gs v hqs hv hgs hc'
      simp only [exactCapOn, gridCapGo, activeCount, if_pos hs, zero_add]
      exact ih
    · obtain ⟨hd, hx⟩ := stage_ok T k q hq0
      have hd' : 2 * stageP q - stageT T k (stageP q) = stageD T k q := rfl
      simp only [exactCapOn, gridCapGo, activeCount, if_neg hs, force_eq, rowsGo_eq, forceLL_eq,
        forceList_eq, hd']
      set t := stageT T k (stageP q)
      set d := stageD T k q
      set u' := step u q (stageP q) d 2
      set incs := incsGo u t d rows zs
      set gs' := dpAll gs incs
      set base' := rowsCost u t d (rows.map CRow.toRow) base
      have hlen : u'.length = u.length := step_length _ _ _ _ _
      have hv' : ∀ i < u'.length, conv (lawPt q (stageP q) d) v i ≤ u'.getD i 0 := by
        intro i hi
        rw [hlen] at hi
        exact step_dominates q (stageP q) d hq0 hd hx u v hv i hi
      have hgs' : ∀ i < zs.length, cs.getD i 0 < (gs'.getD i []).length := by
        intro i hi; rw [dpAll_getD, dpStep_length]; exact hgs i hi
      have hc' : ∀ i < zs.length, activeCount skip sel i qs (k + 1) ≤ cs.getD i 0 :=
        fun i hi => le_trans (activeCount_cons_le skip sel i q qs k) (hcnt i hi)
      have ih := gridCapGo_sound rows skip T zs cs sel qs (k + 1) u' base' gs' _ hqs hv' hgs' hc'
      rw [hlen] at ih
      have hbase := rowsCost_sound u v hv t d hd (rows.map CRow.toRow) base
      have hpart : ∀ i ∈ range zs.length,
          ((gs.getD i []).getD (cs.getD i 0 -
            ((if sel i k = true then 1 else 0) + activeCount skip sel i qs (k + 1))) 0 : ℝ) +
            (if sel i k = true then partIncr rows t d i (range u.length) v else 0) ≤
          ((gs'.getD i []).getD (cs.getD i 0 - activeCount skip sel i qs (k + 1)) 0 : ℝ) := by
        intro i hi
        have hi' := mem_range.mp hi
        have hinc : partIncr rows t d i (range u.length) v ≤ (incs.getD i 0 : ℝ) := by
          have := partIncr_le u v hv t d hd i rows
          rw [show incs.getD i 0 = _ from incsGo_getD u t d rows zs i hi']
          push_cast
          have : (0 : ℝ) ≤ zs.getD i 0 := Nat.cast_nonneg _
          push_cast at *
          linarith
        rw [show gs'.getD i [] = dpStep (incs.getD i 0) (gs.getD i []) from dpAll_getD _ _ _]
        have hci := hcnt i hi'
        simp only [activeCount, if_neg hs] at hci
        by_cases hsel : sel i k = true
        · rw [if_pos hsel] at hci ⊢
          rw [if_pos hsel]
          have hm : cs.getD i 0 - activeCount skip sel i qs (k + 1) =
              (cs.getD i 0 - (1 + activeCount skip sel i qs (k + 1))) + 1 := by omega
          rw [hm]
          have := dpStep_succ (incs.getD i 0) (gs.getD i [])
            (cs.getD i 0 - (1 + activeCount skip sel i qs (k + 1))) (by have := hgs i hi'; omega)
          have h' : (((gs.getD i []).getD (cs.getD i 0 - (1 + activeCount skip sel i qs (k + 1)))
              0 + incs.getD i 0 : ℕ) : ℝ) ≤ ((dpStep (incs.getD i 0) (gs.getD i [])).getD
              (cs.getD i 0 - (1 + activeCount skip sel i qs (k + 1)) + 1) 0 : ℕ) := by
            exact_mod_cast this
          push_cast at h'
          linarith
        · rw [if_neg hsel] at hci ⊢
          rw [if_neg hsel, zero_add, add_zero]
          exact_mod_cast dpStep_mono _ _ _
      have hsum := sum_le_sum hpart
      rw [sum_add_distrib] at hsum
      linarith

/-! ### Linearity and splitting of the exact quantity -/

theorem rowIncr_smul (ρ : CRow) (t d i : ℕ) (s : Finset ℕ) (v : ℕ → ℝ) (c : ℝ) :
    rowIncr ρ t d i s (fun j => c * v j) = c * rowIncr ρ t d i s v := by
  unfold rowIncr
  rw [show ∑ j ∈ s, c * v j * capPhi t d ρ.r ρ.h j = c * ∑ j ∈ s, v j * capPhi t d ρ.r ρ.h j by
    rw [mul_sum]; apply sum_congr rfl; intro j _; ring]
  ring

theorem partIncr_smul (rows : List CRow) (t d i : ℕ) (s : Finset ℕ) (v : ℕ → ℝ) (c : ℝ) :
    partIncr rows t d i s (fun j => c * v j) = c * partIncr rows t d i s v := by
  unfold partIncr
  induction rows with
  | nil => simp
  | cons ρ ρs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, rowIncr_smul, mul_add]

theorem exactCapOn_smul (rows : List CRow) (skip T : List ℕ) (np : ℕ) (sel : ℕ → ℕ → Bool)
    (s : Finset ℕ) (c : ℝ) : ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ),
    exactCapOn rows skip T np sel s qs k (fun i => c * v i) =
      c * exactCapOn rows skip T np sel s qs k v
  | [], _, _ => by simp [exactCapOn]
  | q :: qs, k, v => by
    simp only [exactCapOn]
    split_ifs
    · exact exactCapOn_smul rows skip T np sel s c qs (k + 1) v
    · have hconv : conv (lawPt q (stageP q) (stageD T k q)) (fun i => c * v i) =
          fun j => c * conv (lawPt q (stageP q) (stageD T k q)) v j := by
        funext j; exact conv_smul _ _ _ _
      rw [hconv, exactCapOn_smul rows skip T np sel s c qs (k + 1), rowsExactOn_smul]
      simp only [partIncr_smul]
      rw [mul_add, mul_add, mul_sum]
      congr 2
      apply sum_congr rfl; intro i _; split_ifs <;> simp

theorem rowIncr_union (ρ : CRow) (t d i : ℕ) (s s' : Finset ℕ) (h : Disjoint s s')
    (v : ℕ → ℝ) : rowIncr ρ t d i (s ∪ s') v = rowIncr ρ t d i s v + rowIncr ρ t d i s' v := by
  unfold rowIncr; rw [sum_union h]; ring

theorem partIncr_union (rows : List CRow) (t d i : ℕ) (s s' : Finset ℕ) (h : Disjoint s s')
    (v : ℕ → ℝ) : partIncr rows t d i (s ∪ s') v = partIncr rows t d i s v + partIncr rows t d i s' v := by
  unfold partIncr
  induction rows with
  | nil => simp
  | cons ρ ρs ih =>
    simp only [List.map_cons, List.sum_cons, ih, rowIncr_union ρ t d i s s' h]; ring

theorem exactCapOn_union (rows : List CRow) (skip T : List ℕ) (np : ℕ) (sel : ℕ → ℕ → Bool)
    (s s' : Finset ℕ) (h : Disjoint s s') : ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ),
    exactCapOn rows skip T np sel (s ∪ s') qs k v =
      exactCapOn rows skip T np sel s qs k v + exactCapOn rows skip T np sel s' qs k v
  | [], _, _ => by simp [exactCapOn]
  | q :: qs, k, v => by
    simp only [exactCapOn]
    split_ifs
    · exact exactCapOn_union rows skip T np sel s s' h qs (k + 1) v
    · rw [rowsExactOn_union _ _ _ _ _ h, exactCapOn_union rows skip T np sel s s' h qs (k + 1)]
      simp only [partIncr_union _ _ _ _ _ _ h]
      have : ∀ i ∈ range np,
          (if sel i k = true then partIncr rows (stageT T k (stageP q)) (stageD T k q) i s v +
            partIncr rows (stageT T k (stageP q)) (stageD T k q) i s' v else 0) =
          (if sel i k = true then partIncr rows (stageT T k (stageP q)) (stageD T k q) i s v
            else 0) +
          (if sel i k = true then partIncr rows (stageT T k (stageP q)) (stageD T k q) i s' v
            else 0) := by
        intro i _; split_ifs <;> simp
      rw [sum_congr rfl this, sum_add_distrib]
      ring

/-- For `L ≤ M`, the cost on `J' < M` is the retained part `J' < L` plus the truncated part. -/
theorem exactCapOn_split (rows : List CRow) (skip T : List ℕ) (np : ℕ) (sel : ℕ → ℕ → Bool)
    (L M : ℕ) (hLM : L ≤ M) (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ) :
    exactCapOn rows skip T np sel (range M) qs k v =
      exactCapOn rows skip T np sel (range L) qs k v +
        exactCapOn rows skip T np sel (Ico L M) qs k v := by
  rw [← exactCapOn_union _ _ _ _ _ _ _ (disjoint_left.mpr fun a ha hb => by
    simp only [mem_range] at ha; simp only [mem_Ico] at hb; omega)]
  congr 1
  ext j; simp only [mem_range, mem_union, mem_Ico]; omega

/-! ### Parts without increments -/

theorem partIncr_zero (rows : List CRow) (t d i : ℕ) (s : Finset ℕ) (v : ℕ → ℝ)
    (h : keep rows i = false) : partIncr rows t d i s v = 0 := by
  unfold partIncr keep at *
  induction rows with
  | nil => simp
  | cons ρ ρs ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.map_cons, List.sum_cons, ih h.2]
    have : ρ.tags.getD i 0 = 0 := by simpa using h.1
    unfold rowIncr; rw [this]; simp

/-- Restricting the selection to the parts with nonzero tags does not change the exact cost. -/
theorem exactCapOn_keep (rows : List CRow) (skip T : List ℕ) (np : ℕ) (sel : ℕ → ℕ → Bool)
    (s : Finset ℕ) : ∀ (qs : List ℕ) (k : ℕ) (v : ℕ → ℝ),
    exactCapOn rows skip T np sel s qs k v =
      exactCapOn rows skip T np (fun i k => sel i k && keep rows i) s qs k v
  | [], _, _ => by simp [exactCapOn]
  | q :: qs, k, v => by
    simp only [exactCapOn]
    split_ifs
    · exact exactCapOn_keep rows skip T np sel s qs (k + 1) v
    · rw [exactCapOn_keep rows skip T np sel s qs (k + 1)]
      congr 2
      apply sum_congr rfl; intro i _
      by_cases hk : keep rows i = true
      · simp [hk]
      · rw [partIncr_zero rows _ _ i s v (by simpa using hk)]; simp

theorem activeCount_keep (skip : List ℕ) (sel : ℕ → ℕ → Bool) (rows : List CRow) (i : ℕ) :
    ∀ (qs : List ℕ) (k : ℕ), activeCount skip (fun i k => sel i k && keep rows i) i qs k =
      if keep rows i then activeCount skip sel i qs k else 0
  | [], _ => by simp [activeCount]
  | q :: qs, k => by
    simp only [activeCount, activeCount_keep skip sel rows i qs (k + 1)]
    by_cases hk : keep rows i = true
    · simp [hk]
    · simp [hk]

/-! ### The truncated part -/

theorem pos_add_min (X r : ℝ) (hr : 0 ≤ r) : pos (X - 2 * r) + min (pos X) (2 * r) = pos X := by
  unfold pos
  rcases le_total X 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by linarith)]; simp [hr]
  rcases le_total X (2 * r) with h2 | h2
  · rw [max_eq_left h1, max_eq_right (by linarith), min_eq_left h2]; ring
  · rw [max_eq_left h1, max_eq_left (by linarith), min_eq_right h2]; ring

/-- One row at one stage: uncapped cost plus all selected increments is at most the linear bound
`w · 2h 2^j / d` (this uses `∑_i x_i ≤ r`). -/
theorem row_tail (ρ : CRow) (t d np : ℕ) (sel : ℕ → Bool) (s : Finset ℕ) (v : ℕ → ℝ)
    (hv0 : ∀ j, 0 ≤ v j) (hrow : ∑ i ∈ range np, ρ.tags.getD i 0 ≤ ρ.r) :
    (ρ.w : ℝ) * ∑ j ∈ s, v j * rowPhi t d ρ.r ρ.h j +
      ∑ i ∈ range np, (if sel i then rowIncr ρ t d i s v else 0) ≤
      ((ρ.w * (2 * ρ.h) : ℕ) : ℝ) / d * ∑ j ∈ s, v j * 2 ^ j := by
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
  have hdd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hmain : (ρ.w : ℝ) * ∑ j ∈ s, v j * rowPhi t d ρ.r ρ.h j + ρ.w * C ≤
      ((ρ.w * (2 * ρ.h) : ℕ) : ℝ) / d * ∑ j ∈ s, v j * 2 ^ j := by
    rw [← mul_add, ← sum_add_distrib, mul_sum, mul_sum]
    apply sum_le_sum; intro j _
    have e : v j * rowPhi t d ρ.r ρ.h j + v j * capPhi t d ρ.r ρ.h j =
        v j * (pos (2 * (ρ.h : ℝ) * 2 ^ j - t) / d) := by
      unfold rowPhi capPhi
      rw [← mul_add, ← add_div]
      congr 2
      rw [show 2 * (ρ.h : ℝ) * 2 ^ j - t - 2 * ρ.r = (2 * (ρ.h : ℝ) * 2 ^ j - t) - 2 * ρ.r by ring]
      exact pos_add_min _ _ (Nat.cast_nonneg _)
    rw [e]
    have hp : pos (2 * (ρ.h : ℝ) * 2 ^ j - t) ≤ 2 * ρ.h * 2 ^ j := by
      unfold pos; apply max_le
      · have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
        linarith
      · positivity
    have := div_le_div_of_nonneg_right hp hdd
    have := mul_le_mul_of_nonneg_left this (hv0 j)
    have := mul_le_mul_of_nonneg_left this hw
    push_cast
    calc (ρ.w : ℝ) * (v j * (pos (2 * (ρ.h : ℝ) * 2 ^ j - t) / d))
        ≤ ρ.w * (v j * (2 * ρ.h * 2 ^ j / d)) := this
      _ = ρ.w * (2 * ρ.h) / d * (v j * 2 ^ j) := by ring
  linarith

/-- All rows at one stage (truncated part). -/
theorem rows_tail (t d np : ℕ) (sel : ℕ → Bool) (s : Finset ℕ) (v : ℕ → ℝ)
    (hv0 : ∀ j, 0 ≤ v j) : ∀ (rows : List CRow),
    (∀ ρ ∈ rows, ∑ i ∈ range np, ρ.tags.getD i 0 ≤ ρ.r) →
    rowsExactOn (rows.map CRow.toRow) t d s v +
      ∑ i ∈ range np, (if sel i then partIncr rows t d i s v else 0) ≤
      (rowsS rows : ℝ) / d * ∑ j ∈ s, v j * 2 ^ j
  | [], _ => by simp [rowsExactOn, partIncr, rowsS]
  | ρ :: ρs, hrow => by
    have h1 := row_tail ρ t d np sel s v hv0 (hrow ρ (List.mem_cons_self ..))
    have h2 := rows_tail t d np sel s v hv0 ρs (fun ρ' h => hrow ρ' (List.mem_cons_of_mem _ h))
    have e : ∀ i ∈ range np, (if sel i then partIncr (ρ :: ρs) t d i s v else 0) =
        (if sel i then rowIncr ρ t d i s v else 0) + (if sel i then partIncr ρs t d i s v else 0) := by
      intro i _; simp only [partIncr, List.map_cons, List.sum_cons]; split_ifs <;> simp
    rw [sum_congr rfl e, sum_add_distrib]
    simp only [rowsExactOn, rowsS, List.map_cons, List.sum_cons] at h2 ⊢
    push_cast at h1 h2 ⊢
    rw [add_div, add_mul]
    simp only [CRow.toRow] at h2 ⊢
    linarith

/-- `∑_{j ∈ [L, M)} v_j 2^j ≤ 4^{-L} ∑_{j < M} v_j 8^j` for `v ≥ 0`. -/
theorem tail_two_le (v : ℕ → ℝ) (hv0 : ∀ j, 0 ≤ v j) (L M : ℕ) :
    ∑ j ∈ Ico L M, v j * 2 ^ j ≤ (∑ j ∈ range M, v j * 8 ^ j) / 4 ^ L := by
  rw [le_div_iff₀ (by positivity), sum_mul]
  calc ∑ j ∈ Ico L M, v j * 2 ^ j * 4 ^ L ≤ ∑ j ∈ Ico L M, v j * 8 ^ j := by
        apply sum_le_sum; intro j hj
        have hj' := (mem_Ico.mp hj).1
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (hv0 j)
        have : (4 : ℝ) ^ L ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) hj'
        calc (2 : ℝ) ^ j * 4 ^ L ≤ 2 ^ j * 4 ^ j := mul_le_mul_of_nonneg_left this (by positivity)
          _ = 8 ^ j := by rw [← mul_pow]; norm_num
    _ ≤ ∑ j ∈ range M, v j * 8 ^ j := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj; simp only [mem_Ico] at hj; simp only [mem_range]; omega
        · intro j _ _; exact mul_nonneg (hv0 j) (by positivity)

/-- The moment of a convolution: `∑_{j<M} (p * v)_j 8^j ≤ (∑_{i<M} p_i 8^i)(∑_{j<M} v_j 8^j)`. -/
theorem conv_moment (p v : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hv : ∀ j, 0 ≤ v j) (M : ℕ) :
    ∑ j ∈ range M, conv p v j * 8 ^ j ≤
      (∑ i ∈ range M, p i * 8 ^ i) * ∑ j ∈ range M, v j * 8 ^ j := by
  unfold conv
  have e1 : ∑ j ∈ range M, (∑ i ∈ range (j + 1), p i * v (j - i)) * 8 ^ j =
      ∑ j ∈ Ico 0 M, ∑ i ∈ Ico 0 (j + 1), p i * v (j - i) * 8 ^ j := by
    rw [range_eq_Ico]; apply sum_congr rfl; intro j _; rw [range_eq_Ico, sum_mul]
  rw [e1, ← sum_Ico_Ico_comm, sum_mul, range_eq_Ico]
  apply sum_le_sum; intro i hi
  have hi' := (mem_Ico.mp hi).2
  calc ∑ j ∈ Ico i M, p i * v (j - i) * 8 ^ j
      = p i * 8 ^ i * ∑ l ∈ range (M - i), v l * 8 ^ l := by
        rw [sum_Ico_eq_sum_range, mul_sum]; apply sum_congr rfl; intro l _
        rw [show i + l - i = l by omega, pow_add]; ring
    _ ≤ p i * 8 ^ i * ∑ l ∈ Ico 0 M, v l * 8 ^ l := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp i) (by positivity))
        rw [← range_eq_Ico]
        apply sum_le_sum_of_subset_of_nonneg
        · intro l hl; simp only [mem_range] at hl ⊢; omega
        · intro l _ _; exact mul_nonneg (hv l) (by positivity)

theorem conv_nonneg (p v : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hv : ∀ j, 0 ≤ v j) (j : ℕ) :
    0 ≤ conv p v j :=
  sum_nonneg fun i _ => mul_nonneg (hp i) (hv _)

/-- The moment of one stage law: `∑_{i<M} Pr(Y = i) 8^i ≤ mass3 / W`. -/
theorem lawPt_moment (q P d W : ℕ) (hq : 3 ≤ q) (hd : 0 < d) (hx : 2 * P ≤ q * d) (hW : 0 < W)
    (M : ℕ) : ∑ i ∈ range M, lawPt q P d i * 8 ^ i ≤ (mass3g W q P d : ℝ) / W := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hy : (0 : ℝ) < (q : ℝ) * d := by positivity
  set a : ℝ := (2 * P : ℝ) / (q * d) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one hy]; exact_mod_cast hx
  have hy' : 0 < q * d := Nat.mul_pos (by omega) hd
  unfold lawPt mass3g
  by_cases hP : q = P
  · rw [if_pos hP, if_pos hP.symm]
    have hb : ∑ i ∈ range M, binPt a i * 8 ^ i ≤ 1 + 7 * a := by
      have hsub : ∑ i ∈ range M, binPt a i * 8 ^ i ≤ ∑ i ∈ range (M + 2), binPt a i * 8 ^ i :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
          fun i _ _ => mul_nonneg (binPt_nonneg a ha0 ha1 i) (by positivity)
      have htail : ∑ i ∈ range (M + 2), binPt a i * 8 ^ i = 1 + 7 * a := by
        rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega)]
        have : ∑ i ∈ Ico (0 + 1 + 1) (M + 2), binPt a i * 8 ^ i = 0 :=
          sum_eq_zero fun i hi => by
            have := (mem_Ico.mp hi).1
            simp [binPt, show i ≠ 0 by omega, show i ≠ 1 by omega]
        rw [this]; simp [binPt]; ring
      linarith
    refine hb.trans ?_
    have hc := le_cdiv (7 * W * (2 * P)) (q * d) hy'
    push_cast at hc ⊢
    rw [add_div, div_self hWR.ne']
    have h7 : 7 * a ≤ (cdiv (7 * W * (2 * P)) (q * d) : ℝ) / W := by
      rw [le_div_iff₀ hWR]
      have : 7 * a * W = 7 * (W : ℝ) * (2 * P) / (q * d) := by rw [ha]; field_simp
      linarith
    linarith
  · rw [if_neg hP, if_neg (Ne.symm hP)]
    have hx0 : (0 : ℝ) < 1 / q := by positivity
    have hx1 : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hx2 : 1 / (q : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hx8 : 8 * (1 / (q : ℝ)) ^ 2 < 1 := by
      rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]; nlinarith
    have hpi := piY_moment_le a (1 / q) ha0 hx0 hx1 hx8 M
    have hle : ∑ i ∈ range M, ptY a (1 / q) i * 8 ^ i ≤
        ∑ y ∈ range (M + 1), piY a (1 / q) M y * 8 ^ y := by
      rw [sum_range_succ]
      have e : ∑ i ∈ range M, ptY a (1 / q) i * 8 ^ i =
          ∑ y ∈ range M, piY a (1 / q) M y * 8 ^ y := by
        apply sum_congr rfl; intro y hy
        simp [piY, ptY, mem_range.mp hy]
      rw [e]
      have : 0 ≤ piY a (1 / (q : ℝ)) M M * 8 ^ M :=
        mul_nonneg (piY_nonneg a _ ha0 ha1 hx0.le hx2 M M) (by positivity)
      linarith
    refine (hle.trans hpi).trans ?_
    have h8 : 8 < q * q := by nlinarith
    have hz : 0 < q * d * ((q - 1) * (q * q - 8)) :=
      Nat.mul_pos hy' (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt h8))
    have hc := le_cdiv (7 * W * (2 * P) * ((q - 1) * (q * q - 8) + 4 * (q * q)))
      (q * d * ((q - 1) * (q * q - 8))) hz
    have hqq : ((q * q - 8 : ℕ) : ℝ) = (q : ℝ) * q - 8 := by
      rw [Nat.cast_sub h8.le]; push_cast; ring
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast [hqq, hq1] at hc ⊢
    rw [add_div, div_self hWR.ne']
    have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have h3 : (q : ℝ) ≠ 0 := by linarith
    have e : 7 * (W : ℝ) * (2 * P) * (((q : ℝ) - 1) * ((q : ℝ) * q - 8) + 4 * (q * q))
        / (q * d * (((q : ℝ) - 1) * ((q : ℝ) * q - 8)))
        = W * (7 * a * (1 + 4 * (1 / (q : ℝ)) / ((1 - 1 / q) * (1 - 8 * (1 / (q : ℝ)) ^ 2)))) := by
      have h2' : (q : ℝ) ^ 2 - 8 ≠ 0 := by nlinarith
      have h2 : (q : ℝ) * q - 8 ≠ 0 := by nlinarith
      rw [ha]
      field_simp
    rw [e] at hc
    have := div_le_div_of_nonneg_right hc hWR.le
    rw [mul_div_cancel_left₀ _ hWR.ne'] at this
    linarith

/-- **Soundness of the truncation program.** If `v ≥ 0` and `∑_{j<M} v_j 8^j ≤ m`, the exact
capped cost on the indices `L ≤ j < M` (for any selection) is at most the accumulated `acc`. -/
theorem trunc_sound (rows : List CRow) (skip T : List ℕ) (np : ℕ) (sel : ℕ → ℕ → Bool)
    (L M W : ℕ) (hW : 0 < W) (hrow : ∀ ρ ∈ rows, ∑ i ∈ range np, ρ.tags.getD i 0 ≤ ρ.r) :
    ∀ (qs : List ℕ) (k m acc : ℕ) (v : ℕ → ℝ), (∀ q ∈ qs, 3 ≤ q) → (∀ j, 0 ≤ v j) →
      ∑ j ∈ range M, v j * 8 ^ j ≤ m →
      (acc : ℝ) + exactCapOn rows skip T np sel (Ico L M) qs k v ≤
        ((truncGo (rowsS rows) L W skip T qs k m acc).2 : ℝ)
  | [], _, _, _, _, _, _, _ => by simp [exactCapOn, truncGo]
  | q :: qs, k, m, acc, v, hq, hv0, hm => by
    have hq0 : 3 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 3 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    by_cases hs : q ∈ skip
    · simp only [exactCapOn, truncGo, if_pos hs]
      exact trunc_sound rows skip T np sel L M W hW hrow qs (k + 1) m acc v hqs hv0 hm
    · obtain ⟨hd, hx⟩ := stage_ok T k q (by omega)
      have hd' : 2 * stageP q - stageT T k (stageP q) = stageD T k q := rfl
      simp only [exactCapOn, truncGo, if_neg hs, force_eq, hd']
      set t := stageT T k (stageP q)
      set d := stageD T k q
      have hp0 := lawPt_nonneg q (stageP q) d (by omega) hd hx
      have hv0' := conv_nonneg _ v hp0 hv0
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd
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
      have ih := trunc_sound rows skip T np sel L M W hW hrow qs (k + 1)
        (cdiv (m * mass3g W q (stageP q) d) W) (acc + cdiv (rowsS rows * m) (d * 4 ^ L))
        _ hqs hv0' hm'
      have hstage := rows_tail t d np (fun i => sel i k) (Ico L M) v hv0 rows hrow
      have htwo := tail_two_le v hv0 L M
      have hS : (0 : ℝ) ≤ (rowsS rows : ℝ) / d := by positivity
      have hlin : (rowsS rows : ℝ) / d * ∑ j ∈ Ico L M, v j * 2 ^ j ≤
          (cdiv (rowsS rows * m) (d * 4 ^ L) : ℕ) := by
        refine le_trans ?_ (le_cdiv _ _ (Nat.mul_pos hd (by positivity)))
        calc (rowsS rows : ℝ) / d * ∑ j ∈ Ico L M, v j * 2 ^ j
            ≤ (rowsS rows : ℝ) / d * ((∑ j ∈ range M, v j * 8 ^ j) / 4 ^ L) :=
              mul_le_mul_of_nonneg_left htwo hS
          _ ≤ (rowsS rows : ℝ) / d * (m / 4 ^ L) := by
              apply mul_le_mul_of_nonneg_left _ hS
              exact div_le_div_of_nonneg_right hm (by positivity)
          _ = _ := by push_cast; field_simp
      push_cast at ih
      linarith

/-! ### The assembled bound -/

theorem extraOf_eq : ∀ (cs : List ℕ) (gs : List (List ℕ)),
    (extraOf cs gs : ℝ) = ∑ i ∈ range cs.length, ((gs.getD i []).getD (cs.getD i 0) 0 : ℝ)
  | [], _ => by simp [extraOf]
  | c :: cs, [] => by simp [extraOf]
  | c :: cs, g :: gs => by
    rw [List.length_cons, sum_range_succ', extraOf, Nat.cast_add, extraOf_eq cs gs]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem initTables_getD : ∀ (Cs : List ℕ) (i : ℕ), i < Cs.length →
    (initTables Cs).getD i [] = List.replicate (Cs.getD i 0 + 1) 0
  | [], _, h => absurd h (by simp)
  | c :: Cs, 0, _ => by simp [initTables]
  | c :: Cs, i + 1, h => by
    have := initTables_getD Cs i (by simpa using h)
    simp only [initTables, List.map_cons, List.getD_cons_succ] at this ⊢
    exact this

theorem replicate_getD_zero (n m : ℕ) : (List.replicate n 0).getD m 0 = 0 := by
  rcases lt_or_ge m n with h | h
  · simp [h]
  · have : (List.replicate n 0)[m]? = none := List.getElem?_eq_none (by simpa using h)
    simp [this]

/-- **The finite part of a grid certificate, assembled.** For every truncation index `M ≥ L` and
every selection `sel` in which each part with nonzero tags is selected at most `c_i` times,
`core · W + W ·` (exact capped cost on `J' < M`, started from `J' = 0`) is at most
`base + extra + acc`, where `(u, base, g) = gridCapGo …` from `initial W L` and
`initTables Cs` (`c_i ≤ C_i`), `extra = ∑_i g_i[c_i]`, and `acc` is the truncation bound. -/
theorem grid_total (rows : List CRow) (skip T zs cs Cs : List ℕ) (core W L : ℕ) (hW : 0 < W)
    (hL : 1 ≤ L) (qs : List ℕ) (k : ℕ) (hq : ∀ q ∈ qs, 3 ≤ q)
    (hcs : cs.length = zs.length) (hCs : ∀ i < zs.length, cs.getD i 0 ≤ Cs.getD i 0)
    (hCl : zs.length ≤ Cs.length)
    (hrow : ∀ ρ ∈ rows, ∑ i ∈ range zs.length, ρ.tags.getD i 0 ≤ ρ.r)
    (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < zs.length, keep rows i = true → activeCount skip sel i qs k ≤ cs.getD i 0)
    (M : ℕ) (hM : L ≤ M) :
    (core * W : ℝ) + W * exactCapOn rows skip T zs.length sel (range M) qs k delta0 ≤
      ((gridCapGo rows skip T zs qs k (initial W L) (core * W) (initTables Cs)).2.1 : ℝ) +
      (extraOf cs (gridCapGo rows skip T zs qs k (initial W L) (core * W) (initTables Cs)).2.2 : ℝ) +
      ((truncGo (rowsS rows) L W skip T qs k W 0).2 : ℝ) := by
  set sel' : ℕ → ℕ → Bool := fun i k => sel i k && keep rows i
  rw [exactCapOn_keep, exactCapOn_split _ _ _ _ _ L M hM]
  have hq2 : ∀ q ∈ qs, 2 ≤ q := fun q h => by have := hq q h; omega
  have hδ : ∀ j, 0 ≤ delta0 j := fun j => by unfold delta0; split_ifs <;> norm_num
  have hWR : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  -- the retained part
  have hA := gridCapGo_sound rows skip T zs cs sel' qs k (initial W L) (core * W)
    (initTables Cs) (fun j => (W : ℝ) * delta0 j) hq2
    (by
      intro i hi
      cases i with
      | zero => simp [initial, delta0]
      | succ i =>
        simp only [delta0, if_neg (Nat.succ_ne_zero i), mul_zero]
        exact Nat.cast_nonneg _)
    (by
      intro i hi
      rw [initTables_getD Cs i (by omega), List.length_replicate]
      have := hCs i hi; omega)
    (by
      intro i hi
      rw [activeCount_keep]
      split_ifs with hk
      · exact hsel i hi hk
      · exact Nat.zero_le _)
  rw [initial_length W L hL, exactCapOn_smul] at hA
  have h0 : ∑ i ∈ range zs.length, ((((initTables Cs).getD i []).getD
      (cs.getD i 0 - activeCount skip sel' i qs k) 0 : ℕ) : ℝ) = 0 := by
    apply sum_eq_zero; intro i hi
    rw [initTables_getD Cs i (by have := mem_range.mp hi; omega), replicate_getD_zero]; simp
  rw [h0, add_zero] at hA
  -- the truncated part
  have hB := trunc_sound rows skip T zs.length sel' L M W (by omega) hrow qs k W 0
    (fun j => (W : ℝ) * delta0 j) hq (fun j => mul_nonneg hWR (hδ j))
    (by
      rw [sum_eq_single_of_mem 0 (by simp; omega)]
      · simp [delta0]
      · intro j _ hj; simp [delta0, hj])
  rw [exactCapOn_smul] at hB
  rw [extraOf_eq, hcs]
  push_cast at hA hB ⊢
  nlinarith


/-! ### Splitting runs into chunks -/

theorem gridCapGo_append (rows : List CRow) (skip T zs : List ℕ) :
    ∀ (qs₁ qs₂ : List ℕ) (k : ℕ) (u : List ℕ) (base : ℕ) (gs : List (List ℕ)),
      gridCapGo rows skip T zs (qs₁ ++ qs₂) k u base gs =
        gridCapGo rows skip T zs qs₂ (k + qs₁.length)
          (gridCapGo rows skip T zs qs₁ k u base gs).1
          (gridCapGo rows skip T zs qs₁ k u base gs).2.1
          (gridCapGo rows skip T zs qs₁ k u base gs).2.2
  | [], _, _, _, _, _ => by simp [gridCapGo]
  | q :: qs, qs₂, k, u, base, gs => by
    have e : k + (q :: qs).length = k + 1 + qs.length := by simp; omega
    rw [e, List.cons_append]
    by_cases hs : q ∈ skip
    · simp only [gridCapGo, if_pos hs]
      exact gridCapGo_append rows skip T zs qs qs₂ (k + 1) u base gs
    · simp only [gridCapGo, if_neg hs, force_eq, rowsGo_eq, forceLL_eq, forceList_eq]
      exact gridCapGo_append rows skip T zs qs qs₂ (k + 1) _ _ _

/-- Chaining two chunks given as explicit equations. -/
theorem gridCapGo_chain (rows : List CRow) (skip T zs : List ℕ) (qs₁ qs₂ : List ℕ) (k k' : ℕ)
    (hk : k + qs₁.length = k') (s₀ s₁ s₂ : State)
    (h₁ : gridCapGo rows skip T zs qs₁ k s₀.1 s₀.2.1 s₀.2.2 = s₁)
    (h₂ : gridCapGo rows skip T zs qs₂ k' s₁.1 s₁.2.1 s₁.2.2 = s₂) :
    gridCapGo rows skip T zs (qs₁ ++ qs₂) k s₀.1 s₀.2.1 s₀.2.2 = s₂ := by
  rw [gridCapGo_append, h₁, hk, h₂]

theorem truncGo_append (S L W : ℕ) (skip T : List ℕ) :
    ∀ (qs₁ qs₂ : List ℕ) (k m acc : ℕ),
      truncGo S L W skip T (qs₁ ++ qs₂) k m acc =
        truncGo S L W skip T qs₂ (k + qs₁.length)
          (truncGo S L W skip T qs₁ k m acc).1 (truncGo S L W skip T qs₁ k m acc).2
  | [], _, _, _, _ => by simp [truncGo]
  | q :: qs, qs₂, k, m, acc => by
    have e : k + (q :: qs).length = k + 1 + qs.length := by simp; omega
    rw [e, List.cons_append]
    by_cases hs : q ∈ skip
    · simp only [truncGo, if_pos hs]
      exact truncGo_append S L W skip T qs qs₂ (k + 1) m acc
    · simp only [truncGo, if_neg hs, force_eq]
      exact truncGo_append S L W skip T qs qs₂ (k + 1) _ _

theorem truncGo_chain (S L W : ℕ) (skip T : List ℕ) (qs₁ qs₂ : List ℕ) (k k' : ℕ)
    (hk : k + qs₁.length = k') (s₀ s₁ s₂ : ℕ × ℕ)
    (h₁ : truncGo S L W skip T qs₁ k s₀.1 s₀.2 = s₁)
    (h₂ : truncGo S L W skip T qs₂ k' s₁.1 s₁.2 = s₂) :
    truncGo S L W skip T (qs₁ ++ qs₂) k s₀.1 s₀.2 = s₂ := by
  rw [truncGo_append, h₁, hk, h₂]

end GridRun

end NDCS
