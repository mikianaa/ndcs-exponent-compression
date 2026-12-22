/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 5 (`eq:sat`) and Section 8: the saturation program and its soundness

This file writes the function `single()` of `verification/experiments/verify_general.py` in Lean
(`satGo`) and proves it sound against an exact real quantity (`satFull - satDed`), in the same
style as `NDCS.GridRun.gridCapGo_sound`. It is used for the three saturated certificate entries
`5f_saturated`, `7f_saturated` and `7m_sat` (kernel runs in `NDCS/GridSat5f.lean`,
`NDCS/GridSat7f.lean`, `NDCS/GridSat7m.lean`). The combinatorial content of `eq:sat` (why the
deduction is allowed) is in `NDCS/GridSatDeduction.lean`.

## What `single(s, r, m, skip, tails, cap)` computes

At every non-skipped stage `k` (prime `q`, `P`, `t`, `d = 2P - t` as in `GridCert`):

* the full cost `full = ∑_j u_j ((r-1)(2·2^j - t)₊ + (2(1+m)2^j - t)₊)`, `base += ⌈full / d⌉`
  (`u` is the upper full law of `J'`; the two terms are the rows "centre absent" (weight `r - 1`,
  `H = 1`) and "centre present" (weight `1`, `H = 1 + m`), to be divided by `r` at the end);
* the deduction `save = ∑_i marked_i ∑_j rest_j min((2(1+m)2^{i+j} - t)₊, 2m 2^j)`,
  `price = ⌊save / (d W)⌋`. Here `marked` is the **lower** binary law of the number of successes
  among the first `cap` non-skipped stages (the positions put into `Q`) and `rest` the lower binary
  law of the later previous stages. This is `eq:sat` with `i` successes in `Q` and `j` outside;
* the masses are updated: `u ← step(u, 2)`, and the stage goes to `marked` while fewer than `cap`
  stages have been counted, to `rest` afterwards (`step(·, 0)`, binary lower).

Finally the `cap` largest prices are *not* applied ("leave the largest `|Q|` deductions unapplied
to allow for the stages `q ∈ Q`"): the value is `base - (∑ prices - top_cap(prices))`, then
continuation, normalisation by `r` and `EPS`.

## The Lean program

`satGo` keeps the state `(u, marked, rest, cnt, base, tot, g)`: `tot` is the sum of all prices and
`g` the table of `GridRun.dpStep` (`g_c` = the sum of the `c` largest prices so far). The finite
part of `single()` is `base - tot + g_cap`. Every number is forced (`CertStep.force`, `forceList`),
and the rows of `marked` with mass zero are skipped (`ifZero`), which does not change the value:
`marked` has at most `cap + 1` nonzero entries, so a stage costs `O((cap + 1) · L)` products.

## The exact quantity and soundness

* `satFull … s qs k v` is `GridRun.exactCapOn` for the two rows `satRows (r-1) m` without capped
  parts: the exact (real) sum over the stages of `∑_rows w ∑_{j ∈ s} v_j (2h 2^j - t)₊ / d`, along
  the exact convolutions of the stage laws `lawPt`.
* `satDed … excl qs k cnt M R` is the exact deduction: at every non-skipped stage with
  `excl k = false`, `dedAt = ∑_{i,j < n} M_i R_j min((2(1+m)2^{i+j} - t)₊, 2m 2^j) / d`, where `M`, `R`
  are the exact binary laws (`binPt a_k`, `a_k = 2P/(qd)`) of the first `cap` and of the later
  previous non-skipped stages. `excl` marks the stages where the deduction is *not* applied; it may
  be any selection of at most `cap` non-skipped stages.
* `satGo_sound`: from dominated masses (`v ≤ u` above, `marked ≤ M`, `rest ≤ R` below),
  `base + satFull - satDed / W + g[cap - #excl] + tot_out ≤ base_out + g_out[cap] + tot`.
* `sat_total`: from `initial` and the point mass at `0`, for all `M ≥ L` and every `excl` with at
  most `cap` excluded stages,
  `W · (satFull (range M) - satDed) ≤ base - tot + g_cap + acc`, where `acc` is the truncation term
  of `GridRun.truncGo` (the full law beyond `J' ≥ L`).

How the exact quantity bounds the probability of coverage in a saturated case (the conditioning on
the centre, `Q` filling the digits, the exchange argument placing the most probable positions in
`Q`) is the content of `eq:sat`; the pieces proved in Lean are in `NDCS/GridSatDeduction.lean`.
`satGo_sound` itself makes no claim about that step: it says that the program bounds the exact
quantity written above.
-/
import NDCS.GridRun

namespace NDCS

namespace GridSat

open Finset CertStep GridCert GridRun

/-! ### Program pieces -/

/-- `acc + ∑_j z_j (r1 (v1 2^j - t) + (v2 2^j - t))` (truncated subtraction). Called with
`v1 = 2`, `v2 = 2(1+m)`: the `full` of `single()`. -/
def fullAcc (t r1 : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, acc => acc
  | z :: zs, v1, v2, acc =>
    force (acc + z * (r1 * (v1 - t) + (v2 - t))) fun acc' =>
    force (2 * v1) fun v1' => force (2 * v2) fun v2' => fullAcc t r1 zs v1' v2' acc'

/-- `acc + ∑_j z_j min(v 2^j - t, w 2^j)`: the inner sum of `save` over `rest`. -/
def saveRow (t : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, acc => acc
  | z :: zs, v, w, acc =>
    force (acc + z * min (v - t) w) fun acc' =>
    force (2 * v) fun v' => force (2 * w) fun w' => saveRow t zs v' w' acc'

/-- `ifZero y a b` is `a` if `y = 0` and `b` otherwise (a `match`, cheap in the kernel). -/
def ifZero {β : Sort _} (y : ℕ) (a b : β) : β :=
  match y with
  | 0 => a
  | _ + 1 => b

theorem ifZero_eq {β : Sort _} (y : ℕ) (a b : β) : ifZero y a b = if y = 0 then a else b := by
  cases y <;> rfl

/-- `acc + ∑_i y_i · saveRow t rest (v 2^i) w 0` over `marked = y`: the `save` of `single()`
(called with `v = 2(1+m)`, `w = 2m`). Rows with `y_i = 0` are skipped. -/
def saveAcc (t w : ℕ) (rs : List ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | y :: ys, v, acc =>
    force (2 * v) fun v' =>
    ifZero y (saveAcc t w rs ys v' acc)
      (force (acc + y * saveRow t rs v w 0) fun acc' => saveAcc t w rs ys v' acc')

/-- The state `(u, marked, rest, counted, base, tot, g)`. -/
abbrev SatState := List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × List ℕ

/-- **The saturation program** (`single()` without the continuation, normalisation and `EPS`).
`r1 = r - 1`; `W` is the scale. -/
def satGo (skip T : List ℕ) (r1 m cap W : ℕ) :
    List ℕ → ℕ → List ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ → SatState
  | [], _, u, mks, rs, cnt, base, tot, g => (u, mks, rs, cnt, base, tot, g)
  | q :: qs, k, u, mks, rs, cnt, base, tot, g =>
    if q ∈ skip then satGo skip T r1 m cap W qs (k + 1) u mks rs cnt base tot g else
    force (stageP q) fun P =>
    force (stageT T k P) fun t =>
    force (2 * P - t) fun d =>
    force (base + cdiv (fullAcc t r1 u 2 (2 * (1 + m)) 0) d) fun base' =>
    force (saveAcc t (2 * m) rs mks (2 * (1 + m)) 0 / (d * W)) fun price =>
    force (tot + price) fun tot' =>
    forceList (dpStep price g) fun g' =>
    forceList (step u q P d 2) fun u' =>
    if cnt < cap then
      forceList (step mks q P d 0) fun mks' =>
      satGo skip T r1 m cap W qs (k + 1) u' mks' rs (cnt + 1) base' tot' g'
    else
      forceList (step rs q P d 0) fun rs' =>
      satGo skip T r1 m cap W qs (k + 1) u' mks rs' cnt base' tot' g'

/-- The finite part of `single()`: `base - (tot - g_cap)`. -/
def satValue (s : SatState) (cap : ℕ) : ℕ := s.2.2.2.2.1 - (s.2.2.2.2.2.1 - s.2.2.2.2.2.2.getD cap 0)

/-! ### The exact quantity -/

/-- The two rows of `single()`: centre absent (weight `r - 1`, `H = 1`) and centre present
(weight `1`, `H = 1 + m`); no capped parts. -/
def satRows (r1 m : ℕ) : List CRow := [⟨r1, 1, 0, []⟩, ⟨1, 1 + m, 0, []⟩]

/-- The exact full cost (no deduction), on the indices `s`. -/
noncomputable def satFull (skip T : List ℕ) (r1 m : ℕ) (s : Finset ℕ) (qs : List ℕ) (k : ℕ)
    (v : ℕ → ℝ) : ℝ :=
  exactCapOn (satRows r1 m) skip T 0 (fun _ _ => false) s qs k v

/-- The deduction factor of `eq:sat`, times `d`: `min((2(1+m)2^{i+j} - t)₊, 2m 2^j)`. -/
noncomputable def cmin (t m i j : ℕ) : ℝ :=
  min (pos (2 * (1 + (m : ℝ)) * 2 ^ (i + j) - t)) (2 * m * 2 ^ j)

theorem cmin_nonneg (t m i j : ℕ) : 0 ≤ cmin t m i j :=
  le_min (pos_nonneg _) (by positivity)

/-- The exact deduction at one stage: `∑_{i,j < n} M_i R_j cmin / d`. -/
noncomputable def dedAt (t d m n : ℕ) (Mv Rv : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range n, ∑ j ∈ range n, Mv i * Rv j * cmin t m i j) / d

/-- The success probability `a_k = 2P / (q d)` of the stage. -/
noncomputable def binA (T : List ℕ) (k q : ℕ) : ℝ := (2 * stageP q : ℝ) / (q * stageD T k q)

/-- **The exact deduction** over the stages not in `excl`: the first `cap` non-skipped stages are
convolved into `M` (the positions of `Q`), the later ones into `R`. -/
noncomputable def satDed (skip T : List ℕ) (m cap n : ℕ) (excl : ℕ → Bool) :
    List ℕ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | [], _, _, _, _ => 0
  | q :: qs, k, cnt, Mv, Rv =>
    if q ∈ skip then satDed skip T m cap n excl qs (k + 1) cnt Mv Rv else
    (if excl k then 0 else dedAt (stageT T k (stageP q)) (stageD T k q) m n Mv Rv) +
    (if cnt < cap then
      satDed skip T m cap n excl qs (k + 1) (cnt + 1) (conv (binPt (binA T k q)) Mv) Rv
    else satDed skip T m cap n excl qs (k + 1) cnt Mv (conv (binPt (binA T k q)) Rv))

/-- The number of non-skipped stages with `excl k` (deduction not applied). -/
def exclCount (skip : List ℕ) (excl : ℕ → Bool) (qs : List ℕ) (k : ℕ) : ℕ :=
  activeCount skip (fun _ k => excl k) 0 qs k

/-! ### Specifications of the pieces -/

theorem fullAcc_eq (t r1 : ℕ) : ∀ (l : List ℕ) (v1 v2 acc : ℕ),
    fullAcc t r1 l v1 v2 acc = acc + ∑ j ∈ range l.length,
      l.getD j 0 * (r1 * (v1 * 2 ^ j - t) + (v2 * 2 ^ j - t))
  | [], _, _, _ => by simp [fullAcc]
  | z :: zs, v1, v2, acc => by
    simp only [fullAcc, force_eq, fullAcc_eq t r1 zs, List.length_cons, sum_range_succ',
      List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    have : ∀ j ∈ range zs.length, zs.getD j 0 * (r1 * (2 * v1 * 2 ^ j - t) + (2 * v2 * 2 ^ j - t))
        = zs.getD j 0 * (r1 * (v1 * 2 ^ (j + 1) - t) + (v2 * 2 ^ (j + 1) - t)) := by
      intro j _; rw [pow_succ]; ring_nf
    rw [sum_congr rfl this]; ring

theorem saveRow_eq (t : ℕ) : ∀ (l : List ℕ) (v w acc : ℕ),
    saveRow t l v w acc = acc + ∑ j ∈ range l.length, l.getD j 0 * min (v * 2 ^ j - t) (w * 2 ^ j)
  | [], _, _, _ => by simp [saveRow]
  | z :: zs, v, w, acc => by
    simp only [saveRow, force_eq, saveRow_eq t zs, List.length_cons, sum_range_succ',
      List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    have : ∀ j ∈ range zs.length, zs.getD j 0 * min (2 * v * 2 ^ j - t) (2 * w * 2 ^ j)
        = zs.getD j 0 * min (v * 2 ^ (j + 1) - t) (w * 2 ^ (j + 1)) := by
      intro j _; rw [pow_succ]; ring_nf
    rw [sum_congr rfl this]; ring

theorem saveAcc_eq (t w : ℕ) (rs : List ℕ) : ∀ (l : List ℕ) (v acc : ℕ),
    saveAcc t w rs l v acc = acc + ∑ i ∈ range l.length, l.getD i 0 * saveRow t rs (v * 2 ^ i) w 0
  | [], _, _ => by simp [saveAcc]
  | y :: ys, v, acc => by
    simp only [saveAcc, force_eq, ifZero_eq, List.length_cons, sum_range_succ',
      List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    have : ∀ i ∈ range ys.length, ys.getD i 0 * saveRow t rs (2 * v * 2 ^ i) w 0
        = ys.getD i 0 * saveRow t rs (v * 2 ^ (i + 1)) w 0 := by
      intro i _; rw [pow_succ]; ring_nf
    split_ifs with hy
    · rw [saveAcc_eq t w rs ys, sum_congr rfl this, hy]; ring
    · rw [saveAcc_eq t w rs ys, sum_congr rfl this]; ring

/-- The cast of the integer deduction factor is `cmin`. -/
theorem cmin_cast (t m i j : ℕ) :
    ((min (2 * (1 + m) * 2 ^ i * 2 ^ j - t) (2 * m * 2 ^ j) : ℕ) : ℝ) = cmin t m i j := by
  unfold cmin
  rw [Nat.cast_min, natSub_cast']
  push_cast
  rw [pow_add]
  ring_nf

/-- The program's price is below the exact deduction divided by the scale. -/
theorem price_le (t d m W : ℕ) (hd : 0 < d) (hW : 0 < W) (mks rs : List ℕ) (n : ℕ)
    (hmks : mks.length = n) (hrs : rs.length = n) (Mv Rv : ℕ → ℝ)
    (hM : ∀ i < mks.length, (mks.getD i 0 : ℝ) ≤ Mv i)
    (hR : ∀ j < rs.length, (rs.getD j 0 : ℝ) ≤ Rv j) :
    ((saveAcc t (2 * m) rs mks (2 * (1 + m)) 0 / (d * W) : ℕ) : ℝ) ≤ dedAt t d m n Mv Rv / W := by
  refine le_trans (div_le_real _ _) ?_
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  rw [saveAcc_eq, zero_add]
  have key : ((∑ i ∈ range mks.length, mks.getD i 0 * saveRow t rs (2 * (1 + m) * 2 ^ i) (2 * m) 0
      : ℕ) : ℝ) ≤ ∑ i ∈ range n, ∑ j ∈ range n, Mv i * Rv j * cmin t m i j := by
    push_cast
    rw [hmks]
    apply sum_le_sum
    intro i hi
    have hi' : i < mks.length := by rw [hmks]; exact mem_range.mp hi
    rw [saveRow_eq, zero_add, hrs]
    push_cast
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hj' : j < rs.length := by rw [hrs]; exact mem_range.mp hj
    have hc := cmin_cast t m i j
    push_cast at hc
    rw [hc]
    have h1 := hM i hi'
    have h2 := hR j hj'
    have h0 : (0 : ℝ) ≤ (mks.getD i 0 : ℝ) := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ (rs.getD j 0 : ℝ) := Nat.cast_nonneg _
    have hcm := cmin_nonneg t m i j
    have : (mks.getD i 0 : ℝ) * (rs.getD j 0 : ℝ) ≤ Mv i * Rv j :=
      mul_le_mul h1 h2 h0' (le_trans h0 h1)
    calc (mks.getD i 0 : ℝ) * ((rs.getD j 0 : ℝ) * cmin t m i j)
        = ((mks.getD i 0 : ℝ) * (rs.getD j 0 : ℝ)) * cmin t m i j := by ring
      _ ≤ Mv i * Rv j * cmin t m i j := mul_le_mul_of_nonneg_right this hcm
  unfold dedAt
  rw [div_div, Nat.cast_mul]
  exact div_le_div_of_nonneg_right key (by positivity)

/-- The full cost of one stage is below `⌈full / d⌉`. -/
theorem full_le (u : List ℕ) (v : ℕ → ℝ) (hv : ∀ i < u.length, v i ≤ u.getD i 0)
    (t d r1 m : ℕ) (hd : 0 < d) :
    rowsExactOn ((satRows r1 m).map CRow.toRow) t d (range u.length) v ≤
      (cdiv (fullAcc t r1 u 2 (2 * (1 + m)) 0) d : ℝ) := by
  refine le_trans ?_ (le_cdiv _ _ hd)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [fullAcc_eq, zero_add]
  simp only [rowsExactOn, satRows, CRow.toRow, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Nat.cast_one, one_mul]
  push_cast
  rw [mul_sum, ← sum_add_distrib, sum_div]
  apply sum_le_sum
  intro j hj
  have hvj := hv j (mem_range.mp hj)
  have r1e : rowPhi t d 0 1 j = pos ((2 * 2 ^ j : ℕ) - (t : ℝ)) / d := by
    unfold rowPhi; push_cast; ring_nf
  have r2e : rowPhi t d 0 (1 + m) j = pos ((2 * (1 + m) * 2 ^ j : ℕ) - (t : ℝ)) / d := by
    unfold rowPhi; push_cast; ring_nf
  rw [r1e, r2e, natSub_cast', natSub_cast']
  have hp1 := pos_nonneg ((2 * 2 ^ j : ℕ) - (t : ℝ))
  have hp2 := pos_nonneg ((2 * (1 + m) * 2 ^ j : ℕ) - (t : ℝ))
  generalize pos ((2 * 2 ^ j : ℕ) - (t : ℝ)) = X at hp1 ⊢
  generalize pos ((2 * (1 + m) * 2 ^ j : ℕ) - (t : ℝ)) = Y at hp2 ⊢
  have hr : (0 : ℝ) ≤ r1 := Nat.cast_nonneg _
  have hXY : 0 ≤ (r1 : ℝ) * X + Y := by positivity
  calc (r1 : ℝ) * (v j * (X / d)) + v j * (Y / d) = v j * ((r1 * X + Y)) / d := by ring
    _ ≤ (u.getD j 0 : ℝ) * (r1 * X + Y) / d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvj hXY) hdR.le

/-! ### Soundness -/

theorem binA_bounds (T : List ℕ) (k q : ℕ) (hq : 2 ≤ q) :
    0 ≤ binA T k q ∧ binA T k q ≤ 1 := by
  obtain ⟨hd, hx⟩ := stage_ok T k q hq
  have hyR : (0 : ℝ) < (q : ℝ) * stageD T k q := by
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have : (0 : ℝ) < stageD T k q := by exact_mod_cast hd
    positivity
  refine ⟨by unfold binA; positivity, ?_⟩
  unfold binA
  rw [div_le_one hyR]; exact_mod_cast hx

theorem conv_bin_nonneg (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j)
    (j : ℕ) : 0 ≤ conv (binPt a) v j :=
  conv_nonneg _ v (binPt_nonneg a h0 h1) hv j

/-- **Soundness of the saturation program.** If the exact full masses `v` are dominated by `u`
(from above), the exact binary laws `M`, `R` dominate `marked`, `rest` (from below), the table `g`
has more than `cap` entries, and at most `cap` non-skipped stages are excluded, then
`base + satFull - satDed / W + g[cap - #excl] + tot_out ≤ base_out + g_out[cap] + tot`. -/
theorem satGo_sound (skip T : List ℕ) (r1 m cap W n : ℕ) (hW : 0 < W) (excl : ℕ → Bool) :
    ∀ (qs : List ℕ) (k : ℕ) (u mks rs : List ℕ) (cnt base tot : ℕ) (g : List ℕ)
      (v Mv Rv : ℕ → ℝ),
      (∀ q ∈ qs, 2 ≤ q) →
      (∀ i < u.length, v i ≤ u.getD i 0) →
      mks.length = n → rs.length = n →
      (∀ i < mks.length, (mks.getD i 0 : ℝ) ≤ Mv i) → (∀ i, 0 ≤ Mv i) →
      (∀ j < rs.length, (rs.getD j 0 : ℝ) ≤ Rv j) → (∀ j, 0 ≤ Rv j) →
      cap < g.length →
      exclCount skip excl qs k ≤ cap →
      (base : ℝ) + satFull skip T r1 m (range u.length) qs k v -
          satDed skip T m cap n excl qs k cnt Mv Rv / W +
          (g.getD (cap - exclCount skip excl qs k) 0 : ℝ) +
          ((satGo skip T r1 m cap W qs k u mks rs cnt base tot g).2.2.2.2.2.1 : ℝ)
        ≤ ((satGo skip T r1 m cap W qs k u mks rs cnt base tot g).2.2.2.2.1 : ℝ) +
          ((satGo skip T r1 m cap W qs k u mks rs cnt base tot g).2.2.2.2.2.2.getD cap 0 : ℝ) +
          (tot : ℝ)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [satFull, exactCapOn, satDed, satGo, exclCount, activeCount]
  | q :: qs, k, u, mks, rs, cnt, base, tot, g, v, Mv, Rv, hq, hv, hmks, hrs, hM, hM0, hR, hR0, hg,
      hex => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    by_cases hs : q ∈ skip
    · have hex' : exclCount skip excl qs (k + 1) ≤ cap := by
        have := hex; simp only [exclCount, activeCount, if_pos hs, zero_add] at this; exact this
      have ih := satGo_sound skip T r1 m cap W n hW excl qs (k + 1) u mks rs cnt base tot g v Mv Rv
        hqs hv hmks hrs hM hM0 hR hR0 hg hex'
      simp only [satFull, exactCapOn, satDed, satGo, exclCount, activeCount, if_pos hs,
        zero_add] at ih ⊢
      exact ih
    · obtain ⟨hd, hx⟩ := stage_ok T k q hq0
      have hd' : 2 * stageP q - stageT T k (stageP q) = stageD T k q := rfl
      have hexk : exclCount skip excl (q :: qs) k =
          (if excl k = true then 1 else 0) + exclCount skip excl qs (k + 1) := by
        simp only [exclCount, activeCount, if_neg hs]
      rw [hexk]
      simp only [satFull, exactCapOn, satDed, satGo, if_neg hs, force_eq, forceList_eq, hd',
        range_zero, sum_empty, add_zero]
      have hy : 0 < q * stageD T k q := Nat.mul_pos (by omega) hd
      obtain ⟨ha0, ha1⟩ := binA_bounds T k q hq0
      have hconvM : ∀ j, 0 ≤ conv (binPt (binA T k q)) Mv j :=
        conv_bin_nonneg _ ha0 ha1 Mv hM0
      have hconvR : ∀ j, 0 ≤ conv (binPt (binA T k q)) Rv j :=
        conv_bin_nonneg _ ha0 ha1 Rv hR0
      set t := stageT T k (stageP q)
      set d := stageD T k q
      set price := saveAcc t (2 * m) rs mks (2 * (1 + m)) 0 / (d * W)
      set base' := base + cdiv (fullAcc t r1 u 2 (2 * (1 + m)) 0) d
      set g' := dpStep price g
      set u' := step u q (stageP q) d 2
      have hlen : u'.length = u.length := step_length _ _ _ _ _
      have hv' : ∀ i < u'.length, conv (lawPt q (stageP q) d) v i ≤ u'.getD i 0 := by
        intro i hi
        rw [hlen] at hi
        exact step_dominates q (stageP q) d hq0 hd hx u v hv i hi
      have hg' : cap < g'.length := by rw [dpStep_length]; exact hg
      have hcnt := hex
      simp only [exclCount, activeCount, if_neg hs] at hcnt
      have hex' : exclCount skip excl qs (k + 1) ≤ cap := by unfold exclCount; omega
      have hfull := full_le u v hv t d r1 m hd
      have hb' : (base' : ℝ) = (base : ℝ) + (cdiv (fullAcc t r1 u 2 (2 * (1 + m)) 0) d : ℕ) :=
        Nat.cast_add _ _
      have hprice : (price : ℝ) ≤ dedAt t d m n Mv Rv / W :=
        price_le t d m W hd hW mks rs n hmks hrs Mv Rv hM hR
      have hbinA : binA T k q = (2 * (stageP q : ℝ)) / (q * d) := rfl
      -- the table
      have htab : (g.getD (cap - ((if excl k = true then 1 else 0) +
            exclCount skip excl qs (k + 1))) 0 : ℝ) +
          (if excl k = true then (price : ℝ) else 0) ≤
          (g'.getD (cap - exclCount skip excl qs (k + 1)) 0 : ℝ) := by
        by_cases he : excl k = true
        · rw [if_pos he] at hcnt ⊢
          rw [if_pos he]
          have hm' : cap - exclCount skip excl qs (k + 1) =
              (cap - (1 + exclCount skip excl qs (k + 1))) + 1 := by unfold exclCount; omega
          rw [hm']
          have := dpStep_succ price g (cap - (1 + exclCount skip excl qs (k + 1))) (by omega)
          exact_mod_cast this
        · simp only [Bool.not_eq_true] at he
          simp only [he, Bool.false_eq_true, if_false, zero_add, add_zero]
          exact_mod_cast dpStep_mono _ _ _
      -- the deduction at this stage
      have hded : (price : ℝ) - (if excl k = true then 0 else dedAt t d m n Mv Rv) / W ≤
          (if excl k = true then (price : ℝ) else 0) := by
        by_cases he : excl k = true
        · simp [he]
        · simp only [Bool.not_eq_true] at he
          simp only [he, Bool.false_eq_true, if_false]
          linarith
      by_cases hc : cnt < cap
      · set mks' := step mks q (stageP q) d 0
        have hmks' : mks'.length = n := by rw [step_length]; exact hmks
        have hM' : ∀ i < mks'.length, (mks'.getD i 0 : ℝ) ≤ conv (binPt (binA T k q)) Mv i := by
          intro i hi
          rw [step_length] at hi
          rw [hbinA]
          exact step_zero_dominated q (stageP q) d hy hx mks Mv hM i hi
        have ih := satGo_sound skip T r1 m cap W n hW excl qs (k + 1) u' mks' rs (cnt + 1) base'
          (tot + price) g' _ _ Rv hqs hv' hmks' hrs hM' hconvM hR hR0 hg' hex'
        rw [hlen] at ih
        simp only [if_pos hc]
        simp only [satFull] at ih
        push_cast at ih ⊢
        rw [add_div]
        linarith
      · set rs' := step rs q (stageP q) d 0
        have hrs' : rs'.length = n := by rw [step_length]; exact hrs
        have hR' : ∀ j < rs'.length, (rs'.getD j 0 : ℝ) ≤ conv (binPt (binA T k q)) Rv j := by
          intro j hj
          rw [step_length] at hj
          rw [hbinA]
          exact step_zero_dominated q (stageP q) d hy hx rs Rv hR j hj
        have ih := satGo_sound skip T r1 m cap W n hW excl qs (k + 1) u' mks rs' cnt base'
          (tot + price) g' _ Mv _ hqs hv' hmks hrs' hM hM0 hR' hconvR hg' hex'
        rw [hlen] at ih
        simp only [if_neg hc]
        simp only [satFull] at ih
        push_cast at ih ⊢
        rw [add_div]
        linarith

/-! ### Linearity of the exact deduction -/

theorem dedAt_smul (t d m n : ℕ) (Mv Rv : ℕ → ℝ) (c c' : ℝ) :
    dedAt t d m n (fun i => c * Mv i) (fun j => c' * Rv j) = c * c' * dedAt t d m n Mv Rv := by
  unfold dedAt
  rw [mul_div_assoc', mul_sum]
  congr 1
  apply sum_congr rfl; intro i _
  rw [mul_sum]
  apply sum_congr rfl; intro j _
  ring

theorem satDed_smul (skip T : List ℕ) (m cap n : ℕ) (excl : ℕ → Bool) (c c' : ℝ) :
    ∀ (qs : List ℕ) (k cnt : ℕ) (Mv Rv : ℕ → ℝ),
      satDed skip T m cap n excl qs k cnt (fun i => c * Mv i) (fun j => c' * Rv j) =
        c * c' * satDed skip T m cap n excl qs k cnt Mv Rv
  | [], _, _, _, _ => by simp [satDed]
  | q :: qs, k, cnt, Mv, Rv => by
    simp only [satDed]
    split_ifs
    · exact satDed_smul skip T m cap n excl c c' qs (k + 1) cnt Mv Rv
    · have h : conv (binPt (binA T k q)) (fun i => c * Mv i) =
          fun j => c * conv (binPt (binA T k q)) Mv j := by funext j; exact conv_smul _ _ _ _
      rw [h, satDed_smul skip T m cap n excl c c' qs (k + 1)]; ring
    · have h : conv (binPt (binA T k q)) (fun i => c' * Rv i) =
          fun j => c' * conv (binPt (binA T k q)) Rv j := by funext j; exact conv_smul _ _ _ _
      rw [h, satDed_smul skip T m cap n excl c c' qs (k + 1)]; ring
    · rw [dedAt_smul]
      have h : conv (binPt (binA T k q)) (fun i => c * Mv i) =
          fun j => c * conv (binPt (binA T k q)) Mv j := by funext j; exact conv_smul _ _ _ _
      rw [h, satDed_smul skip T m cap n excl c c' qs (k + 1)]; ring
    · rw [dedAt_smul]
      have h : conv (binPt (binA T k q)) (fun i => c' * Rv i) =
          fun j => c' * conv (binPt (binA T k q)) Rv j := by funext j; exact conv_smul _ _ _ _
      rw [h, satDed_smul skip T m cap n excl c c' qs (k + 1)]; ring

/-! ### The assembled bound -/

/-- **The finite part of a saturated certificate, assembled.** Run `satGo` from `initial W L`
(for the full law, `marked` and `rest`), `counted = base = tot = 0` and the zero table of length
`cap + 1`. For every truncation `M ≥ L` and every selection `excl` of at most `cap` non-skipped
stages at which the deduction is not applied,
`W · (satFull (range M) - satDed) ≤ base - tot + g_cap + acc`
(laws started at the point mass `δ₀`; `acc` is the truncation term for the full law at
`J' ≥ L`). The right side without `acc` is the finite part `base - (∑ prices - top_cap)` of
`single()`. -/
theorem sat_total (skip T : List ℕ) (r1 m cap W L : ℕ) (hW : 0 < W) (hL : 1 ≤ L)
    (qs : List ℕ) (k : ℕ) (hq : ∀ q ∈ qs, 3 ≤ q) (excl : ℕ → Bool)
    (hex : exclCount skip excl qs k ≤ cap) (M : ℕ) (hM : L ≤ M) :
    (W : ℝ) * (satFull skip T r1 m (range M) qs k delta0 -
        satDed skip T m cap L excl qs k 0 delta0 delta0) ≤
      ((satGo skip T r1 m cap W qs k (initial W L) (initial W L) (initial W L) 0 0 0
          (List.replicate (cap + 1) 0)).2.2.2.2.1 : ℝ) -
        ((satGo skip T r1 m cap W qs k (initial W L) (initial W L) (initial W L) 0 0 0
          (List.replicate (cap + 1) 0)).2.2.2.2.2.1 : ℝ) +
        ((satGo skip T r1 m cap W qs k (initial W L) (initial W L) (initial W L) 0 0 0
          (List.replicate (cap + 1) 0)).2.2.2.2.2.2.getD cap 0 : ℝ) +
        ((truncGo (rowsS (satRows r1 m)) L W skip T qs k W 0).2 : ℝ) := by
  have hq2 : ∀ q ∈ qs, 2 ≤ q := fun q h => by have := hq q h; omega
  have hδ : ∀ j, 0 ≤ delta0 j := fun j => by unfold delta0; split_ifs <;> norm_num
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hlen := initial_length W L hL
  have hdom : ∀ i < (initial W L).length, (fun j => (W : ℝ) * delta0 j) i ≤
      (((initial W L).getD i 0 : ℕ) : ℝ) := by
    intro i _
    cases i with
    | zero => simp [initial, delta0]
    | succ i =>
      simp only [delta0, if_neg (Nat.succ_ne_zero i), mul_zero]
      exact Nat.cast_nonneg _
  have hdom' : ∀ i < (initial W L).length, (((initial W L).getD i 0 : ℕ) : ℝ) ≤
      (fun j => (W : ℝ) * delta0 j) i := by
    intro i hi
    cases i with
    | zero => simp [initial, delta0]
    | succ i =>
      simp only [delta0, if_neg (Nat.succ_ne_zero i), mul_zero]
      have : (initial W L).getD (i + 1) 0 = 0 := by
        simp only [initial, List.getD_cons_succ]
        exact replicate_getD_zero _ _
      rw [this]; simp
  have h0 : ∀ j, 0 ≤ (fun j => (W : ℝ) * delta0 j) j := fun j => mul_nonneg hWR.le (hδ j)
  have hA := satGo_sound skip T r1 m cap W L hW excl qs k (initial W L) (initial W L)
    (initial W L) 0 0 0 (List.replicate (cap + 1) 0) (fun j => (W : ℝ) * delta0 j)
    (fun j => (W : ℝ) * delta0 j) (fun j => (W : ℝ) * delta0 j) hq2 hdom hlen hlen hdom' h0
    hdom' h0 (by simp) hex
  rw [replicate_getD_zero, hlen] at hA
  unfold satFull at hA ⊢
  rw [exactCapOn_smul, satDed_smul] at hA
  have hB := trunc_sound (satRows r1 m) skip T 0 (fun _ _ => false) L M W hW
    (by intro ρ _; simp) qs k W 0 (fun j => (W : ℝ) * delta0 j) hq h0
    (by
      rw [sum_eq_single_of_mem 0 (by simp; omega)]
      · simp [delta0]
      · intro j _ hj; simp [delta0, hj])
  rw [exactCapOn_smul] at hB
  rw [exactCapOn_split _ _ _ _ _ L M hM]
  have e : (W : ℝ) * W * satDed skip T m cap L excl qs k 0 delta0 delta0 / W =
      W * satDed skip T m cap L excl qs k 0 delta0 delta0 := by field_simp
  rw [e] at hA
  push_cast at hA hB ⊢
  nlinarith

/-! ### Splitting runs into chunks -/

theorem satGo_append (skip T : List ℕ) (r1 m cap W : ℕ) :
    ∀ (qs₁ qs₂ : List ℕ) (k : ℕ) (u mks rs : List ℕ) (cnt base tot : ℕ) (g : List ℕ),
      satGo skip T r1 m cap W (qs₁ ++ qs₂) k u mks rs cnt base tot g =
        let s := satGo skip T r1 m cap W qs₁ k u mks rs cnt base tot g
        satGo skip T r1 m cap W qs₂ (k + qs₁.length) s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
          s.2.2.2.2.2.1 s.2.2.2.2.2.2
  | [], _, _, _, _, _, _, _, _, _ => by simp [satGo]
  | q :: qs, qs₂, k, u, mks, rs, cnt, base, tot, g => by
    have e : k + (q :: qs).length = k + 1 + qs.length := by simp; omega
    rw [e, List.cons_append]
    by_cases hs : q ∈ skip
    · simp only [satGo, if_pos hs]
      exact satGo_append skip T r1 m cap W qs qs₂ (k + 1) u mks rs cnt base tot g
    · simp only [satGo, if_neg hs, force_eq, forceList_eq]
      split_ifs
      · exact satGo_append skip T r1 m cap W qs qs₂ (k + 1) _ _ _ _ _ _ _
      · exact satGo_append skip T r1 m cap W qs qs₂ (k + 1) _ _ _ _ _ _ _

/-- Chaining two chunks given as explicit equations. -/
theorem satGo_chain (skip T : List ℕ) (r1 m cap W : ℕ) (qs₁ qs₂ : List ℕ) (k k' : ℕ)
    (hk : k + qs₁.length = k') (s₀ s₁ s₂ : SatState)
    (h₁ : satGo skip T r1 m cap W qs₁ k s₀.1 s₀.2.1 s₀.2.2.1 s₀.2.2.2.1 s₀.2.2.2.2.1
      s₀.2.2.2.2.2.1 s₀.2.2.2.2.2.2 = s₁)
    (h₂ : satGo skip T r1 m cap W qs₂ k' s₁.1 s₁.2.1 s₁.2.2.1 s₁.2.2.2.1 s₁.2.2.2.2.1
      s₁.2.2.2.2.2.1 s₁.2.2.2.2.2.2 = s₂) :
    satGo skip T r1 m cap W (qs₁ ++ qs₂) k s₀.1 s₀.2.1 s₀.2.2.1 s₀.2.2.2.1 s₀.2.2.2.2.1
      s₀.2.2.2.2.2.1 s₀.2.2.2.2.2.2 = s₂ := by
  rw [satGo_append, h₁, hk, h₂]

/-! ### The most probable positions

`single()` asserts that every later non-skipped stage has success probability `a_k = 2P/(qd)` at
most that of each of the first `cap` non-skipped stages (the positions put into `Q`). This is the
condition under which the exchange argument of `eq:sat` (`GridSat.exchange_two` in
`NDCS/GridSatDeduction.lean`) puts the
first `cap` positions into `Q`. `mostProbable` is that check, as a Boolean. -/

/-- The pairs `(2P, q d)` (so `a_k = 2P/(qd)`) of the non-skipped stages, in order. -/
def stageXY (skip T : List ℕ) : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | q :: qs, k =>
    if q ∈ skip then stageXY skip T qs (k + 1) else
    (2 * stageP q, q * stageD T k q) :: stageXY skip T qs (k + 1)

/-- Every later stage is at most as probable as each of the first `cap` stages. -/
def mostProbable (cap : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  (l.drop cap).all fun a => (l.take cap).all fun b => a.1 * b.2 ≤ b.1 * a.2

theorem mostProbable_spec (cap : ℕ) (l : List (ℕ × ℕ)) (h : mostProbable cap l = true) :
    ∀ a ∈ l.drop cap, ∀ b ∈ l.take cap, (a.1 : ℝ) / a.2 ≤ (b.1 : ℝ) / b.2 ∨ a.2 = 0 ∨ b.2 = 0 := by
  intro a ha b hb
  unfold mostProbable at h
  rw [List.all_eq_true] at h
  have h1 := h a ha
  rw [List.all_eq_true] at h1
  have h2 := h1 b hb
  simp only [decide_eq_true_eq] at h2
  rcases Nat.eq_zero_or_pos a.2 with ha0 | ha0
  · exact Or.inr (Or.inl ha0)
  rcases Nat.eq_zero_or_pos b.2 with hb0 | hb0
  · exact Or.inr (Or.inr hb0)
  left
  rw [div_le_div_iff₀ (by exact_mod_cast ha0) (by exact_mod_cast hb0)]
  exact_mod_cast h2

end GridSat

end NDCS
