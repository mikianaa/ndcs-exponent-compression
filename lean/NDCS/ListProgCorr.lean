/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6.2: the higher-exponent corrections and the savings of the list program

Besides the dynamic program over roles (`NDCS/ListProg.lean`), `no_singleton` in
`verification/experiments/verify_general.py` accumulates, over the stages, the corrections of
Section 6.2 ("Restoring higher exponents") and the savings of the base pairs `5q^e`:

* `extra = ∑_k ⌈∑_j (f_j - v_j) (8·2^j - 6 - t)₊ / d⌉` and
  `other = ∑_k ⌈∑_j (f_j - v_j) (8·2^j - 6 - 6j - t)₊ / d⌉`, where `f` is the full upper law of
  `J' = ∑ Y` (`step … 2`) and `v` the binary lower law of `T = ∑ I` (`step … 0`); `peak` is the
  largest `inc - alt` of a stage. These are the terms `Δ_0` and `Δ_1` of (6.2) of the paper:
  `φ_q(G_0(j)) = (8·2^j - 6 - t)₊ / d` for `G_0(j) = 4·2^j - 3`, and `G_1(j) = G_0(j) - 3j`.
* `prices`: at stages `k ≥ 4`, `⌊∑_j fifth_j min(2, (4·2^j - t)₊) / (4d)⌋` with `fifth` the binary
  lower law of the successes other than at position `3` (prime `5`); `savings` is the sum of all
  prices except the four largest.
* `star5gain = ∑_{k ≥ 4} ⌊3 ∑_j (fU_j - fB_j) min(6j, (8·2^j - 6 - t)₊) / (4d)⌋` with `fU` the full
  lower law (`full_lower`) and `fB` the binary upper law, both without position `3`: the deduction
  `3/4 (Δ_0 - Δ_1)` with position `5` omitted for a star centred at `5`.

This file writes these loops as kernel-evaluable programs (`deltaGo`, `fifthGo`, `sbtN`) with exact
Python integer semantics (`ceilZ`, floor division on `ℤ`), and proves (with `Δ` truncated at `J < L`
as everywhere in the certificate):

* `deltaRun_sound`: `W ∑_k Δ_0(k) ≤ extra`, `W ∑_k Δ_1(k) ≤ other`, and for every stage `k*`,
  `W (∑_k Δ_1(k) + Δ_0(k*) - Δ_1(k*)) ≤ other + peak` (the "one extra allowance
  `max_q (Δ_0 - Δ_1)`" of the pair rule, which completes at most once).
* `fifthRun_sound`: `star5gain ≤ W ∑_{k ≥ 4} g5(k)` (a deduction may only be smaller than the exact
  one), and for every set `I` of at most four stages (those where a base pair `5q^e` occurs),
  `savings ≤ W ∑_{k ≥ 4, k ∉ I} s(k)`, where `s(k) = E min{2, (4·2^T - t)₊} / (4 D_q)` is the
  deduction of Section 6.2 (`sbt_le_sum_not`: the sum of all but the `m` largest entries is at most
  the sum outside any `m` entries, and it is monotone).

How the corrections combine with the binary costs (convexity, completion of supports, the base pair
argument) is the mathematical content of Section 6.2 and is not formalized here; this file certifies
that the program's numbers bound the paper's displayed quantities.
-/
import NDCS.ListProgSound

namespace NDCS

namespace ListProg

open Finset CertStep GridCert

/-! ### Integer helpers with Python semantics -/

/-- Forces an integer (kernel evaluation strategy only). -/
def forceZ {β : Sort _} (z : ℤ) (k : ℤ → β) : β :=
  match z with
  | .ofNat n => force n fun n' => k (.ofNat n')
  | .negSucc n => force n fun n' => k (.negSucc n')

theorem forceZ_eq {β : Sort _} (z : ℤ) (k : ℤ → β) : forceZ z k = k z := by
  cases z <;> simp [forceZ, force_eq]

/-- `ceil(x, y)` of the Python code (`-(-x // y)`). -/
def ceilZ (x : ℤ) (y : ℕ) : ℤ := -((-x) / (y : ℤ))

theorem le_ceilZ (x : ℤ) (y : ℕ) (hy : 0 < y) : (x : ℝ) / y ≤ (ceilZ x y : ℝ) := by
  have hy' : (y : ℤ) ≠ 0 := by exact_mod_cast hy.ne'
  have h := Int.ediv_mul_le (-x) hy'
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  rw [div_le_iff₀ hyR]
  unfold ceilZ
  have : (((-x) / (y : ℤ) * (y : ℤ) : ℤ) : ℝ) ≤ ((-x : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at this ⊢
  linarith

theorem floorZ_le (x : ℤ) (y : ℕ) (hy : 0 < y) : ((x / (y : ℤ) : ℤ) : ℝ) ≤ (x : ℝ) / y := by
  have hy' : (y : ℤ) ≠ 0 := by exact_mod_cast hy.ne'
  have h := Int.ediv_mul_le x hy'
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  rw [le_div_iff₀ hyR]
  have : ((x / (y : ℤ) * (y : ℤ) : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

/-! ### Weighted sums -/

/-- `acc + ∑_i ((a_i : ℤ) - b_i) · w(pow · 2^i, j + i)`. -/
def dsumGo (w : ℕ → ℕ → ℕ) : List ℕ → List ℕ → ℕ → ℕ → ℤ → ℤ
  | a :: as, b :: bs, j, pw, acc =>
    forceZ (acc + ((a : ℤ) - b) * (w pw j : ℤ)) fun acc' => force (2 * pw) fun pw' =>
      dsumGo w as bs (j + 1) pw' acc'
  | _, _, _, _, acc => acc

/-- `acc + ∑_i a_i · w(pow · 2^i, j + i)`. -/
def wsumGo (w : ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | a :: as, j, pw, acc =>
    force (acc + a * w pw j) fun acc' => force (2 * pw) fun pw' => wsumGo w as (j + 1) pw' acc'
  | [], _, _, acc => acc

theorem dsumGo_eq (w : ℕ → ℕ → ℕ) : ∀ (as bs : List ℕ) (j pw : ℕ) (acc : ℤ),
    as.length = bs.length →
    dsumGo w as bs j pw acc =
      acc + ∑ i ∈ range as.length, ((as.getD i 0 : ℤ) - bs.getD i 0) * (w (pw * 2 ^ i) (j + i) : ℤ)
  | [], _, _, _, acc, _ => by simp [dsumGo]
  | _ :: _, [], _, _, _, h => by simp at h
  | a :: as, b :: bs, j, pw, acc, h => by
    simp only [dsumGo, forceZ_eq, force_eq, List.length_cons] at h ⊢
    rw [dsumGo_eq w as bs (j + 1) (2 * pw) _ (by omega), sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, add_zero]
    have : ∀ i ∈ range as.length, ((as.getD i 0 : ℤ) - bs.getD i 0) * (w (2 * pw * 2 ^ i) (j + 1 + i) : ℤ) =
        ((as.getD i 0 : ℤ) - bs.getD i 0) * (w (pw * 2 ^ (i + 1)) (j + (i + 1)) : ℤ) := by
      intro i _
      rw [show 2 * pw * 2 ^ i = pw * 2 ^ (i + 1) by ring, show j + 1 + i = j + (i + 1) by ring]
    rw [sum_congr rfl this]
    ring

theorem wsumGo_eq (w : ℕ → ℕ → ℕ) : ∀ (as : List ℕ) (j pw acc : ℕ),
    wsumGo w as j pw acc = acc + ∑ i ∈ range as.length, as.getD i 0 * w (pw * 2 ^ i) (j + i)
  | [], _, _, acc => by simp [wsumGo]
  | a :: as, j, pw, acc => by
    simp only [wsumGo, force_eq, List.length_cons]
    rw [wsumGo_eq w as (j + 1) (2 * pw), sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, add_zero]
    have : ∀ i ∈ range as.length, as.getD i 0 * w (2 * pw * 2 ^ i) (j + 1 + i) =
        as.getD i 0 * w (pw * 2 ^ (i + 1)) (j + (i + 1)) := by
      intro i _
      rw [show 2 * pw * 2 ^ i = pw * 2 ^ (i + 1) by ring, show j + 1 + i = j + (i + 1) by ring]
    rw [sum_congr rfl this]
    ring

/-! ### The weights -/

/-- `(8·2^j - 6 - t)₊`: `2 G_0(j) - t`. -/
def w0 (t pw _j : ℕ) : ℕ := 8 * pw - 6 - t

/-- `(8·2^j - 6 - 6j - t)₊`: `2 G_1(j) - t`. -/
def w1 (t pw j : ℕ) : ℕ := 8 * pw - 6 - 6 * j - t

/-- `min(2, (4·2^j - t)₊)`. -/
def wPrice (t pw _j : ℕ) : ℕ := min 2 (4 * pw - t)

/-- `min(6j, (8·2^j - 6 - t)₊)`. -/
def wGain (t pw j : ℕ) : ℕ := min (6 * j) (8 * pw - 6 - t)

/-! ### The programs -/

/-- The loop of `extra`, `other`, `peak` over the primes `qs` from stage `k`. -/
def deltaGo (T : List ℕ) : List ℕ → ℕ → List ℕ → List ℕ → ℤ → ℤ → ℤ → ℤ × ℤ × ℤ
  | [], _, _, _, e, o, p => (e, o, p)
  | q :: qs, k, f, v, e, o, p =>
    force (stageP q) fun P =>
    force (stageT T k P) fun t =>
    force (2 * P - t) fun d =>
    forceZ (ceilZ (dsumGo (w0 t) f v 0 1 0) d) fun inc =>
    forceZ (ceilZ (dsumGo (w1 t) f v 0 1 0) d) fun alt =>
    forceList (step f q P d 2) fun f' =>
    forceList (step v q P d 0) fun v' =>
    deltaGo T qs (k + 1) f' v' (e + inc) (o + alt) (max p (inc - alt))

/-- The loop of `prices` (newest first) and `star5gain` over the primes `qs` from stage `k ≥ 4`. -/
def fifthGo (T : List ℕ) : List ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ → ℤ → List ℕ × ℤ
  | [], _, _, _, _, pr, g => (pr, g)
  | q :: qs, k, fi, fU, fB, pr, g =>
    force (stageP q) fun P =>
    force (stageT T k P) fun t =>
    force (2 * P - t) fun d =>
    force (wsumGo (wPrice t) fi 0 1 0 / (4 * d)) fun price =>
    forceZ (3 * dsumGo (wGain t) fU fB 0 1 0 / ((4 * d : ℕ) : ℤ)) fun gain =>
    forceList (step fi q P d 0) fun fi' =>
    forceList (lowStep fU q P d) fun fU' =>
    forceList (step fB q P d 1) fun fB' =>
    fifthGo T qs (k + 1) fi' fU' fB' (price :: pr) (g + gain)

/-- The sum of all entries but the `m` largest: `D_0(l) = ∑ l`, `D_{m+1}(x :: l) =
min(x + D_{m+1}(l), D_m(l))`. -/
def sbtN : ℕ → List ℕ → ℕ
  | 0, l => l.sum
  | _ + 1, [] => 0
  | m + 1, x :: l => min (x + sbtN (m + 1) l) (sbtN m l)

/-- `(extra, other, peak)` for the primes `qs0` (stages `3, 4, …`). -/
def deltaRun (qs0 T : List ℕ) (W L : ℕ) : ℤ × ℤ × ℤ :=
  deltaGo T qs0 3 (initial W L) (initial W L) 0 0 0

/-- `(prices, star5gain)` for the primes `qs0` (prices at the stages `4, 5, …`). -/
def fifthRun (qs0 T : List ℕ) (W L : ℕ) : List ℕ × ℤ :=
  fifthGo T (qs0.drop 1) 4 (initial W L) (initial W L) (initial W L) [] 0

/-- `savings = sum(sorted(prices, reverse=True)[4:])`. -/
def savings (qs0 T : List ℕ) (W L : ℕ) : ℕ := sbtN 4 (fifthRun qs0 T W L).1

/-! ### The exact laws -/

/-- The law of `J' = ∑ Y` over the positions `a, …, a + n - 1` (full laws `lawPt`). -/
noncomputable def fLaw (qs0 T : List ℕ) (a : ℕ) : ℕ → ℕ → ℝ
  | 0 => delta0
  | n + 1 => conv (lawPt (qAt qs0 (a + n)) (PAt qs0 (a + n)) (dAt qs0 T (a + n))) (fLaw qs0 T a n)

/-- The law of `T = ∑ I` over the positions `a, …, a + n - 1`. -/
noncomputable def bLaw (qs0 T : List ℕ) (a : ℕ) : ℕ → ℕ → ℝ
  | 0 => delta0
  | n + 1 => conv (binPt (probAt qs0 T (a + n))) (bLaw qs0 T a n)

/-- `Δ_ℓ` at stage `k` (truncated at `J < L`), with weight `w0` or `w1`. -/
noncomputable def deltaK (qs0 T : List ℕ) (L : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (k : ℕ) : ℝ :=
  (∑ j ∈ range L, (fLaw qs0 T 3 (k - 3) j - bLaw qs0 T 3 (k - 3) j) * (w (tAt qs0 T k) (2 ^ j) j : ℝ)) /
    dAt qs0 T k

/-- The deduction `s(k) = E min{2, (4·2^T - t)₊} / (4 D_q)`, `T` without position `3`. -/
noncomputable def sK (qs0 T : List ℕ) (L k : ℕ) : ℝ :=
  (∑ j ∈ range L, bLaw qs0 T 4 (k - 4) j * (wPrice (tAt qs0 T k) (2 ^ j) j : ℝ)) / (4 * dAt qs0 T k)

/-- The gain `3/4 (Δ_0 - Δ_1)` without position `3` at stage `k`. -/
noncomputable def g5K (qs0 T : List ℕ) (L k : ℕ) : ℝ :=
  3 * (∑ j ∈ range L, (fLaw qs0 T 4 (k - 4) j - bLaw qs0 T 4 (k - 4) j) *
    (wGain (tAt qs0 T k) (2 ^ j) j : ℝ)) / (4 * dAt qs0 T k)

/-! ### Soundness of the stage terms -/

/-- Upper domination of a law by a list. -/
def DomU (W L : ℕ) (u : List ℕ) (law : ℕ → ℝ) : Prop :=
  u.length = L ∧ ∀ j < L, (W : ℝ) * law j ≤ (u.getD j 0 : ℝ)

/-- Lower domination. -/
def DomL (W L : ℕ) (u : List ℕ) (law : ℕ → ℝ) : Prop :=
  u.length = L ∧ ∀ j < L, (u.getD j 0 : ℝ) ≤ (W : ℝ) * law j

theorem dsum_ge (W L : ℕ) (w : ℕ → ℕ → ℕ) (f v : List ℕ) (F V : ℕ → ℝ) (hf : DomU W L f F)
    (hv : DomL W L v V) :
    (W : ℝ) * ∑ j ∈ range L, (F j - V j) * (w (2 ^ j) j : ℝ) ≤ (dsumGo w f v 0 1 0 : ℝ) := by
  rw [dsumGo_eq w f v 0 1 0 (by rw [hf.1, hv.1]), zero_add, hf.1]
  push_cast
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have h1 := hf.2 j hj'
  have h2 := hv.2 j hj'
  have hw : (0 : ℝ) ≤ (w (1 * 2 ^ j) (0 + j) : ℝ) := Nat.cast_nonneg _
  rw [one_mul, zero_add] at hw ⊢
  nlinarith

theorem dsum_le (W L : ℕ) (w : ℕ → ℕ → ℕ) (f v : List ℕ) (F V : ℕ → ℝ) (hf : DomL W L f F)
    (hv : DomU W L v V) :
    (dsumGo w f v 0 1 0 : ℝ) ≤ (W : ℝ) * ∑ j ∈ range L, (F j - V j) * (w (2 ^ j) j : ℝ) := by
  rw [dsumGo_eq w f v 0 1 0 (by rw [hf.1, hv.1]), zero_add, hf.1]
  push_cast
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have h1 := hf.2 j hj'
  have h2 := hv.2 j hj'
  have hw : (0 : ℝ) ≤ (w (1 * 2 ^ j) (0 + j) : ℝ) := Nat.cast_nonneg _
  rw [one_mul, zero_add] at hw ⊢
  nlinarith

theorem wsum_le (W L : ℕ) (w : ℕ → ℕ → ℕ) (f : List ℕ) (F : ℕ → ℝ) (hf : DomL W L f F) :
    (wsumGo w f 0 1 0 : ℝ) ≤ (W : ℝ) * ∑ j ∈ range L, F j * (w (2 ^ j) j : ℝ) := by
  rw [wsumGo_eq w f 0 1 0, zero_add, hf.1]
  push_cast
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have h1 := hf.2 j (mem_range.mp hj)
  have hw : (0 : ℝ) ≤ (w (1 * 2 ^ j) (0 + j) : ℝ) := Nat.cast_nonneg _
  rw [one_mul, zero_add] at hw ⊢
  nlinarith

theorem domU_step (qs0 T : List ℕ) (hq : Good qs0) (W L k : ℕ) (hk : k - 3 < qs0.length)
    (u : List ℕ) (F : ℕ → ℝ) (h : DomU W L u F) :
    DomU W L (step u (qAt qs0 k) (PAt qs0 k) (dAt qs0 T k) 2)
      (conv (lawPt (qAt qs0 k) (PAt qs0 k) (dAt qs0 T k)) F) := by
  obtain ⟨hd, hx, h2⟩ := stage_ok_at qs0 T hq k hk
  refine ⟨by rw [step_length]; exact h.1, fun j hj => ?_⟩
  rw [conv_smul']
  exact step_dominates _ _ _ h2 hd hx u _ (fun i hi => h.2 i (h.1 ▸ hi)) j (h.1 ▸ hj)

theorem domL_step0 (qs0 T : List ℕ) (hq : Good qs0) (W L k : ℕ) (hk : k - 3 < qs0.length)
    (u : List ℕ) (F : ℕ → ℝ) (h : DomL W L u F) :
    DomL W L (step u (qAt qs0 k) (PAt qs0 k) (dAt qs0 T k) 0)
      (conv (binPt (probAt qs0 T k)) F) := by
  obtain ⟨hd, hx, h2⟩ := stage_ok_at qs0 T hq k hk
  refine ⟨by rw [step_length]; exact h.1, fun j hj => ?_⟩
  rw [conv_smul']
  exact step_zero_dominated _ _ _ (Nat.mul_pos (by omega) hd) hx u _
    (fun i hi => h.2 i (h.1 ▸ hi)) j (h.1 ▸ hj)

theorem domU_step1 (qs0 T : List ℕ) (hq : Good qs0) (W L k : ℕ) (hk : k - 3 < qs0.length)
    (u : List ℕ) (F : ℕ → ℝ) (h : DomU W L u F) :
    DomU W L (step u (qAt qs0 k) (PAt qs0 k) (dAt qs0 T k) 1)
      (conv (binPt (probAt qs0 T k)) F) := by
  obtain ⟨hd, hx, h2⟩ := stage_ok_at qs0 T hq k hk
  refine ⟨by rw [step_length]; exact h.1, fun j hj => ?_⟩
  rw [conv_smul']
  exact step_one_dominates _ _ _ (Nat.mul_pos (by omega) hd) hx u _
    (fun i hi => h.2 i (h.1 ▸ hi)) j (h.1 ▸ hj)

theorem domL_low (qs0 T : List ℕ) (hq : Good qs0) (W L k : ℕ) (hk : k - 3 < qs0.length)
    (u : List ℕ) (F : ℕ → ℝ) (h : DomL W L u F) :
    DomL W L (lowStep u (qAt qs0 k) (PAt qs0 k) (dAt qs0 T k))
      (conv (lawPt (qAt qs0 k) (PAt qs0 k) (dAt qs0 T k)) F) := by
  obtain ⟨hd, hx, h2⟩ := stage_ok_at qs0 T hq k hk
  refine ⟨by rw [lowStep_length]; exact h.1, fun j hj => ?_⟩
  rw [conv_smul']
  exact lowStep_dominated _ _ _ h2 hd hx u _ (fun i hi => h.2 i (h.1 ▸ hi)) j (h.1 ▸ hj)

theorem initial_domU (W L : ℕ) (hL : 1 ≤ L) : DomU W L (initial W L) delta0 := by
  refine ⟨initial_length W L hL, fun j _ => ?_⟩
  cases j with
  | zero => simp [initial, delta0]
  | succ j => simp [delta0]

theorem initial_domL (W L : ℕ) (hL : 1 ≤ L) : DomL W L (initial W L) delta0 := by
  refine ⟨initial_length W L hL, fun j hj => ?_⟩
  cases j with
  | zero => simp [initial, delta0]
  | succ j =>
    simp only [initial, delta0, List.getD_cons_succ, if_neg (Nat.succ_ne_zero j), mul_zero]
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl

/-! ### Soundness of the loops -/

theorem deltaGo_sound (qs0 T : List ℕ) (hq : Good qs0) (W L : ℕ) :
    ∀ (qs : List ℕ) (k : ℕ) (f v : List ℕ) (e o p : ℤ), 3 ≤ k → qs0.drop (k - 3) = qs →
      DomU W L f (fLaw qs0 T 3 (k - 3)) → DomL W L v (bLaw qs0 T 3 (k - 3)) →
      (e : ℝ) + W * ∑ i ∈ Ico k (k + qs.length), deltaK qs0 T L w0 i ≤ (deltaGo T qs k f v e o p).1 ∧
      (o : ℝ) + W * ∑ i ∈ Ico k (k + qs.length), deltaK qs0 T L w1 i ≤ (deltaGo T qs k f v e o p).2.1 ∧
      p ≤ (deltaGo T qs k f v e o p).2.2 ∧
      ∀ i₀ ∈ Ico k (k + qs.length), (o : ℝ) + W * (∑ i ∈ Ico k (k + qs.length), deltaK qs0 T L w1 i +
        (deltaK qs0 T L w0 i₀ - deltaK qs0 T L w1 i₀)) ≤
          ((deltaGo T qs k f v e o p).2.1 + (deltaGo T qs k f v e o p).2.2 : ℤ)
  | [], k, f, v, e, o, p, _, _, _, _ => by
    simp [deltaGo]
  | q :: qs, k, f, v, e, o, p, hk, hdrop, hf, hv => by
    obtain ⟨hqk, hkl, hdrop'⟩ := drop_cons_qAt hdrop
    have hqk' : qAt qs0 k = q := hqk
    obtain ⟨hd, -, -⟩ := stage_ok_at qs0 T hq k hkl
    simp only [deltaGo, force_eq, forceZ_eq, forceList_eq]
    have hP : stageP q = PAt qs0 k := by rw [← hqk']; rfl
    rw [hP, show stageT T k (PAt qs0 k) = tAt qs0 T k from rfl,
      show 2 * PAt qs0 k - tAt qs0 T k = dAt qs0 T k from rfl, ← hqk']
    set inc := ceilZ (dsumGo (w0 (tAt qs0 T k)) f v 0 1 0) (dAt qs0 T k)
    set alt := ceilZ (dsumGo (w1 (tAt qs0 T k)) f v 0 1 0) (dAt qs0 T k)
    have hinc : (W : ℝ) * deltaK qs0 T L w0 k ≤ inc := by
      refine le_trans ?_ (le_ceilZ _ _ hd)
      unfold deltaK
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (dsum_ge W L _ f v _ _ hf hv) (Nat.cast_nonneg _)
    have halt : (W : ℝ) * deltaK qs0 T L w1 k ≤ alt := by
      refine le_trans ?_ (le_ceilZ _ _ hd)
      unfold deltaK
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (dsum_ge W L _ f v _ _ hf hv) (Nat.cast_nonneg _)
    have hf' := domU_step qs0 T hq W L k hkl f _ hf
    have hv' := domL_step0 qs0 T hq W L k hkl v _ hv
    have hn : k + 1 - 3 = (k - 3) + 1 := by omega
    have ih := deltaGo_sound qs0 T hq W L qs (k + 1)
      (step f (qAt qs0 k) (PAt qs0 k) (dAt qs0 T k) 2) (step v (qAt qs0 k) (PAt qs0 k) (dAt qs0 T k) 0)
      (e + inc) (o + alt) (max p (inc - alt)) (by omega) (by rw [hn]; exact hdrop')
      (by rw [hn]; simp only [fLaw, show 3 + (k - 3) = k by omega]; exact hf')
      (by rw [hn]; simp only [bLaw, show 3 + (k - 3) = k by omega]; exact hv')
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
    simp only [List.length_cons]
    rw [show k + (qs.length + 1) = k + 1 + qs.length by ring]
    have hsplit : ∀ F : ℕ → ℝ, ∑ i ∈ Ico k (k + 1 + qs.length), F i =
        F k + ∑ i ∈ Ico (k + 1) (k + 1 + qs.length), F i := by
      intro F
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsplit]; push_cast at ih1 ⊢; nlinarith
    · rw [hsplit]; push_cast at ih2 ⊢; nlinarith
    · exact le_trans (le_max_left _ _) ih3
    · intro i₀ hi₀
      rw [hsplit]
      have h3 := (Int.cast_le (R := ℝ)).mpr ih3
      have hmax : ((inc - alt : ℤ) : ℝ) ≤ ((max p (inc - alt) : ℤ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      rcases Nat.lt_or_ge i₀ (k + 1) with hlt | hge
      · have : i₀ = k := by simp only [mem_Ico] at hi₀; omega
        subst this
        push_cast at ih2 h3 hmax ⊢
        nlinarith
      · have := ih4 i₀ (by simp only [mem_Ico] at hi₀ ⊢; omega)
        push_cast at this ⊢
        nlinarith

theorem fifthGo_sound (qs0 T : List ℕ) (hq : Good qs0) (W L : ℕ) :
    ∀ (qs : List ℕ) (k : ℕ) (fi fU fB pr : List ℕ) (g : ℤ), 4 ≤ k → qs0.drop (k - 3) = qs →
      DomL W L fi (bLaw qs0 T 4 (k - 4)) → DomL W L fU (fLaw qs0 T 4 (k - 4)) →
      DomU W L fB (bLaw qs0 T 4 (k - 4)) →
      ((fifthGo T qs k fi fU fB pr g).2 : ℝ) ≤ g + W * ∑ i ∈ Ico k (k + qs.length), g5K qs0 T L i ∧
      ∃ ps : List ℕ, (fifthGo T qs k fi fU fB pr g).1 = ps ++ pr ∧
        List.Forall₂ (fun (x : ℕ) i => (x : ℝ) ≤ W * sK qs0 T L i) ps (List.range' k qs.length).reverse
  | [], k, fi, fU, fB, pr, g, _, _, _, _, _ => by
    refine ⟨by simp [fifthGo], [], by simp [fifthGo], by simp⟩
  | q :: qs, k, fi, fU, fB, pr, g, hk, hdrop, hfi, hfU, hfB => by
    obtain ⟨hqk, hkl, hdrop'⟩ := drop_cons_qAt hdrop
    have hqk' : qAt qs0 k = q := hqk
    obtain ⟨hd, -, -⟩ := stage_ok_at qs0 T hq k hkl
    simp only [fifthGo, force_eq, forceZ_eq, forceList_eq]
    have hP : stageP q = PAt qs0 k := by rw [← hqk']; rfl
    rw [hP, show stageT T k (PAt qs0 k) = tAt qs0 T k from rfl,
      show 2 * PAt qs0 k - tAt qs0 T k = dAt qs0 T k from rfl, ← hqk']
    have hd4 : 0 < 4 * dAt qs0 T k := by omega
    set price := wsumGo (wPrice (tAt qs0 T k)) fi 0 1 0 / (4 * dAt qs0 T k)
    set gain := 3 * dsumGo (wGain (tAt qs0 T k)) fU fB 0 1 0 / ((4 * dAt qs0 T k : ℕ) : ℤ)
    have hprice : (price : ℝ) ≤ W * sK qs0 T L k := by
      refine le_trans (div_le_real _ _) ?_
      unfold sK
      rw [← mul_div_assoc, show ((4 * dAt qs0 T k : ℕ) : ℝ) = 4 * (dAt qs0 T k : ℝ) by push_cast; ring]
      exact div_le_div_of_nonneg_right (wsum_le W L _ fi _ hfi) (by positivity)
    have hgain : (gain : ℝ) ≤ W * g5K qs0 T L k := by
      refine le_trans (floorZ_le _ _ hd4) ?_
      unfold g5K
      rw [← mul_div_assoc]
      push_cast
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := dsum_le W L (wGain (tAt qs0 T k)) fU fB _ _ hfU hfB
      linarith
    have hn : k + 1 - 4 = (k - 4) + 1 := by omega
    have e4 : 4 + (k - 4) = k := by omega
    have ih := fifthGo_sound qs0 T hq W L qs (k + 1)
      (step fi (qAt qs0 k) (PAt qs0 k) (dAt qs0 T k) 0) (lowStep fU (qAt qs0 k) (PAt qs0 k) (dAt qs0 T k))
      (step fB (qAt qs0 k) (PAt qs0 k) (dAt qs0 T k) 1) (price :: pr) (g + gain) (by omega)
      (by rw [show k + 1 - 3 = k - 3 + 1 by omega]; exact hdrop')
      (by rw [hn]; simp only [bLaw, e4]; exact domL_step0 qs0 T hq W L k hkl fi _ hfi)
      (by rw [hn]; simp only [fLaw, e4]; exact domL_low qs0 T hq W L k hkl fU _ hfU)
      (by rw [hn]; simp only [bLaw, e4]; exact domU_step1 qs0 T hq W L k hkl fB _ hfB)
    obtain ⟨ih1, ps, hps, hfa⟩ := ih
    simp only [List.length_cons]
    refine ⟨?_, ps ++ [price], by rw [hps]; simp, ?_⟩
    · rw [show k + (qs.length + 1) = k + 1 + qs.length by ring,
        Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      push_cast at ih1 ⊢
      nlinarith
    · rw [List.range'_succ, List.reverse_cons]
      exact List.rel_append hfa (List.Forall₂.cons hprice List.Forall₂.nil)

/-! ### All but the four largest -/

/-- `sbtN` over the reals. -/
noncomputable def sbtR : ℕ → List ℝ → ℝ
  | 0, l => l.sum
  | _ + 1, [] => 0
  | m + 1, x :: l => min (x + sbtR (m + 1) l) (sbtR m l)

theorem sbtN_cast : ∀ (m : ℕ) (l : List ℕ), (sbtN m l : ℝ) = sbtR m (l.map (Nat.cast : ℕ → ℝ))
  | 0, l => by simp only [sbtN, sbtR]; rw [Nat.cast_list_sum]
  | _ + 1, [] => by simp [sbtN, sbtR]
  | m + 1, x :: l => by
    rw [List.map_cons]
    simp only [sbtN, sbtR, Nat.cast_min, Nat.cast_add]
    rw [sbtN_cast (m + 1) l, sbtN_cast m l]

theorem sbtR_mono : ∀ (m : ℕ) (l₁ l₂ : List ℝ), List.Forall₂ (· ≤ ·) l₁ l₂ → sbtR m l₁ ≤ sbtR m l₂
  | 0, l₁, l₂, h => by
    simp only [sbtR]
    induction h with
    | nil => simp
    | cons hab _ ih => simp only [List.sum_cons]; linarith
  | _ + 1, [], [], _ => le_rfl
  | m + 1, a :: l₁, b :: l₂, h => by
    obtain ⟨hab, h'⟩ := List.forall₂_cons.mp h
    simp only [sbtR]
    exact min_le_min (by linarith [sbtR_mono (m + 1) l₁ l₂ h']) (sbtR_mono m l₁ l₂ h')

/-- The sum of all but the `m` largest entries is at most the sum outside any `m` entries. -/
theorem sbtR_le_sum_not (s : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] :
    ∀ (m : ℕ) (ks : List ℕ), (ks.filter fun i => decide (P i)).length ≤ m →
      sbtR m (ks.map s) ≤ ((ks.filter fun i => decide (¬ P i)).map s).sum
  | 0, ks, h => by
    simp only [sbtR]
    have : ks.filter (fun i => decide (¬ P i)) = ks := by
      rw [List.filter_eq_self]
      intro i hi
      have := List.length_eq_zero_iff.mp (Nat.le_zero.mp h)
      rw [List.filter_eq_nil_iff] at this
      simpa using this i hi
    rw [this]
  | _ + 1, [], _ => by simp [sbtR]
  | m + 1, a :: ks, h => by
    simp only [List.map_cons, sbtR]
    by_cases hp : P a
    · have h' : (ks.filter fun i => decide (P i)).length ≤ m := by
        simp [hp] at h; omega
      refine le_trans (min_le_right _ _) ?_
      refine le_trans (sbtR_le_sum_not s P m ks h') (le_of_eq ?_)
      simp [hp]
    · have h' : (ks.filter fun i => decide (P i)).length ≤ m + 1 := by
        simpa [List.filter_cons, hp] using h
      refine le_trans (min_le_left _ _) ?_
      have := sbtR_le_sum_not s P (m + 1) ks h'
      simp only [List.filter_cons, hp, decide_not, decide_false, Bool.not_false, if_true,
        List.map_cons, List.sum_cons]
      simp only [decide_not] at this
      linarith

/-! ### The corrections of the list program -/

/-- **Soundness of `extra`, `other`, `peak`.** For the stages `3 ≤ k ≤ K = 2 + |qs0|`:
`W ∑ Δ_0 ≤ extra`, `W ∑ Δ_1 ≤ other`, and `W (∑ Δ_1 + Δ_0(k₀) - Δ_1(k₀)) ≤ other + peak` for every
stage `k₀`. -/
theorem deltaRun_sound (qs0 T : List ℕ) (hq : Good qs0) (W L : ℕ) (hL : 1 ≤ L) :
    (W : ℝ) * ∑ k ∈ Ico 3 (3 + qs0.length), deltaK qs0 T L w0 k ≤ (deltaRun qs0 T W L).1 ∧
    (W : ℝ) * ∑ k ∈ Ico 3 (3 + qs0.length), deltaK qs0 T L w1 k ≤ (deltaRun qs0 T W L).2.1 ∧
    ∀ k₀ ∈ Ico 3 (3 + qs0.length),
      (W : ℝ) * (∑ k ∈ Ico 3 (3 + qs0.length), deltaK qs0 T L w1 k +
        (deltaK qs0 T L w0 k₀ - deltaK qs0 T L w1 k₀)) ≤
        ((deltaRun qs0 T W L).2.1 + (deltaRun qs0 T W L).2.2 : ℤ) := by
  have h := deltaGo_sound qs0 T hq W L qs0 3 (initial W L) (initial W L) 0 0 0 le_rfl rfl
    (by simpa [fLaw] using initial_domU W L hL) (by simpa [bLaw] using initial_domL W L hL)
  obtain ⟨h1, h2, -, h4⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, fun k₀ hk₀ => by simpa using h4 k₀ hk₀⟩

theorem toFinset_range'_rev (a n : ℕ) : (List.range' a n).reverse.toFinset = Ico a (a + n) := by
  ext i; simp [List.mem_range'_1]

/-- **Soundness of `star5gain` and `savings`.** `star5gain ≤ W ∑_{4 ≤ k ≤ K} g5(k)`, and for every set
`I` of at most four stages, `savings ≤ W ∑_{4 ≤ k ≤ K, k ∉ I} s(k)`. -/
theorem fifthRun_sound (qs0 T : List ℕ) (hq : Good qs0) (hne : qs0 ≠ []) (W L : ℕ) (hL : 1 ≤ L) :
    ((fifthRun qs0 T W L).2 : ℝ) ≤ W * ∑ k ∈ Ico 4 (3 + qs0.length), g5K qs0 T L k ∧
    ∀ I : Finset ℕ, I.card ≤ 4 →
      (savings qs0 T W L : ℝ) ≤ W * ∑ k ∈ (Ico 4 (3 + qs0.length)).filter (· ∉ I), sK qs0 T L k := by
  have h := fifthGo_sound qs0 T hq W L (qs0.drop 1) 4 (initial W L) (initial W L) (initial W L) [] 0
    le_rfl rfl (by simpa [bLaw] using initial_domL W L hL) (by simpa [fLaw] using initial_domL W L hL)
    (by simpa [bLaw] using initial_domU W L hL)
  obtain ⟨h1, ps, hps, hfa⟩ := h
  have hlen : 4 + (qs0.drop 1).length = 3 + qs0.length := by
    rw [List.length_drop]
    rcases qs0 with _ | ⟨a, l⟩
    · exact absurd rfl hne
    · simp; omega
  constructor
  · unfold fifthRun; rw [← hlen]; simpa using h1
  · intro I hI
    set ks := (List.range' 4 (qs0.drop 1).length).reverse with hks
    have hnd : ks.Nodup := List.nodup_reverse.mpr (List.nodup_range' ..)
    unfold savings fifthRun
    rw [hps, List.append_nil, sbtN_cast]
    have hmono := sbtR_mono 4 (ps.map (Nat.cast : ℕ → ℝ)) (ks.map fun i => (W : ℝ) * sK qs0 T L i) (by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact hfa)
    refine le_trans hmono (le_trans (sbtR_le_sum_not _ (· ∈ I) 4 ks ?_) (le_of_eq ?_))
    · have h1 : (ks.filter fun i => decide (i ∈ I)).Nodup := List.Nodup.filter _ hnd
      rw [← List.toFinset_card_of_nodup h1]
      refine le_trans (Finset.card_le_card ?_) hI
      intro i hi; simp at hi; exact hi.2
    · rw [← List.sum_toFinset _ (List.Nodup.filter _ hnd), List.toFinset_filter, mul_sum, ← hlen,
        hks, toFinset_range'_rev]
      apply sum_congr
      · ext i; simp
      · intro i _; rfl

end ListProg

end NDCS
