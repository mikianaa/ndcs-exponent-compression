/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 8: the integer convolution step

The certificate of Section 8 ("Integer arithmetic") keeps scaled masses `u_0, …, u_{L-1}` (natural
numbers, `W = 10^42` times a probability) of the variable `J' = ∑ Y` and, at each stage, convolves them
with the law of the next `Y_q`. This file gives computable `ℕ`-valued versions of the functions `step`
and `full_lower` of `verification/experiments/verify_general.py` and proves that they round in the
right direction.

## The laws

* The full law of `Y_q` (prime-power stage, `q ≠ P`): `Pr(Y ≥ 1) = a`,
  `Pr(Y ≥ s + 2) = a x^{2s+1} / (2(1 - x))` with `a = 2P/(q d)` and `x = 1/q`. Its point masses are
  `ptY a x k = uY a x k - uY a x (k + 1)` with `uY` from `NDCS.Dyadic`.
* The binary law (`Y ∈ {0, 1}`, `Pr(Y = 1) = a`), `binPt a`. It is used in modes `0, 1`, and in mode `2`
  when `q = P`, exactly as in the Python dispatch.

The exact convolution of masses `v` with point masses `p` is `conv p v j = ∑_{k ≤ j} p k v (j - k)`.
If `v j = W · Pr(J' = j)` and `Y` is independent of `J'` with law `p`, then
`conv p v j = W · Pr(J' + Y = j)`.

## The programs

* `binGo` / `binStep`: `out_j = ⌊((y - x) u_j + x u_{j-1} + r) / y⌋` with `r = y - 1` (upper) or
  `r = 0` (lower), where `x = 2P`, `y = q d`.
* `upGo` / `fullUp`: the paper's formula `u'_j = u_j + a (T_{j-1} - T_j)/c`, `c = 2(q-1)`,
  `T_j = c u_j + ∑_{ℓ ≥ 0} q^{-2ℓ} u_{j-1-ℓ}`, with the geometric tail carried both rounded down
  (`hlo`) and rounded up (`hhi`); `T_{j-1}` is taken from above and `T_j` from below. The result
  `w + ⌈x (prev - lo) / (y c)⌉` is computed as `⌈(w y c + x prev - x lo) / (y c)⌉` (the numerator is
  nonnegative, so this is the same integer; in any case truncated subtraction only increases it).
* `lowGo` / `fullLow`: the direct lower convolution `full_lower`.
* `step u q P d mode`: the dispatcher of `verify_general.py`; `lowStep` is `full_lower`.
* The `*_length` lemmas: every program preserves the length `L` of the list.

Every intermediate value is passed through `force`, which matches on the number and so makes kernel
evaluation strict.

## Soundness: pointwise domination

Truncation at the length `L` of the list is handled by stating everything *pointwise for indices
`j < L`*. The convolution only moves mass upwards, so the output at `j` depends only on the inputs at
indices `≤ j`, and the mass that the exact convolution puts at indices `≥ L` is simply not claimed.

* `fullUp_sound`, `binUp_sound`: for `j < L`, `conv law u j ≤ out_j` (with `u` the input list itself).
* `fullLow_sound`, `binLo_sound`: for `j < L`, `out_j ≤ conv law u j`.
* `step_dominates`: if exact masses `v` satisfy `v i ≤ u_i` for `i < L`, then
  `conv (lawPt q P d) v j ≤ (step u q P d 2)_j` for `j < L`; `step_one_dominates` is the same for
  mode `1` with the binary law.
  This is the invariant carried through the stages: starting from `initial = [W, 0, …]`, which is
  exact, by induction the list dominates `W · Pr(J' = j)` pointwise for every `j < L`.
* `step_zero_dominated`, `lowStep_dominated`: the reverse invariant for the lower programs (mode `0`
  and `full_lower`), used for the deductions.
* `expect_le_of_dominated`: pointwise domination gives, for every nonnegative `g`,
  `∑_{j<L} conv p v j · g j ≤ ∑_{j<L} out_j · g j`, i.e. the upper bound for
  `W · E[g(J' + Y) 1[J' + Y < L]]`. The mass at `j ≥ L` is accounted for separately in the paper by
  the `8^j / 4^{L_0}` estimate (not part of this file).

The hypotheses (`2 ≤ q`, `0 < d`, `2P ≤ q d`) hold at every stage of the certificate: `d = 2P - t ≥ P`
with `t ≤ P`, `P ∈ {q, q - 1}` and `P ≥ 1`.

A sanity check at the end compares the Lean programs with values computed by the Python functions.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import NDCS.Dyadic

namespace NDCS

namespace CertStep

open Finset

/-! ### Strict evaluation and ceiling division -/

/-- Forces evaluation of `n` before passing it on (a `match` on the numeral). -/
def force {β : Sort _} (n : ℕ) (f : ℕ → β) : β :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

theorem force_eq {β : Sort _} (n : ℕ) (f : ℕ → β) : force n f = f n := by
  cases n <;> rfl

/-- Ceiling division, `ceil(n, D)` of the Python code for `n ≥ 0`, `D > 0`. -/
def cdiv (n D : ℕ) : ℕ := (n + D - 1) / D

theorem le_cdiv (n D : ℕ) (hD : 0 < D) : (n : ℝ) / D ≤ (cdiv n D : ℝ) := by
  have h1 := Nat.div_add_mod (n + D - 1) D
  have h2 := Nat.mod_lt (n + D - 1) hD
  have h3 : n ≤ D * cdiv n D := by unfold cdiv; omega
  rw [div_le_iff₀ (by exact_mod_cast hD)]
  have : ((n : ℕ) : ℝ) ≤ ((D * cdiv n D : ℕ) : ℝ) := by exact_mod_cast h3
  push_cast at this; linarith

theorem div_le_real (n D : ℕ) : ((n / D : ℕ) : ℝ) ≤ (n : ℝ) / D := by
  rcases Nat.eq_zero_or_pos D with h | h
  · subst h; simp
  · rw [le_div_iff₀ (by exact_mod_cast h)]
    exact_mod_cast Nat.div_mul_le_self n D

theorem sub_le_cast (m n : ℕ) : (m : ℝ) - n ≤ ((m - n : ℕ) : ℝ) := by
  rcases le_total n m with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h

/-! ### Exact laws and the convolution -/

/-- Exact convolution of masses `v` with point masses `p`, at index `j`. -/
noncomputable def conv (p v : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ range (j + 1), p k * v (j - k)

/-- Point masses of the full law of `Y`, from its tail `uY`. -/
noncomputable def ptY (a x : ℝ) (k : ℕ) : ℝ := uY a x k - uY a x (k + 1)

/-- Point masses of the binary law, `Pr(Y = 1) = a`. -/
noncomputable def binPt (a : ℝ) (k : ℕ) : ℝ := if k = 0 then 1 - a else if k = 1 then a else 0

/-- The law used by `step` in mode `2` at the stage `(q, P, d)`. -/
noncomputable def lawPt (q P d : ℕ) : ℕ → ℝ :=
  if q = P then binPt ((2 * P : ℝ) / (q * d)) else ptY ((2 * P : ℝ) / (q * d)) (1 / q)

theorem conv_mono (p v w : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (j : ℕ) (h : ∀ i ≤ j, v i ≤ w i) :
    conv p v j ≤ conv p w j := by
  unfold conv
  apply sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left (h _ (Nat.sub_le _ _)) (hp k)

theorem binPt_nonneg (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (k : ℕ) : 0 ≤ binPt a k := by
  unfold binPt; split_ifs <;> linarith

theorem ptY_nonneg (a x : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (k : ℕ) :
    0 ≤ ptY a x k := by
  unfold ptY
  linarith [uY_anti a x ha0 ha1 hx0 hx (Nat.le_succ k)]

/-- The previous input, `u_{j-1}` with `u_{-1} = 0`. -/
def lastS (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => u j

/-- The previous real mass, `v_{j-1}` with `v_{-1} = 0`. -/
noncomputable def prevR (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => v j

/-- The binary convolution. -/
theorem conv_bin (a : ℝ) (v : ℕ → ℝ) (j : ℕ) :
    conv (binPt a) v j = (1 - a) * v j + a * prevR v j := by
  cases j with
  | zero => simp [conv, binPt, prevR]
  | succ j =>
    unfold conv
    rw [sum_range_succ', sum_range_succ']
    have : ∑ k ∈ range j, binPt a (k + 1 + 1) * v (j + 1 - (k + 1 + 1)) = 0 := by
      apply sum_eq_zero; intro k _; simp [binPt]
    rw [this]; simp [binPt, prevR]; ring

section full

variable (q : ℕ) (hq : 2 ≤ q)

/-- The geometric tail `H_j = ∑_{ℓ < j} q^{-2ℓ} v_{j-1-ℓ}`, by its recursion. -/
noncomputable def H (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => v j + H v j / ((q : ℝ) * q)

/-- `H_{j-1}`, with `H_{-1} = 0`. -/
noncomputable def Hm (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => H q v j

theorem H_closed (v : ℕ → ℝ) (j : ℕ) :
    H q v j = ∑ s ∈ range j, (1 / ((q : ℝ) * q)) ^ s * v (j - (s + 1)) := by
  induction j with
  | zero => simp [H]
  | succ j ih =>
    rw [H, ih, sum_range_succ', sum_div]
    simp only [pow_zero, one_mul, Nat.add_sub_cancel]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro s _
    rw [pow_succ]
    have : j + 1 - (s + 1 + 1) = j - (s + 1) := by omega
    rw [this]; ring

theorem ptY_zero (a : ℝ) : ptY a (1 / q) 0 = 1 - a := by simp [ptY, uY]

include hq in
theorem ptY_one (a : ℝ) :
    ptY a (1 / q) 1 = a * (2 * ((q : ℝ) - 1) - 1) / (2 * ((q : ℝ) - 1)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (q : ℝ) ≠ 0 := by linarith
  simp only [ptY, uY]
  have : (1 : ℝ) - 1 / q = ((q : ℝ) - 1) / q := by field_simp
  rw [show 2 * 0 + 1 = 1 by rfl, pow_one, this]
  field_simp

include hq in
theorem ptY_succ_succ (a : ℝ) (s : ℕ) :
    ptY a (1 / q) (s + 2) =
      a / (2 * ((q : ℝ) - 1)) * (1 - 1 / ((q : ℝ) * q)) * (1 / ((q : ℝ) * q)) ^ s := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (q : ℝ) ≠ 0 := by linarith
  simp only [ptY, uY]
  rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 2 by ring]
  have k1 : (1 / (q : ℝ)) ^ (2 * s + 1) = (1 / ((q : ℝ) * q)) ^ s * (1 / q) := by
    rw [pow_succ, pow_mul]; congr 2; ring
  have k2 : (1 / (q : ℝ)) ^ (2 * s + 1 + 2) =
      (1 / ((q : ℝ) * q)) ^ s * (1 / q) * (1 / ((q : ℝ) * q)) := by
    rw [pow_add, k1]; ring
  rw [k1, k2]
  generalize (1 / ((q : ℝ) * q)) ^ s = t
  field_simp

include hq in
/-- The convolution with the full law in closed form: with `c = 2(q - 1)`,
`(1 - a) v_j + a (c - 1)/c · v_{j-1} + (a/c)(1 - q^{-2}) H_{j-1}`. -/
theorem conv_full (a : ℝ) (v : ℕ → ℝ) (j : ℕ) :
    conv (ptY a (1 / q)) v j =
      (1 - a) * v j + a * (2 * ((q : ℝ) - 1) - 1) / (2 * ((q : ℝ) - 1)) *
        prevR v j +
      a / (2 * ((q : ℝ) - 1)) * (1 - 1 / ((q : ℝ) * q)) * Hm q v j := by
  cases j with
  | zero => simp [conv, Hm, ptY, uY, prevR]
  | succ j =>
    unfold conv
    rw [sum_range_succ', sum_range_succ']
    simp only [Hm, prevR]
    rw [H_closed q v j, mul_sum]
    have : ∀ s ∈ range j, ptY a (1 / q) (s + 1 + 1) * v (j + 1 - (s + 1 + 1)) =
        a / (2 * ((q : ℝ) - 1)) * (1 - 1 / ((q : ℝ) * q)) *
          ((1 / ((q : ℝ) * q)) ^ s * v (j - (s + 1))) := by
      intro s _
      rw [ptY_succ_succ q hq a s, show j + 1 - (s + 1 + 1) = j - (s + 1) by omega]
      ring
    rw [sum_congr rfl this, ptY_zero, ptY_one q hq]
    simp only [Nat.sub_zero, Nat.add_sub_cancel]
    ring

end full

/-! ### The binary programs -/

/-- The binary step on a list, with the previous input `last` and rounding offset `r`. -/
def binGo (x y r : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | w :: ws, last => force (((y - x) * w + x * last + r) / y) fun o => o :: binGo x y r ws w

/-- Binary step: `up = true` is mode `1` (ceiling), `up = false` is mode `0` (floor). -/
def binStep (u : List ℕ) (q P d : ℕ) (up : Bool) : List ℕ :=
  binGo (2 * P) (q * d) (if up then q * d - 1 else 0) u 0

theorem binGo_length (x y r : ℕ) (l : List ℕ) (last : ℕ) : (binGo x y r l last).length = l.length := by
  induction l generalizing last with
  | nil => rfl
  | cons w ws ih => simp [binGo, force_eq, ih]

theorem binGo_get (x y r : ℕ) (l : List ℕ) (last i : ℕ) (hi : i < l.length) :
    (binGo x y r l last).getD i 0 = ((y - x) * l.getD i 0 + x * (last :: l).getD i 0 + r) / y := by
  induction l generalizing last i with
  | nil => simp at hi
  | cons w ws ih =>
    simp only [binGo, force_eq]
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getD_cons_succ]
      exact ih w i (by simpa using hi)

theorem lastS_list (l : List ℕ) (i : ℕ) :
    ((0 : ℕ) :: l).getD i 0 = lastS (fun k => l.getD k 0) i := by
  cases i <;> simp [lastS]

/-- The binary upper step dominates the exact binary convolution. -/
theorem binUp_sound (q P d : ℕ) (hy : 0 < q * d) (hx : 2 * P ≤ q * d) (l : List ℕ) (j : ℕ)
    (hj : j < l.length) :
    conv (binPt ((2 * P : ℝ) / (q * d))) (fun i => (l.getD i 0 : ℝ)) j ≤
      ((binStep l q P d true).getD j 0 : ℝ) := by
  unfold binStep
  rw [binGo_get _ _ _ _ _ _ hj, if_pos rfl, conv_bin]
  set y := q * d
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have e : ((y - 2 * P) * l.getD j 0 + 2 * P * ((0 : ℕ) :: l).getD j 0 + (y - 1)) =
      ((y - 2 * P) * l.getD j 0 + 2 * P * ((0 : ℕ) :: l).getD j 0) + y - 1 := by omega
  rw [e]
  refine le_trans ?_ (le_cdiv _ y hy)
  rw [le_div_iff₀ hyR]
  push_cast [Nat.cast_sub hx]
  have hy' : ((q : ℝ) * d) = y := by simp [y]
  rw [hy']
  cases j with
  | zero => simp [prevR]; field_simp; ring_nf; rfl
  | succ j => simp [prevR]; field_simp; ring_nf; rfl

/-- The binary lower step is below the exact binary convolution. -/
theorem binLo_sound (q P d : ℕ) (hy : 0 < q * d) (hx : 2 * P ≤ q * d) (l : List ℕ) (j : ℕ)
    (hj : j < l.length) :
    ((binStep l q P d false).getD j 0 : ℝ) ≤
      conv (binPt ((2 * P : ℝ) / (q * d))) (fun i => (l.getD i 0 : ℝ)) j := by
  unfold binStep
  rw [binGo_get _ _ _ _ _ _ hj, if_neg (by simp), conv_bin, Nat.add_zero]
  set y := q * d
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  refine le_trans (div_le_real _ _) ?_
  rw [div_le_iff₀ hyR]
  push_cast [Nat.cast_sub hx]
  have hy' : ((q : ℝ) * d) = y := by simp [y]
  rw [hy']
  cases j with
  | zero => simp [prevR]; field_simp; ring_nf; rfl
  | succ j => simp [prevR]; field_simp; ring_nf; rfl

/-! ### The full upper program -/

/-- The full upper step on a list. State: tail rounded down `hlo`, rounded up `hhi`, and the upper
`T_{j-1}` in `prev`. -/
def upGo (x y c Q : ℕ) : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _ => []
  | w :: ws, hlo, hhi, prev =>
    force (cdiv (w * (y * c) + x * prev - x * (c * w + hlo)) (y * c)) fun o =>
    force (w + hlo / Q) fun hlo' =>
    force (w + cdiv hhi Q) fun hhi' =>
    force (c * w + hhi) fun prev' =>
    o :: upGo x y c Q ws hlo' hhi' prev'

/-- `step(u, q, P, d, 2)` of `verify_general.py` for `q ≠ P`. -/
def fullUp (u : List ℕ) (q P d : ℕ) : List ℕ :=
  upGo (2 * P) (q * d) (2 * (q - 1)) (q * q) u 0 0 0

/-- The lower tail state, by index. -/
def hloS (Q : ℕ) (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => u j + hloS Q u j / Q

/-- The upper tail state, by index. -/
def hhiS (Q : ℕ) (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => u j + cdiv (hhiS Q u j) Q

/-- The upper `T_{j-1}`, by index. -/
def prevS (c Q : ℕ) (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => c * u j + hhiS Q u j

/-- The output at index `j`. -/
def upOut (x y c Q : ℕ) (u : ℕ → ℕ) (j : ℕ) : ℕ :=
  cdiv (u j * (y * c) + x * prevS c Q u j - x * (c * u j + hloS Q u j)) (y * c)

theorem upGo_length (x y c Q : ℕ) (l : List ℕ) (a b e : ℕ) :
    (upGo x y c Q l a b e).length = l.length := by
  induction l generalizing a b e with
  | nil => rfl
  | cons w ws ih => simp [upGo, force_eq, ih]

theorem upGo_get (x y c Q : ℕ) (l : List ℕ) (u : ℕ → ℕ) (k : ℕ)
    (h : ∀ i < l.length, u (k + i) = l.getD i 0) (i : ℕ) (hi : i < l.length) :
    (upGo x y c Q l (hloS Q u k) (hhiS Q u k) (prevS c Q u k)).getD i 0 = upOut x y c Q u (k + i) := by
  induction l generalizing k i with
  | nil => simp at hi
  | cons w ws ih =>
    have hw : u k = w := by simpa using h 0 (by simp)
    simp only [upGo, force_eq]
    cases i with
    | zero => simp [upOut, hw]
    | succ i =>
      simp only [List.getD_cons_succ]
      have e1 : w + hloS Q u k / Q = hloS Q u (k + 1) := by simp [hloS, hw]
      have e2 : w + cdiv (hhiS Q u k) Q = hhiS Q u (k + 1) := by simp [hhiS, hw]
      have e3 : c * w + hhiS Q u k = prevS c Q u (k + 1) := by simp [prevS, hw]
      rw [e1, e2, e3, ih (k + 1) (fun i hi' => by
        have := h (i + 1) (by simp; omega)
        simpa [show k + 1 + i = k + (i + 1) by omega] using this) i (by simpa using hi)]
      congr 1; omega

section realbounds

variable (q : ℕ) (hq : 2 ≤ q) (u : ℕ → ℕ)

include hq in
theorem hloS_le (j : ℕ) : (hloS (q * q) u j : ℝ) ≤ H q (fun i => (u i : ℝ)) j := by
  have hQ : (0 : ℝ) < (q : ℝ) * q := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  induction j with
  | zero => simp [hloS, H]
  | succ j ih =>
    simp only [hloS, H]
    push_cast
    have := div_le_real (hloS (q * q) u j) (q * q)
    push_cast at this
    have h2 : (hloS (q * q) u j : ℝ) / ((q : ℝ) * q) ≤ H q (fun i => (u i : ℝ)) j / ((q : ℝ) * q) :=
      div_le_div_of_nonneg_right ih hQ.le
    linarith

include hq in
theorem le_hhiS (j : ℕ) : H q (fun i => (u i : ℝ)) j ≤ (hhiS (q * q) u j : ℝ) := by
  have hQ : (0 : ℝ) < (q : ℝ) * q := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hQn : 0 < q * q := Nat.mul_pos (by omega) (by omega)
  induction j with
  | zero => simp [hhiS, H]
  | succ j ih =>
    simp only [hhiS, H]
    push_cast
    have := le_cdiv (hhiS (q * q) u j) (q * q) hQn
    push_cast at this
    have h2 : H q (fun i => (u i : ℝ)) j / ((q : ℝ) * q) ≤ (hhiS (q * q) u j : ℝ) / ((q : ℝ) * q) :=
      div_le_div_of_nonneg_right ih hQ.le
    linarith

/-- The lower tail state of `full_lower`, by index. -/
def tS (Q : ℕ) (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => ((Q - 1) * lastS u j + tS Q u j) / Q

include hq in
theorem tS_le (j : ℕ) :
    (tS (q * q) u j : ℝ) ≤ (1 - 1 / ((q : ℝ) * q)) * Hm q (fun i => (u i : ℝ)) j := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : (0 : ℝ) < (q : ℝ) * q := by nlinarith
  have hQ1 : 1 ≤ q * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  induction j with
  | zero => simp [tS, Hm]
  | succ j ih =>
    simp only [tS]
    refine le_trans (div_le_real _ _) ?_
    push_cast [Nat.cast_sub hQ1]
    rw [div_le_iff₀ hQ]
    have hl : ((lastS u j : ℕ) : ℝ) = (match j with | 0 => 0 | i + 1 => (u i : ℝ)) := by
      cases j <;> simp [lastS]
    rw [hl]
    have hQm : (0 : ℝ) ≤ (q : ℝ) * q - 1 := by nlinarith
    cases j with
    | zero => simp [tS, Hm, H] at ih ⊢
    | succ i =>
      simp only [Hm, H] at ih ⊢
      have : (1 - 1 / ((q : ℝ) * q)) * (↑(u i) + H q (fun i => (u i : ℝ)) i / (↑q * ↑q)) * (↑q * ↑q)
          = (↑q * ↑q - 1) * ↑(u i) + (1 - 1 / (↑q * ↑q)) * H q (fun i => (u i : ℝ)) i := by
        field_simp
      rw [this]
      linarith

end realbounds

/-- The full upper step dominates the exact convolution with the full law of `Y`. -/
theorem fullUp_sound (q P d : ℕ) (hq : 2 ≤ q) (hd : 0 < d) (l : List ℕ) (j : ℕ)
    (hj : j < l.length) :
    conv (ptY ((2 * P : ℝ) / (q * d)) (1 / q)) (fun i => (l.getD i 0 : ℝ)) j ≤
      ((fullUp l q P d).getD j 0 : ℝ) := by
  set u : ℕ → ℕ := fun i => l.getD i 0 with hu
  have hg := upGo_get (2 * P) (q * d) (2 * (q - 1)) (q * q) l u 0 (by simp [hu]) j hj
  rw [zero_add] at hg
  rw [show fullUp l q P d = upGo (2 * P) (q * d) (2 * (q - 1)) (q * q) l (hloS (q * q) u 0)
    (hhiS (q * q) u 0) (prevS (2 * (q - 1)) (q * q) u 0) from rfl, hg]
  show conv _ (fun i => (u i : ℝ)) j ≤ _
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hq1 : 1 ≤ q := by omega
  have hyc : 0 < q * d * (2 * (q - 1)) := Nat.mul_pos (Nat.mul_pos (by omega) hd) (by omega)
  have hycR : (0 : ℝ) < (q : ℝ) * d * (2 * ((q : ℝ) - 1)) := by
    have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    positivity
  set U : ℕ → ℝ := fun i => (u i : ℝ)
  have hlo := hloS_le q hq u j
  have hhi := le_hhiS q hq u
  -- the upper `T_{j-1}`
  have hprev : (match j with | 0 => 0 | i + 1 => 2 * ((q : ℝ) - 1) * U i + H q U i) ≤
      (prevS (2 * (q - 1)) (q * q) u j : ℝ) := by
    cases j with
    | zero => simp [prevS]
    | succ i =>
      simp only [prevS]; push_cast [Nat.cast_sub hq1]
      linarith [hhi i]
  unfold upOut
  refine le_trans ?_ (le_cdiv _ _ hyc)
  refine le_trans ?_ (div_le_div_of_nonneg_right (sub_le_cast _ _) (Nat.cast_nonneg _))
  push_cast [Nat.cast_sub hq1]
  rw [le_div_iff₀ hycR, conv_full q hq]
  have hP : (0 : ℝ) ≤ 2 * P := by positivity
  have k1 := mul_le_mul_of_nonneg_left hprev hP
  have k2 := mul_le_mul_of_nonneg_left hlo hP
  have hc : (q : ℝ) - 1 ≠ 0 := by linarith
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := hdR.ne'
  cases j with
  | zero =>
    simp only [Hm, prevR] at k1 k2 ⊢
    simp only [H] at k2
    have : (1 - 2 * (P : ℝ) / (q * d)) * U 0 * ((q : ℝ) * d * (2 * ((q : ℝ) - 1))) =
        U 0 * ((q : ℝ) * d * (2 * ((q : ℝ) - 1))) - 2 * P * (2 * ((q : ℝ) - 1) * U 0 + 0) := by
      field_simp; ring
    simp only [add_zero, mul_zero] at this ⊢
    nlinarith
  | succ i =>
    simp only [Hm, prevR] at k1 k2 ⊢
    simp only [H] at k2
    have : ((1 - 2 * (P : ℝ) / (q * d)) * U (i + 1) +
        2 * (P : ℝ) / (q * d) * (2 * ((q : ℝ) - 1) - 1) / (2 * ((q : ℝ) - 1)) * U i +
        2 * (P : ℝ) / (q * d) / (2 * ((q : ℝ) - 1)) * (1 - 1 / ((q : ℝ) * q)) * H q U i) *
        ((q : ℝ) * d * (2 * ((q : ℝ) - 1))) =
        U (i + 1) * ((q : ℝ) * d * (2 * ((q : ℝ) - 1))) + 2 * P * (2 * ((q : ℝ) - 1) * U i + H q U i)
          - 2 * P * (2 * ((q : ℝ) - 1) * U (i + 1) + (U i + H q U i / ((q : ℝ) * q))) := by
      field_simp; ring
    rw [this]
    linarith

/-! ### The full lower program -/

/-- The direct lower convolution `full_lower` on a list. -/
def lowGo (x y c Q : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | w :: ws, last, tail =>
    force (((y - x) * c * w + x * (c - 1) * last + x * tail) / (c * y)) fun o =>
    force (((Q - 1) * last + tail) / Q) fun t' =>
    o :: lowGo x y c Q ws w t'

/-- `full_lower(u, q, P, d)` of `verify_general.py` for `q ≠ P`. -/
def fullLow (u : List ℕ) (q P d : ℕ) : List ℕ :=
  lowGo (2 * P) (q * d) (2 * (q - 1)) (q * q) u 0 0

/-- The output of `full_lower` at index `j`. -/
def lowOut (x y c Q : ℕ) (u : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((y - x) * c * u j + x * (c - 1) * lastS u j + x * tS Q u j) / (c * y)

theorem lowGo_length (x y c Q : ℕ) (l : List ℕ) (a b : ℕ) :
    (lowGo x y c Q l a b).length = l.length := by
  induction l generalizing a b with
  | nil => rfl
  | cons w ws ih => simp [lowGo, force_eq, ih]

theorem lowGo_get (x y c Q : ℕ) (l : List ℕ) (u : ℕ → ℕ) (k : ℕ)
    (h : ∀ i < l.length, u (k + i) = l.getD i 0) (i : ℕ) (hi : i < l.length) :
    (lowGo x y c Q l (lastS u k) (tS Q u k)).getD i 0 = lowOut x y c Q u (k + i) := by
  induction l generalizing k i with
  | nil => simp at hi
  | cons w ws ih =>
    have hw : u k = w := by simpa using h 0 (by simp)
    simp only [lowGo, force_eq]
    cases i with
    | zero => simp [lowOut, hw]
    | succ i =>
      simp only [List.getD_cons_succ]
      have e1 : w = lastS u (k + 1) := by simp [lastS, hw]
      have e2 : ((Q - 1) * lastS u k + tS Q u k) / Q = tS Q u (k + 1) := by simp [tS]
      rw [e2]
      conv_lhs => rw [e1]
      rw [ih (k + 1) (fun i hi' => by
        have := h (i + 1) (by simp; omega)
        simpa [show k + 1 + i = k + (i + 1) by omega] using this) i (by simpa using hi)]
      congr 1; omega

/-- The full lower step is below the exact convolution with the full law of `Y`. -/
theorem fullLow_sound (q P d : ℕ) (hq : 2 ≤ q) (hd : 0 < d) (hx : 2 * P ≤ q * d) (l : List ℕ)
    (j : ℕ) (hj : j < l.length) :
    ((fullLow l q P d).getD j 0 : ℝ) ≤
      conv (ptY ((2 * P : ℝ) / (q * d)) (1 / q)) (fun i => (l.getD i 0 : ℝ)) j := by
  set u : ℕ → ℕ := fun i => l.getD i 0 with hu
  have hg := lowGo_get (2 * P) (q * d) (2 * (q - 1)) (q * q) l u 0 (by simp [hu]) j hj
  rw [zero_add] at hg
  rw [show fullLow l q P d = lowGo (2 * P) (q * d) (2 * (q - 1)) (q * q) l (lastS u 0)
    (tS (q * q) u 0) from rfl, hg]
  show _ ≤ conv _ (fun i => (u i : ℝ)) j
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hq1 : 1 ≤ q := by omega
  have hc1 : 1 ≤ 2 * (q - 1) := by omega
  have hcyR : (0 : ℝ) < 2 * ((q : ℝ) - 1) * (q * d) := by
    have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    positivity
  have ht := tS_le q hq u j
  unfold lowOut
  refine le_trans (div_le_real _ _) ?_
  push_cast [Nat.cast_sub hq1, Nat.cast_sub hx, Nat.cast_sub hc1]
  rw [div_le_iff₀ hcyR, conv_full q hq]
  have hP : (0 : ℝ) ≤ 2 * P := by positivity
  have k := mul_le_mul_of_nonneg_left ht hP
  have hc : (q : ℝ) - 1 ≠ 0 := by linarith
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := hdR.ne'
  have hl : ((lastS u j : ℕ) : ℝ) = prevR (fun i => (u i : ℝ)) j := by
    cases j <;> simp [lastS, prevR]
  rw [hl]
  generalize prevR (fun i => (u i : ℝ)) j = z
  generalize Hm q (fun i => (u i : ℝ)) j = hm at k ⊢
  generalize (tS (q * q) u j : ℝ) = t at k ⊢
  have : ((1 - 2 * (P : ℝ) / (q * d)) * (u j : ℝ) +
      2 * (P : ℝ) / (q * d) * (2 * ((q : ℝ) - 1) - 1) / (2 * ((q : ℝ) - 1)) * z +
      2 * (P : ℝ) / (q * d) / (2 * ((q : ℝ) - 1)) * (1 - 1 / ((q : ℝ) * q)) * hm) *
      (2 * ((q : ℝ) - 1) * (q * d)) =
      ((q : ℝ) * d - 2 * P) * (2 * ((q : ℝ) - 1)) * (u j : ℝ) + 2 * P * (2 * ((q : ℝ) - 1) - 1) * z
        + 2 * P * ((1 - 1 / ((q : ℝ) * q)) * hm) := by
    field_simp
  rw [this]
  linarith

/-! ### The dispatcher and the invariant -/

/-- `step(u, q, P, d, mode)` of `verify_general.py`. -/
def step (u : List ℕ) (q P d mode : ℕ) : List ℕ :=
  if mode < 2 ∨ q = P then binStep u q P d (mode != 0) else fullUp u q P d

/-- `full_lower(u, q, P, d)` of `verify_general.py`. -/
def lowStep (u : List ℕ) (q P d : ℕ) : List ℕ :=
  if q = P then binStep u q P d false else fullLow u q P d

theorem binStep_length (u : List ℕ) (q P d : ℕ) (up : Bool) : (binStep u q P d up).length = u.length :=
  binGo_length _ _ _ _ _

theorem step_length (u : List ℕ) (q P d mode : ℕ) : (step u q P d mode).length = u.length := by
  unfold step fullUp; split_ifs
  · exact binStep_length _ _ _ _ _
  · exact upGo_length _ _ _ _ _ _ _ _

theorem lowStep_length (u : List ℕ) (q P d : ℕ) : (lowStep u q P d).length = u.length := by
  unfold lowStep fullLow; split_ifs
  · exact binStep_length _ _ _ _ _
  · exact lowGo_length _ _ _ _ _ _ _

theorem lawPt_nonneg (q P d : ℕ) (hq : 2 ≤ q) (hd : 0 < d) (hx : 2 * P ≤ q * d) (k : ℕ) :
    0 ≤ lawPt q P d k := by
  have hy : (0 : ℝ) < (q : ℝ) * d := by
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have ha0 : (0 : ℝ) ≤ (2 * P : ℝ) / (q * d) := by positivity
  have ha1 : (2 * P : ℝ) / (q * d) ≤ 1 := by
    rw [div_le_one hy]; exact_mod_cast hx
  unfold lawPt; split_ifs
  · exact binPt_nonneg _ ha0 ha1 k
  · have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    refine ptY_nonneg _ _ ha0 ha1 (by positivity) ?_ k
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- **The invariant of the certificate (upper).** If exact masses `v` are dominated by the list `u`
at every index below its length `L`, then after `step(u, q, P, d, 2)` the exact masses of
`J' + Y` (law `lawPt q P d`) are dominated at every index below `L`. -/
theorem step_dominates (q P d : ℕ) (hq : 2 ≤ q) (hd : 0 < d) (hx : 2 * P ≤ q * d) (u : List ℕ)
    (v : ℕ → ℝ) (hv : ∀ i < u.length, v i ≤ u.getD i 0) (j : ℕ) (hj : j < u.length) :
    conv (lawPt q P d) v j ≤ ((step u q P d 2).getD j 0 : ℝ) := by
  refine le_trans (conv_mono _ _ _ (lawPt_nonneg q P d hq hd hx) j
    (fun i hi => hv i (lt_of_le_of_lt hi hj))) ?_
  have hy : 0 < q * d := Nat.mul_pos (by omega) hd
  unfold lawPt step
  by_cases h : q = P
  · rw [if_pos h, if_pos (Or.inr h)]
    exact binUp_sound q P d hy hx u j hj
  · rw [if_neg h, if_neg (by simp [h])]
    exact fullUp_sound q P d hq hd u j hj

/-- The binary upper invariant (mode `1`). -/
theorem step_one_dominates (q P d : ℕ) (hy : 0 < q * d) (hx : 2 * P ≤ q * d) (u : List ℕ)
    (v : ℕ → ℝ) (hv : ∀ i < u.length, v i ≤ u.getD i 0) (j : ℕ) (hj : j < u.length) :
    conv (binPt ((2 * P : ℝ) / (q * d))) v j ≤ ((step u q P d 1).getD j 0 : ℝ) := by
  have hyR : (0 : ℝ) < (q : ℝ) * d := by exact_mod_cast hy
  have ha0 : (0 : ℝ) ≤ (2 * P : ℝ) / (q * d) := by positivity
  have ha1 : (2 * P : ℝ) / (q * d) ≤ 1 := by rw [div_le_one hyR]; exact_mod_cast hx
  refine le_trans (conv_mono _ _ _ (binPt_nonneg _ ha0 ha1) j
    (fun i hi => hv i (lt_of_le_of_lt hi hj))) ?_
  exact binUp_sound q P d hy hx u j hj

/-- **The invariant of the certificate (lower), mode `0`.** -/
theorem step_zero_dominated (q P d : ℕ) (hy : 0 < q * d) (hx : 2 * P ≤ q * d) (u : List ℕ)
    (v : ℕ → ℝ) (hv : ∀ i < u.length, (u.getD i 0 : ℝ) ≤ v i) (j : ℕ) (hj : j < u.length) :
    ((step u q P d 0).getD j 0 : ℝ) ≤ conv (binPt ((2 * P : ℝ) / (q * d))) v j := by
  have hyR : (0 : ℝ) < (q : ℝ) * d := by exact_mod_cast hy
  have ha0 : (0 : ℝ) ≤ (2 * P : ℝ) / (q * d) := by positivity
  have ha1 : (2 * P : ℝ) / (q * d) ≤ 1 := by rw [div_le_one hyR]; exact_mod_cast hx
  refine le_trans (binLo_sound q P d hy hx u j hj) ?_
  exact conv_mono _ _ _ (binPt_nonneg _ ha0 ha1) j (fun i hi => hv i (lt_of_le_of_lt hi hj))

/-- **The invariant of the certificate (lower), `full_lower`.** -/
theorem lowStep_dominated (q P d : ℕ) (hq : 2 ≤ q) (hd : 0 < d) (hx : 2 * P ≤ q * d) (u : List ℕ)
    (v : ℕ → ℝ) (hv : ∀ i < u.length, (u.getD i 0 : ℝ) ≤ v i) (j : ℕ) (hj : j < u.length) :
    ((lowStep u q P d).getD j 0 : ℝ) ≤ conv (lawPt q P d) v j := by
  refine le_trans ?_ (conv_mono _ _ _ (lawPt_nonneg q P d hq hd hx) j
    (fun i hi => hv i (lt_of_le_of_lt hi hj)))
  have hy : 0 < q * d := Nat.mul_pos (by omega) hd
  unfold lawPt lowStep
  by_cases h : q = P
  · rw [if_pos h, if_pos h]
    exact binLo_sound q P d hy hx u j hj
  · rw [if_neg h, if_neg h]
    exact fullLow_sound q P d hq hd hx u j hj

/-- Pointwise domination below `L` gives the bound for every nonnegative `g` on the retained states:
`∑_{j<L} conv p v j · g j ≤ ∑_{j<L} out_j · g j`, i.e. `W · E[g(J'+Y) 1[J'+Y < L]] ≤ ∑ out_j g j`
when `v j = W Pr(J' = j)`. -/
theorem expect_le_of_dominated (p v : ℕ → ℝ) (out : List ℕ) (L : ℕ)
    (h : ∀ j < L, conv p v j ≤ (out.getD j 0 : ℝ)) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ j ∈ range L, conv p v j * g j ≤ ∑ j ∈ range L, (out.getD j 0 : ℝ) * g j :=
  sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (h j (mem_range.mp hj)) (hg j)

/-! ### Sanity checks against `verify_general.py`

With `u = [10^12, 3·10^9, 5·10^7, 7·10^5, 0, 11]`, the Python functions give
`step(u,19,18,30,2)`, `step(u,19,18,30,1)`, `step(u,19,18,30,0)`, `step(u,13,13,20,2)` and
`full_lower(u,19,18,30)` as below. -/

example : step [10 ^ 12, 3 * 10 ^ 9, 5 * 10 ^ 7, 7 * 10 ^ 5, 0, 11] 19 18 30 2 =
    [936842105264, 64214035088, 1980578802, 13820877, 158423, 1555] := by decide

example : step [10 ^ 12, 3 * 10 ^ 9, 5 * 10 ^ 7, 7 * 10 ^ 5, 0, 11] 19 18 30 1 =
    [936842105264, 65968421053, 236315790, 3813685, 44211, 11] := by decide

example : step [10 ^ 12, 3 * 10 ^ 9, 5 * 10 ^ 7, 7 * 10 ^ 5, 0, 11] 19 18 30 0 =
    [936842105263, 65968421052, 236315789, 3813684, 44210, 10] := by decide

example : step [10 ^ 12, 3 * 10 ^ 9, 5 * 10 ^ 7, 7 * 10 ^ 5, 0, 11] 13 13 20 2 =
    [900000000000, 102700000000, 345000000, 5630000, 70000, 10] := by decide

example : lowStep [10 ^ 12, 3 * 10 ^ 9, 5 * 10 ^ 7, 7 * 10 ^ 5, 0, 11] 19 18 30 =
    [936842105263, 64214035087, 1980578801, 13820876, 158422, 1554] := by decide

end CertStep

end NDCS
