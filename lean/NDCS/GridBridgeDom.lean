/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Sections 5 and 8: the truncated laws are dominated by the full laws

`NDCS/GridCase.lean` and `NDCS/GridCaseCap.lean` state the stage costs as expectations over
independent variables `Y_i` with the paper's law `eq:y` *truncated at `R_i`* (`GridCase.lawY`: the
tail `Pr(Y_i ≥ R_i)` is put at `R_i`), so that the expectations are finite sums. The certificate
(`NDCS/GridRun.lean`) works with the *untruncated* laws `CertStep.lawPt` on all of `ℕ` and their
exact convolutions. This file proves that the truncated expectations are bounded by the untruncated
ones (ROADMAP, Theorem 4 gap 1).

## The comparison (`min(Y_i, R_i) ≤ Y_i`)

For a law with point masses `m` let `surv m j = 1 - ∑_{i<j} m i` (`Pr(J ≥ j)` for a probability
law). We prove, for point masses only (no measure theory):

* `surv_conv`: `surv (m * p) j = surv p j + ∑_{y<j} p y · surv m (j - y)`;
* `surv_conv_le`: the survival function of a convolution is monotone in the survival functions of
  the factors (an Abel summation, `abel_le`);
* `surv_iterConv_le`: hence, if `surv (pt i) ≤ surv (pf i)` at every stage, the masses of
  `J'_t = ∑ Y_i^t` have survival function at most that of `J'_f = ∑ Y_i^f`;
* `expect_le`: for `G` nondecreasing and nonnegative, all `N` and all `M ≥ N`,
  `∑_{j<N} Pr(J'_t = j) G j ≤ ∑_{j<M} Pr(J'_f = j) G j + surv(J'_f)(M) · G N`
  (provided `Pr(J'_t ≥ N) ≥ 0`, which holds for laws of total mass at most one);
* `surv_iterConv_vanish`: `surv(J'_f)(M) → 0` as `M → ∞` (`Vanish`), so the error term disappears.

For the laws of the paper: the truncated law `lawT (lawY …) R i` has survival function
`uY j` for `j ≤ R_i` and `0` beyond (`surv_lawT`), the full law `lawPt q P d` has survival function
`uY j` (`surv_ptY`) or the binary one (`surv_binPt`, equal to the truncated one when `R_i = 1`).

## Main results

* `Ex_trunc_le`: **the stage expectation with the truncated `Y`'s is at most the untruncated one,
  up to the vanishing error.** For `G` nondecreasing and nonnegative on `[1, ∞)` and `M ≥ N`
  (`N > ∑_{i<k} R_i`):
  `E G(∏_{i<k} 2^{min(Y_i, R_i)}) ≤ ∑_{j<M} iterConv lawPt k j · G(2^j) + surv(…)(M) · G(2^N)`,
  where `iterConv lawPt k` are the exact masses of `J' = ∑_{i<k} Y_i` for independent `Y_i` with the
  laws `CertStep.lawPt (q i) (P i) (2 P_i - t_i)` on all of `ℕ`.
* `Ex_trunc_le_full`: hence, if every partial sum `∑_{j<M} iterConv lawPt k j · G(2^j)` (`M ≥ M₀`) is
  at most `B`, then so is the truncated expectation: `E G(∏ 2^{min(Y_i,R_i)}) ≤ E G(∏ 2^{Y_i})`.

The hypotheses are those of `GridCase.GridHyp` (`1 ≤ P_i`, `t_i ≤ P_i`, `2 ≤ q_i`) and `R_i = 1`
where `q_i = P_i` (the binary law of `lawPt`); unlike `GridCase.grid_cert_criterion` no lower bound
`R_i ≥ L` is needed. Downstream, `NDCS/GridBridge.lean` applies `Ex_trunc_le` to every stage and row
of a grid case.
-/
import NDCS.GridCaseCert
import Mathlib.Data.Real.Archimedean

namespace NDCS

namespace GridBridge

open Finset CertStep GridCase

/-! ## Survival functions -/

/-- `surv m j = 1 - ∑_{i<j} m i`: the probability `Pr(J ≥ j)` for a probability law `m`. -/
noncomputable def surv (m : ℕ → ℝ) (j : ℕ) : ℝ := 1 - ∑ i ∈ range j, m i

theorem surv_zero (m : ℕ → ℝ) : surv m 0 = 1 := by simp [surv]

theorem surv_succ (m : ℕ → ℝ) (j : ℕ) : surv m (j + 1) = surv m j - m j := by
  simp only [surv, sum_range_succ]; ring

theorem mass_eq (m : ℕ → ℝ) (j : ℕ) : m j = surv m j - surv m (j + 1) := by
  rw [surv_succ]; ring

theorem surv_anti (m : ℕ → ℝ) (hm : ∀ i, 0 ≤ m i) : Antitone (surv m) :=
  antitone_nat_of_succ_le fun j => by rw [surv_succ]; linarith [hm j]

theorem surv_le_one (m : ℕ → ℝ) (hm : ∀ i, 0 ≤ m i) (j : ℕ) : surv m j ≤ 1 := by
  have := surv_anti m hm (Nat.zero_le j); rwa [surv_zero] at this

/-- `conv p m` is nonnegative for nonnegative `p` and `m`. -/
theorem conv_nonneg' (p m : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hm : ∀ i, 0 ≤ m i) (j : ℕ) :
    0 ≤ conv p m j :=
  sum_nonneg fun k _ => mul_nonneg (hp k) (hm _)

/-- **The survival function of a convolution.** -/
theorem surv_conv (p m : ℕ → ℝ) (j : ℕ) :
    surv (conv p m) j = surv p j + ∑ y ∈ range j, p y * surv m (j - y) := by
  have h := conv_sum p m (fun _ => 1) j
  simp only [mul_one] at h
  unfold surv
  rw [h]
  have : ∀ y ∈ range j, p y * (1 - ∑ i ∈ range (j - y), m i) =
      p y - p y * ∑ i ∈ range (j - y), m i := fun y _ => by ring
  rw [sum_congr rfl this, sum_sub_distrib]
  ring

/-! ## Abel summation -/

/-- `∑_{y<j} (S y - S (y+1)) a y + S j a j = S 0 a 0 + ∑_{y<j} S (y+1) (a (y+1) - a y)`. -/
theorem abel (S a : ℕ → ℝ) : ∀ j : ℕ,
    ∑ y ∈ range j, (S y - S (y + 1)) * a y + S j * a j =
      S 0 * a 0 + ∑ y ∈ range j, S (y + 1) * (a (y + 1) - a y)
  | 0 => by simp
  | j + 1 => by
    have ih := abel S a j
    rw [sum_range_succ, sum_range_succ]
    linear_combination ih

/-- The Abel sum is monotone in `S` (with `S 0` fixed) when `a` is nondecreasing on `[0, j]`. -/
theorem abel_le (S S' a : ℕ → ℝ) (j : ℕ) (h0 : S 0 = S' 0) (hS : ∀ y, S y ≤ S' y)
    (ha : ∀ y < j, a y ≤ a (y + 1)) :
    ∑ y ∈ range j, (S y - S (y + 1)) * a y + S j * a j ≤
      ∑ y ∈ range j, (S' y - S' (y + 1)) * a y + S' j * a j := by
  rw [abel, abel, h0]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro y hy
  exact mul_le_mul_of_nonneg_right (hS _) (by linarith [ha y (mem_range.1 hy)])

/-- **Monotonicity of the survival function of a convolution.** -/
theorem surv_conv_le (pt pf mt mf : ℕ → ℝ) (hpt : ∀ i, 0 ≤ pt i) (hmf : ∀ i, 0 ≤ mf i)
    (hp : ∀ j, surv pt j ≤ surv pf j) (hm : ∀ j, surv mt j ≤ surv mf j) (j : ℕ) :
    surv (conv pt mt) j ≤ surv (conv pf mf) j := by
  set a : ℕ → ℝ := fun y => surv mf (j - y)
  have hrepr : ∀ p : ℕ → ℝ, surv (conv p mf) j =
      ∑ y ∈ range j, (surv p y - surv p (y + 1)) * a y + surv p j * a j := by
    intro p
    rw [surv_conv]
    simp only [a, Nat.sub_self, surv_zero, mul_one]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun y _ => by rw [← mass_eq]
  calc surv (conv pt mt) j = surv pt j + ∑ y ∈ range j, pt y * surv mt (j - y) := surv_conv _ _ _
    _ ≤ surv pt j + ∑ y ∈ range j, pt y * surv mf (j - y) :=
        add_le_add le_rfl (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hm _) (hpt y))
    _ = surv (conv pt mf) j := (surv_conv _ _ _).symm
    _ ≤ surv (conv pf mf) j := by
        rw [hrepr, hrepr]
        apply abel_le _ _ _ j (by rw [surv_zero, surv_zero]) hp
        intro y hy
        exact surv_anti mf hmf (by omega)

theorem surv_conv_nonneg (p m : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hSp : ∀ j, 0 ≤ surv p j)
    (hSm : ∀ j, 0 ≤ surv m j) (j : ℕ) : 0 ≤ surv (conv p m) j := by
  rw [surv_conv]
  exact add_nonneg (hSp j) (sum_nonneg fun y _ => mul_nonneg (hp y) (hSm _))

theorem surv_delta0 (j : ℕ) : surv GridCert.delta0 j = if j = 0 then 1 else 0 := by
  induction j with
  | zero => simp [surv_zero]
  | succ j ih =>
    rw [surv_succ, ih]
    by_cases hj : j = 0
    · subst hj; simp [GridCert.delta0]
    · simp [GridCert.delta0, hj]

theorem surv_delta0_nonneg (j : ℕ) : 0 ≤ surv GridCert.delta0 j := by
  rw [surv_delta0]; split_ifs <;> norm_num

theorem delta0_nonneg (j : ℕ) : 0 ≤ GridCert.delta0 j := by
  unfold GridCert.delta0; split_ifs <;> norm_num

/-! ## Iterated convolutions -/

theorem iterConv_nonneg (p : ℕ → ℕ → ℝ) (K : ℕ) (hp : ∀ i < K, ∀ y, 0 ≤ p i y) :
    ∀ k ≤ K, ∀ j, 0 ≤ iterConv p k j
  | 0, _, j => delta0_nonneg j
  | k + 1, hk, j => conv_nonneg' _ _ (hp k (by omega)) (iterConv_nonneg p K hp k (by omega)) j

theorem surv_iterConv_nonneg (p : ℕ → ℕ → ℝ) (K : ℕ) (hp : ∀ i < K, ∀ y, 0 ≤ p i y)
    (hS : ∀ i < K, ∀ j, 0 ≤ surv (p i) j) : ∀ k ≤ K, ∀ j, 0 ≤ surv (iterConv p k) j
  | 0, _, j => surv_delta0_nonneg j
  | k + 1, hk, j => surv_conv_nonneg _ _ (hp k (by omega)) (hS k (by omega))
      (surv_iterConv_nonneg p K hp hS k (by omega)) j

/-- **Domination of the sums.** -/
theorem surv_iterConv_le (pt pf : ℕ → ℕ → ℝ) (K : ℕ) (hpt : ∀ i < K, ∀ y, 0 ≤ pt i y)
    (hpf : ∀ i < K, ∀ y, 0 ≤ pf i y) (hle : ∀ i < K, ∀ j, surv (pt i) j ≤ surv (pf i) j) :
    ∀ k ≤ K, ∀ j, surv (iterConv pt k) j ≤ surv (iterConv pf k) j
  | 0, _, _ => le_rfl
  | k + 1, hk, j => surv_conv_le _ _ _ _ (hpt k (by omega))
      (iterConv_nonneg pf K hpf k (by omega)) (hle k (by omega))
      (surv_iterConv_le pt pf K hpt hpf hle k (by omega)) j

/-! ## Expectations of nondecreasing functions -/

/-- **The expectation comparison.** For `G` nondecreasing and nonnegative, the expectation of `G`
under the masses `mt` (all of them below `N`, or at least `Pr(J_t ≥ N) ≥ 0`) is at most the partial
expectation under `mf` up to any `M ≥ N`, plus `Pr(J_f ≥ M) G N`. -/
theorem expect_le (mt mf G : ℕ → ℝ) (hmf : ∀ i, 0 ≤ mf i) (hle : ∀ j, surv mt j ≤ surv mf j)
    (hG : Monotone G) (hG0 : ∀ j, 0 ≤ G j) (N : ℕ) (hSN : 0 ≤ surv mt N) (M : ℕ) (hNM : N ≤ M) :
    ∑ j ∈ range N, mt j * G j ≤ ∑ j ∈ range M, mf j * G j + surv mf M * G N := by
  have e : ∀ (m g : ℕ → ℝ) (n : ℕ), ∑ j ∈ range n, m j * g j =
      ∑ j ∈ range n, (surv m j - surv m (j + 1)) * g j :=
    fun m g n => sum_congr rfl fun j _ => by rw [← mass_eq]
  have hGN : 0 ≤ surv mt N * G N := mul_nonneg hSN (hG0 N)
  -- `G' j = G (min j N)`
  set G' : ℕ → ℝ := fun j => G (min j N)
  have hstep : ∑ j ∈ range N, (surv mf j - surv mf (j + 1)) * G j + surv mf N * G N =
      ∑ j ∈ range M, (surv mf j - surv mf (j + 1)) * G' j + surv mf M * G' M := by
    rw [abel, abel]
    simp only [G', Nat.zero_min]
    congr 1
    obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hNM
    rw [sum_range_add]
    have h0 : ∑ y ∈ range D, surv mf (N + y + 1) *
        (G (min (N + y + 1) N) - G (min (N + y) N)) = 0 :=
      sum_eq_zero fun y _ => by
        rw [show min (N + y + 1) N = N by omega, show min (N + y) N = N by omega]; ring
    rw [h0, add_zero]
    exact sum_congr rfl fun y hy => by
      have := mem_range.1 hy
      rw [show min (y + 1) N = y + 1 by omega, show min y N = y by omega]
  have hb := abel_le (surv mt) (surv mf) G N (by rw [surv_zero, surv_zero]) hle
    (fun y _ => hG (Nat.le_succ y))
  rw [← e mt G N, hstep, ← e mf G' M] at hb
  have hd : ∑ j ∈ range M, mf j * G' j ≤ ∑ j ∈ range M, mf j * G j :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hG (min_le_left _ _)) (hmf j)
  have hM : G' M = G N := by simp only [G', min_eq_right hNM]
  rw [hM] at hb
  linarith

/-! ## Vanishing of the survival functions -/

/-- `f j → 0` from above: `f j ≤ ε` for all large `j`. -/
def Vanish (f : ℕ → ℝ) : Prop := ∀ ε > 0, ∃ N, ∀ j ≥ N, f j ≤ ε

/-- `Pr(J + Y ≥ a + b) ≤ Pr(J ≥ a) + Pr(Y ≥ b)`. -/
theorem surv_conv_add_le (p m : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hSp : ∀ j, 0 ≤ surv p j)
    (hm : ∀ i, 0 ≤ m i) (hSm : ∀ j, 0 ≤ surv m j) (a b : ℕ) :
    surv (conv p m) (b + a) ≤ surv m a + surv p b := by
  rw [surv_conv, sum_range_add]
  have h1 : ∑ y ∈ range b, p y * surv m (b + a - y) ≤ surv m a * ∑ y ∈ range b, p y := by
    rw [mul_sum]
    exact sum_le_sum fun y hy => by
      rw [mul_comm (surv m a)]
      exact mul_le_mul_of_nonneg_left (surv_anti m hm (by have := mem_range.1 hy; omega)) (hp y)
  have h2 : ∑ y ∈ range a, p (b + y) * surv m (b + a - (b + y)) ≤ ∑ y ∈ range a, p (b + y) :=
    sum_le_sum fun y _ => by
      have := surv_le_one m hm (b + a - (b + y))
      nlinarith [hp (b + y)]
  have hsum : ∑ y ∈ range a, p (b + y) = surv p b - surv p (b + a) := by
    unfold surv; rw [sum_range_add]; ring
  have hb : ∑ y ∈ range b, p y = 1 - surv p b := by unfold surv; ring
  have := hSp b
  have := hSm a
  rw [hb] at h1
  nlinarith

theorem vanish_surv_conv (p m : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hSp : ∀ j, 0 ≤ surv p j)
    (hm : ∀ i, 0 ≤ m i) (hSm : ∀ j, 0 ≤ surv m j) (hvp : Vanish (surv p)) (hvm : Vanish (surv m)) :
    Vanish (surv (conv p m)) := by
  intro ε hε
  obtain ⟨A, hA⟩ := hvm (ε / 2) (by linarith)
  obtain ⟨Bn, hB⟩ := hvp (ε / 2) (by linarith)
  refine ⟨Bn + A, fun j hj => ?_⟩
  have e : j = (j - A) + A := by omega
  rw [e]
  have := surv_conv_add_le p m hp hSp hm hSm A (j - A)
  have := hA A le_rfl
  have := hB (j - A) (by omega)
  linarith

theorem vanish_surv_delta0 : Vanish (surv GridCert.delta0) := fun ε hε =>
  ⟨1, fun j hj => by rw [surv_delta0, if_neg (by omega)]; exact hε.le⟩

/-- **The survival function of `J' = ∑_{i<k} Y_i` vanishes at infinity.** -/
theorem vanish_surv_iterConv (p : ℕ → ℕ → ℝ) (K : ℕ) (hp : ∀ i < K, ∀ y, 0 ≤ p i y)
    (hS : ∀ i < K, ∀ j, 0 ≤ surv (p i) j) (hv : ∀ i < K, Vanish (surv (p i))) :
    ∀ k ≤ K, Vanish (surv (iterConv p k))
  | 0, _ => vanish_surv_delta0
  | k + 1, hk => vanish_surv_conv _ _ (hp k (by omega)) (hS k (by omega))
      (iterConv_nonneg p K hp k (by omega)) (surv_iterConv_nonneg p K hp hS k (by omega))
      (hv k (by omega)) (vanish_surv_iterConv p K hp hS hv k (by omega))

/-! ## The laws of the paper and of the certificate -/

theorem uY_zero (a x : ℝ) : uY a x 0 = 1 := rfl

theorem uY_one (a x : ℝ) : uY a x 1 = a := rfl

/-- The full law `ptY` has survival function `uY`. -/
theorem surv_ptY (a x : ℝ) : ∀ j, surv (ptY a x) j = uY a x j
  | 0 => by rw [surv_zero]; rfl
  | j + 1 => by rw [surv_succ, surv_ptY a x j]; unfold ptY; ring

/-- The binary law has survival function `1, a, 0, 0, …`. -/
theorem surv_binPt (a x : ℝ) (j : ℕ) : surv (binPt a) j = if j ≤ 1 then uY a x j else 0 := by
  induction j with
  | zero => rw [surv_zero, if_pos (by omega)]; rfl
  | succ j ih =>
    rw [surv_succ, ih]
    rcases Nat.lt_or_ge j 2 with h | h
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simp [binPt, uY]
      · simp [binPt, uY]
    · rw [if_neg (by omega), if_neg (by omega)]
      simp [binPt, show j ≠ 0 by omega, show j ≠ 1 by omega]

/-- The law `π` truncated at `R` (point masses of `min(Y, R)`) has survival function `uY` up to
`R` and `0` beyond. -/
theorem surv_trunc (a x : ℝ) (R : ℕ) (j : ℕ) :
    surv (fun y => if y ≤ R then piY a x R y else 0) j = if j ≤ R then uY a x j else 0 := by
  induction j with
  | zero => rw [surv_zero, if_pos (Nat.zero_le _)]; rfl
  | succ j ih =>
    rw [surv_succ, ih]
    by_cases h1 : j + 1 ≤ R
    · rw [if_pos (by omega), if_pos h1, if_pos (by omega)]
      unfold piY; rw [if_pos (by omega)]; ring
    · rw [if_neg h1]
      by_cases h2 : j = R
      · subst h2; rw [if_pos le_rfl, if_pos le_rfl]; unfold piY; rw [if_neg (lt_irrefl _)]; ring
      · rw [if_neg (by omega), if_neg (by omega)]; ring

theorem uY_le_half_pow (a x : ℝ) (ha1 : a ≤ 1) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (s : ℕ) : uY a x (s + 2) ≤ (1 / 2) ^ s := by
  simp only [uY]
  have h1x : 1 ≤ 2 * (1 - x) := by linarith
  have hX : 0 ≤ x ^ (2 * s + 1) := pow_nonneg hx0 _
  rw [div_le_iff₀ (by linarith)]
  have hpow : x ^ (2 * s + 1) ≤ (1 / 2) ^ s := by
    calc x ^ (2 * s + 1) ≤ (1 / 2) ^ (2 * s + 1) := pow_le_pow_left₀ hx0 hx _
      _ ≤ (1 / 2) ^ s := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hh : (0 : ℝ) ≤ (1 / 2) ^ s := by positivity
  nlinarith

theorem vanish_uY (a x : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Vanish (uY a x) := by
  intro ε hε
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 2)
  have hn : (1 / 2 : ℝ) ^ n < ε := by
    rw [div_pow, one_pow, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn'; linarith
  refine ⟨n + 2, fun j hj => ?_⟩
  have := uY_anti a x ha0 ha1 hx0 hx hj
  have := uY_le_half_pow a x ha1 hx0 hx n
  linarith

/-- The parameters of `lawPt q P d` lie in the admissible range. -/
theorem lawPt_params (q P d : ℕ) (hq : 2 ≤ q) (hd : 0 < d) (hx : 2 * P ≤ q * d) :
    0 ≤ (2 * P : ℝ) / (q * d) ∧ (2 * P : ℝ) / (q * d) ≤ 1 ∧ 0 ≤ 1 / (q : ℝ) ∧
      1 / (q : ℝ) ≤ 1 / 2 := by
  have hy : (0 : ℝ) < (q : ℝ) * d := by
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · rw [div_le_one hy]; exact_mod_cast hx
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

theorem surv_lawPt (q P d : ℕ) (j : ℕ) :
    surv (lawPt q P d) j = if q = P then (if j ≤ 1 then uY ((2 * P : ℝ) / (q * d)) (1 / q) j else 0)
      else uY ((2 * P : ℝ) / (q * d)) (1 / q) j := by
  unfold lawPt
  split_ifs
  · rw [surv_binPt _ (1 / (q : ℝ)), if_pos ‹_›]
  · rw [surv_binPt _ (1 / (q : ℝ)), if_neg ‹_›]
  · exact surv_ptY _ _ j

theorem surv_lawPt_nonneg (q P d : ℕ) (hq : 2 ≤ q) (hd : 0 < d) (hx : 2 * P ≤ q * d) (j : ℕ) :
    0 ≤ surv (lawPt q P d) j := by
  obtain ⟨h1, -, h3, h4⟩ := lawPt_params q P d hq hd hx
  rw [surv_lawPt]
  split_ifs <;> first | exact le_rfl | exact uY_nonneg _ _ h1 h3 h4 j

theorem vanish_surv_lawPt (q P d : ℕ) (hq : 2 ≤ q) (hd : 0 < d) (hx : 2 * P ≤ q * d) :
    Vanish (surv (lawPt q P d)) := by
  obtain ⟨h1, h2, h3, h4⟩ := lawPt_params q P d hq hd hx
  intro ε hε
  obtain ⟨N, hN⟩ := vanish_uY _ _ h1 h2 h3 h4 ε hε
  refine ⟨N + 2, fun j hj => ?_⟩
  rw [surv_lawPt]
  split_ifs with h h'
  · omega
  · exact hε.le
  · exact hN j (by omega)

/-! ## The truncated law of `GridCase` against `lawPt` -/

/-- The full law of the certificate at the stage `i` of a grid case: `lawPt q P (2P - t)`. -/
noncomputable def fullLaw (q P t : ℕ → ℕ) (i : ℕ) : ℕ → ℝ := lawPt (q i) (P i) (2 * P i - t i)

theorem fullLaw_ok (q P t : ℕ → ℕ) (i : ℕ) (hP : 1 ≤ P i) (ht : t i ≤ P i) (hq : 2 ≤ q i) :
    2 ≤ q i ∧ 0 < 2 * P i - t i ∧ 2 * P i ≤ q i * (2 * P i - t i) := by
  refine ⟨hq, by omega, ?_⟩
  calc 2 * P i ≤ 2 * (2 * P i - t i) := by omega
    _ ≤ q i * (2 * P i - t i) := Nat.mul_le_mul_right _ hq

theorem lawT_lawY_nonneg (q P t R : ℕ → ℕ) (i : ℕ) (hP : 1 ≤ P i) (ht : t i ≤ P i)
    (hq : 2 ≤ q i) (y : ℕ) : 0 ≤ lawT (lawY q P t R) R i y := by
  obtain ⟨hq', hd, hx⟩ := fullLaw_ok q P t i hP ht hq
  have ha := aq_eq q P t i hP ht (by omega)
  obtain ⟨h1, h2, h3, h4⟩ := lawPt_params (q i) (P i) _ hq' hd hx
  unfold lawT lawY
  split_ifs
  · rw [ha]; exact piY_nonneg _ _ h1 h2 h3 h4 _ _
  · exact le_rfl

theorem surv_lawT_lawY (q P t R : ℕ → ℕ) (i : ℕ) (hP : 1 ≤ P i) (ht : t i ≤ P i)
    (hq : 1 ≤ q i) (j : ℕ) :
    surv (lawT (lawY q P t R) R i) j = if j ≤ R i then
      uY ((2 * P i : ℝ) / (q i * ((2 * P i - t i : ℕ) : ℝ))) (1 / q i) j else 0 := by
  have ha := aq_eq q P t i hP ht hq
  have := surv_trunc (Slice.aq q (deltaS P t) i) (1 / (q i : ℝ)) (R i) j
  unfold lawT lawY
  rw [this, ha]

theorem surv_lawT_lawY_nonneg (q P t R : ℕ → ℕ) (i : ℕ) (hP : 1 ≤ P i) (ht : t i ≤ P i)
    (hq : 2 ≤ q i) (j : ℕ) : 0 ≤ surv (lawT (lawY q P t R) R i) j := by
  obtain ⟨hq', hd, hx⟩ := fullLaw_ok q P t i hP ht hq
  obtain ⟨h1, -, h3, h4⟩ := lawPt_params (q i) (P i) _ hq' hd hx
  rw [surv_lawT_lawY q P t R i hP ht (by omega)]
  split_ifs
  · exact uY_nonneg _ _ h1 h3 h4 j
  · exact le_rfl

/-- **`min(Y_i, R_i)` is stochastically below `Y_i`.** -/
theorem surv_lawT_le (q P t R : ℕ → ℕ) (i : ℕ) (hP : 1 ≤ P i) (ht : t i ≤ P i)
    (hq : 2 ≤ q i) (hR1 : q i = P i → R i = 1) (j : ℕ) :
    surv (lawT (lawY q P t R) R i) j ≤ surv (fullLaw q P t i) j := by
  obtain ⟨hq', hd, hx⟩ := fullLaw_ok q P t i hP ht hq
  obtain ⟨h1, -, h3, h4⟩ := lawPt_params (q i) (P i) _ hq' hd hx
  rw [surv_lawT_lawY q P t R i hP ht (by omega)]
  unfold fullLaw
  rw [surv_lawPt]
  by_cases hqP : q i = P i
  · rw [if_pos hqP, hR1 hqP]
  · rw [if_neg hqP]
    split_ifs
    · exact le_rfl
    · exact uY_nonneg _ _ h1 h3 h4 j

theorem massY_eq_iterConv' (π : ℕ → ℕ → ℝ) (R : ℕ → ℕ) :
    ∀ k, massY π R k = iterConv (lawT π R) k
  | 0 => rfl
  | k + 1 => by simp only [massY, iterConv, massY_eq_iterConv' π R k]

/-! ## The stage expectation -/

/-- **Truncated against full laws, with an explicit error.** For `G` nondecreasing and nonnegative on
`[1, ∞)`, the expectation of `G(∏_{i<k} 2^{Y_i})` with the truncated laws of `GridCase` is at most
the partial expectation of `G(2^{J'})` under the full laws `lawPt` up to `M`, plus
`Pr(J' ≥ M) G(2^N)`. -/
theorem Ex_trunc_le (q P t R : ℕ → ℕ) (k : ℕ) (hP : ∀ i < k, 1 ≤ P i) (ht : ∀ i < k, t i ≤ P i)
    (hq : ∀ i < k, 2 ≤ q i) (hR1 : ∀ i < k, q i = P i → R i = 1) (G : ℝ → ℝ)
    (hG : ∀ x y : ℝ, 1 ≤ x → x ≤ y → G x ≤ G y) (hG0 : ∀ x : ℝ, 1 ≤ x → 0 ≤ G x)
    (N : ℕ) (hN : ∑ i ∈ range k, R i < N) (M : ℕ) (hNM : N ≤ M) :
    Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
        (fun v => G (∏ i ∈ range k, v i)) (fun _ => 1) ≤
      ∑ j ∈ range M, iterConv (fullLaw q P t) k j * G (2 ^ j) +
        surv (iterConv (fullLaw q P t) k) M * G (2 ^ N) := by
  rw [Ex_pow_mass (lawY q P t R) R k N hN G, massY_eq_iterConv']
  have hpt : ∀ i < k, ∀ y, 0 ≤ lawT (lawY q P t R) R i y :=
    fun i hi y => lawT_lawY_nonneg q P t R i (hP i hi) (ht i hi) (hq i hi) y
  have hpf : ∀ i < k, ∀ y, 0 ≤ fullLaw q P t i y := fun i hi y => by
    obtain ⟨h1, h2, h3⟩ := fullLaw_ok q P t i (hP i hi) (ht i hi) (hq i hi)
    exact lawPt_nonneg _ _ _ h1 h2 h3 y
  have hSt : ∀ i < k, ∀ j, 0 ≤ surv (lawT (lawY q P t R) R i) j :=
    fun i hi j => surv_lawT_lawY_nonneg q P t R i (hP i hi) (ht i hi) (hq i hi) j
  have h1pow : ∀ j : ℕ, (1 : ℝ) ≤ 2 ^ j := fun j => one_le_pow₀ (by norm_num)
  exact expect_le _ _ (fun j => G (2 ^ j)) (iterConv_nonneg _ k hpf k le_rfl)
    (surv_iterConv_le _ _ k hpt hpf
      (fun i hi j => surv_lawT_le q P t R i (hP i hi) (ht i hi) (hq i hi) (hR1 i hi) j) k le_rfl)
    (fun a b hab => hG _ _ (h1pow a) (pow_le_pow_right₀ (by norm_num) hab))
    (fun j => hG0 _ (h1pow j)) N (surv_iterConv_nonneg _ k hpt hSt k le_rfl N) M hNM

theorem vanish_fullLaw (q P t : ℕ → ℕ) (k : ℕ) (hP : ∀ i < k, 1 ≤ P i) (ht : ∀ i < k, t i ≤ P i)
    (hq : ∀ i < k, 2 ≤ q i) : Vanish (surv (iterConv (fullLaw q P t) k)) := by
  have hpf : ∀ i < k, ∀ y, 0 ≤ fullLaw q P t i y := fun i hi y => by
    obtain ⟨h1, h2, h3⟩ := fullLaw_ok q P t i (hP i hi) (ht i hi) (hq i hi)
    exact lawPt_nonneg _ _ _ h1 h2 h3 y
  refine vanish_surv_iterConv _ k hpf (fun i hi j => ?_) (fun i hi => ?_) k le_rfl
  · obtain ⟨h1, h2, h3⟩ := fullLaw_ok q P t i (hP i hi) (ht i hi) (hq i hi)
    exact surv_lawPt_nonneg _ _ _ h1 h2 h3 j
  · obtain ⟨h1, h2, h3⟩ := fullLaw_ok q P t i (hP i hi) (ht i hi) (hq i hi)
    exact vanish_surv_lawPt _ _ _ h1 h2 h3

theorem surv_fullLaw_nonneg (q P t : ℕ → ℕ) (k : ℕ) (hP : ∀ i < k, 1 ≤ P i)
    (ht : ∀ i < k, t i ≤ P i) (hq : ∀ i < k, 2 ≤ q i) (M : ℕ) :
    0 ≤ surv (iterConv (fullLaw q P t) k) M := by
  have hpf : ∀ i < k, ∀ y, 0 ≤ fullLaw q P t i y := fun i hi y => by
    obtain ⟨h1, h2, h3⟩ := fullLaw_ok q P t i (hP i hi) (ht i hi) (hq i hi)
    exact lawPt_nonneg _ _ _ h1 h2 h3 y
  refine surv_iterConv_nonneg _ k hpf (fun i hi j => ?_) k le_rfl M
  obtain ⟨h1, h2, h3⟩ := fullLaw_ok q P t i (hP i hi) (ht i hi) (hq i hi)
  exact surv_lawPt_nonneg _ _ _ h1 h2 h3 j

/-- A quantity bounded by `B + c_M e` with `c_M ≥ 0` vanishing and `e ≥ 0` fixed is at most `B`. -/
theorem le_of_vanish (X B e : ℝ) (c : ℕ → ℝ) (he : 0 ≤ e) (hc : Vanish c) (M₀ : ℕ)
    (h : ∀ M ≥ M₀, X ≤ B + c M * e) : X ≤ B := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hc (ε / (e + 1)) (by positivity)
  have h1 := h (max M₀ M₁) (le_max_left _ _)
  have h2 := hM₁ (max M₀ M₁) (le_max_right _ _)
  have h3 : c (max M₀ M₁) * e ≤ ε / (e + 1) * e := mul_le_mul_of_nonneg_right h2 he
  have h4 : ε / (e + 1) * e ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- **`E G(∏ 2^{min(Y_i, R_i)}) ≤ E G(∏ 2^{Y_i})`.** If every partial expectation of `G(2^{J'})`
under the full laws `lawPt` (from some `M₀` on) is at most `B`, so is the truncated expectation. -/
theorem Ex_trunc_le_full (q P t R : ℕ → ℕ) (k : ℕ) (hP : ∀ i < k, 1 ≤ P i)
    (ht : ∀ i < k, t i ≤ P i) (hq : ∀ i < k, 2 ≤ q i) (hR1 : ∀ i < k, q i = P i → R i = 1)
    (G : ℝ → ℝ) (hG : ∀ x y : ℝ, 1 ≤ x → x ≤ y → G x ≤ G y) (hG0 : ∀ x : ℝ, 1 ≤ x → 0 ≤ G x)
    (B : ℝ) (M₀ : ℕ) (hB : ∀ M ≥ M₀, ∑ j ∈ range M, iterConv (fullLaw q P t) k j * G (2 ^ j) ≤ B) :
    Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
        (fun v => G (∏ i ∈ range k, v i)) (fun _ => 1) ≤ B := by
  set N := ∑ i ∈ range k, R i + 1
  refine le_of_vanish _ B (G (2 ^ N)) _ (hG0 _ (one_le_pow₀ (by norm_num)))
    (vanish_fullLaw q P t k hP ht hq) (max M₀ N) (fun M hM => ?_)
  have := Ex_trunc_le q P t R k hP ht hq hR1 G hG hG0 N (by omega) M
    (le_trans (le_max_right _ _) hM)
  have := hB M (le_trans (le_max_left _ _) hM)
  linarith

end GridBridge

end NDCS
