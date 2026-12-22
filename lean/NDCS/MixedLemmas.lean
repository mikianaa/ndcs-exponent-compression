/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Sections 5.2 and 7: the lemmas behind large centres and `mixed7`

This file proves, as abstract real-number statements, the elementary facts used by the paper for
centres `p ≥ 17` (end of Section 5.2), for tripled lists with a large centre (Section 7, first
paragraph) and for `mixed7` (Section 7, second and third paragraphs). They justify the exact
quantities of `NDCS/MixedProg.lean` (`multEx`, `heavyEx`, `regEx`), whose program values are
checked in `NDCS/MixedRun*.lean`.

## Large centres (Section 5.2)

* `pure_powers_tsum`, `pure_powers_partial`: removing at most two classes of modulus `p^b` for every
  `b ≥ 1` (the pure powers at the centre) costs at most `∑_{b ≥ 1} 2 p^{-b} = 2/(p - 1)`.
* `remaining_mass`, `prefix_mass_le`: what remains has mass at least `1 - 2/(p-1) = (p-3)/(p-1)`, so
  under uniform sampling of the remainder a depth-`(j+1)` prefix (mass `p^{-(j+1)}`) has
  conditional mass at most `1/((p-3) p^j)`.
* `prefix_le_geom`: for `p ≥ 17`, `1/((p-3) p^j) ≤ (1/14) 17^{-j}`. With `r = 14` core digits the
  success probability is at most `1/14` and, jointly with success, the depth is at least `j + 1`
  with probability at most `(1/14) Pr(G ≥ j)`, `Pr(G ≥ j) = 17^{-j}` (`geom_tail`). So the
  positive choice count on success is dominated by `1 + G`.
* `coupling_three`: `X ≤ 1 + G → 1 + 2X ≤ 3 · 2^G`; `coupling_row`, `coupling_two`: the rows of the
  grid with a small core part or a second large centre (`h = 9`). In the program the factor `2^G`
  is a convolution of `J'` with `geom` (`Mixed.shift`).
* `initial_exponent_tsum`: summing the prefix masses `(1/14) 17^{-e}` of the core classes over the
  exponents `e ≥ 0` at a large centre gives `(1/14)(17/16)`; hence for `b` such centres the initial
  contribution of the four classes on the two-prime core is at most `4 (17/16)^b/(r_1 r_2)`
  (`initial_contribution`; in `multiple()`: `⌈4 W 17^b / 16^b⌉ / (r_1 r_2)`).
* Moments of `G`: `geom_total` (a probability law), `geom_two_moment` (`E 2^G = 16/15`),
  `geom_eight_moment` and `geom_eight_partial` (`E 8^G = 16/9`, used for the third moment of
  `J' + G` in the continuation: `16^e / 9^e` in `multiple()`).

## Tripled lists centred at `p ≥ 17` (Section 7)

* `coupling_five`: `X ≤ 1 + G → 1 + 4X ≤ 5 · 2^G`: on success the multiplier `1 + 4X_p` is at most
  `5 · 2^G`.
* `a_le_one_div_14`, `stage_28`, `stage_28_small`: schedule `ns` gives `a_p = 2P/(p D_p) ≤ 1/14`
  for every `p ≥ 17` (for `p ≥ 28` with any schedule; `17, 19, 23` checked; the finite run checks
  every stage, `MLarge.sideOK_run`).
* `mix_le`: if the success probability is `a ≤ a' = 1/14` and the cost on success dominates the cost
  without success, then `(1 - a) u + a v ≤ (13/14) u + (1/14) v`: the multiplier may be replaced
  by the independent factor equal to `1` with probability `13/14` and `5 · 2^G` otherwise.

## `mixed7` (Section 7)

* `phi_lipschitz`, `lipschitz_7`: `φ_q(y) - φ_q(x) ≤ 2(y - x)/D_q`, and `2/D_7 = 1/6` under `ns`:
  one extra class modulo `7` costs at most `1/6`.
* `exchange_57`: exchanging `5` and `7`: the ordinary order gives `a_5 φ_7(5) = (1/4)(2/3) = 1/6` at
  `7`, the core order `(1/6) φ_5(5) = (1/6) · 1 = 1/6` at `5` (the paper writes `(1/4)(4/6)` and
  `(1/6)(4/4)`).

The numeric `mixed7` inequality is in `NDCS/MixedNum.lean`.
-/
import NDCS.MixedProg
import NDCS.Stage
import Mathlib.Analysis.SpecificLimits.Basic

namespace NDCS

namespace Mixed

open Finset GridCert

/-! ### Pure powers and prefix masses -/

theorem pure_powers_summable (p : ℝ) (hp : 2 ≤ p) : Summable fun b : ℕ => 2 / p ^ (b + 1) := by
  have h0 : 0 ≤ 1 / p := by positivity
  have h1 : 1 / p < 1 := by rw [div_lt_one (by linarith)]; linarith
  have := (summable_geometric_of_lt_one h0 h1).mul_left (2 / p)
  refine this.congr fun b => ?_
  rw [pow_succ, one_div_pow]; field_simp

/-- `∑_{b ≥ 1} 2 p^{-b} = 2/(p - 1)`. -/
theorem pure_powers_tsum (p : ℝ) (hp : 2 ≤ p) : ∑' b : ℕ, 2 / p ^ (b + 1) = 2 / (p - 1) := by
  have h0 : 0 ≤ 1 / p := by positivity
  have h1 : 1 / p < 1 := by rw [div_lt_one (by linarith)]; linarith
  have e : (fun b : ℕ => 2 / p ^ (b + 1)) = fun b => 2 / p * (1 / p) ^ b := by
    funext b; rw [pow_succ, one_div_pow]; field_simp
  rw [e, tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
  have : p - 1 ≠ 0 := by linarith
  have : p ≠ 0 := by linarith
  field_simp

/-- **Removing the pure powers at a centre `p` costs at most `2/(p - 1)`** (at most two classes of
modulus `p^b` for every `b ≥ 1`, any finite number of levels). -/
theorem pure_powers_partial (p : ℝ) (hp : 2 ≤ p) (n : ℕ) :
    ∑ b ∈ range n, 2 / p ^ (b + 1) ≤ 2 / (p - 1) := by
  rw [← pure_powers_tsum p hp]
  exact (pure_powers_summable p hp).sum_le_tsum _ (fun b _ => by positivity)

theorem remaining_mass (p : ℝ) (hp : 3 < p) : 1 - 2 / (p - 1) = (p - 3) / (p - 1) := by
  have : p - 1 ≠ 0 := by linarith
  field_simp; ring

/-- **Depth-`(j+1)` prefix masses.** If the remaining set has mass `m ≥ (p-3)/(p-1)`, a prefix of
depth `j + 1` (mass `p^{-(j+1)}`) has conditional mass at most `1/((p-3) p^j)`. -/
theorem prefix_mass_le (p m : ℝ) (hp : 3 < p) (hm : (p - 3) / (p - 1) ≤ m) (j : ℕ) :
    (1 / p ^ (j + 1)) / m ≤ 1 / ((p - 3) * p ^ j) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp3 : 0 < p - 3 := by linarith
  have hpos : 0 < (p - 3) / (p - 1) := div_pos hp3 hp1
  have hm0 : 0 < m := lt_of_lt_of_le hpos hm
  have hpj : 0 < p ^ j := by positivity
  calc (1 / p ^ (j + 1)) / m ≤ (1 / p ^ (j + 1)) / ((p - 3) / (p - 1)) :=
        div_le_div_of_nonneg_left (by positivity) hpos hm
    _ = (p - 1) / ((p - 3) * p ^ (j + 1)) := by field_simp
    _ ≤ p / ((p - 3) * p ^ (j + 1)) := by
        apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / ((p - 3) * p ^ j) := by rw [pow_succ]; field_simp

/-- **Domination by the geometric law.** For `p ≥ 17`, `1/((p-3) p^j) ≤ (1/14) 17^{-j}`. -/
theorem prefix_le_geom (p : ℝ) (hp : 17 ≤ p) (j : ℕ) :
    1 / ((p - 3) * p ^ j) ≤ 1 / 14 * (1 / 17) ^ j := by
  have h1 : (14 : ℝ) * 17 ^ j ≤ (p - 3) * p ^ j :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) hp j) (by positivity) (by linarith)
  rw [one_div_pow, div_mul_div_comm, one_mul]
  exact one_div_le_one_div_of_le (by positivity) h1

/-! ### The geometric law `G` -/

theorem geom_summable : Summable geom := by
  have := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 17)
    (by norm_num)).mul_left (16 / 17)
  exact this

/-- `Pr(G ≥ j) = ∑_{i ≥ j} (16/17) 17^{-i} = 17^{-j}`. -/
theorem geom_tail (j : ℕ) : ∑' i, geom (i + j) = (1 / 17) ^ j := by
  have e : (fun i => geom (i + j)) = fun i => 16 / 17 * (1 / 17) ^ j * (1 / 17) ^ i := by
    funext i; unfold geom; rw [pow_add]; ring
  rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num
  ring

theorem geom_total : ∑' i, geom i = 1 := by
  have := geom_tail 0
  simpa using this

/-- `E 2^G = 16/15`. -/
theorem geom_two_moment : ∑' i, geom i * 2 ^ i = 16 / 15 := by
  have e : (fun i => geom i * 2 ^ i) = fun i => 16 / 17 * (2 / 17) ^ i := by
    funext i; unfold geom; simp only [div_pow, one_pow]; ring
  rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- `E 8^G = 16/9`. -/
theorem geom_eight_moment : ∑' i, geom i * 8 ^ i = 16 / 9 := by
  have e : (fun i => geom i * 8 ^ i) = fun i => 16 / 17 * (8 / 17) ^ i := by
    funext i; unfold geom; simp only [div_pow, one_pow]; ring
  rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem geom_eight_partial (M : ℕ) : ∑ i ∈ range M, geom i * 8 ^ i ≤ 16 / 9 := by
  rw [← geom_eight_moment]
  have hs : Summable fun i => geom i * 8 ^ i := by
    have := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 8 / 17)
      (by norm_num)).mul_left (16 / 17)
    refine this.congr fun i => ?_
    unfold geom; simp only [div_pow, one_pow]; ring
  exact hs.sum_le_tsum _ (fun i _ => mul_nonneg (geom_nonneg i) (by positivity))

/-! ### The couplings -/

theorem three_add_two_mul_le (G : ℕ) : 3 + 2 * G ≤ 3 * 2 ^ G := by
  induction G with
  | zero => simp
  | succ n ih =>
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ]; omega

theorem five_add_four_mul_le (G : ℕ) : 5 + 4 * G ≤ 5 * 2 ^ G := by
  induction G with
  | zero => simp
  | succ n ih =>
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ]; omega

/-- **`1 + 2X_p ≤ 3 · 2^G`** on the coupling `X_p ≤ 1 + G`. -/
theorem coupling_three (X G : ℕ) (h : X ≤ 1 + G) : (1 + 2 * X : ℝ) ≤ 3 * 2 ^ G := by
  have := three_add_two_mul_le G
  have h' : 1 + 2 * X ≤ 3 * 2 ^ G := by omega
  exact_mod_cast h'

/-- **`1 + 4X_p ≤ 5 · 2^G`** on the coupling `X_p ≤ 1 + G` (Section 7). -/
theorem coupling_five (X G : ℕ) (h : X ≤ 1 + G) : (1 + 4 * X : ℝ) ≤ 5 * 2 ^ G := by
  have := five_add_four_mul_le G
  have h' : 1 + 4 * X ≤ 5 * 2 ^ G := by omega
  exact_mod_cast h'

/-- The row with a small core part (indicator `s`) and a large centre (multiplicities `2, 2, 4`):
`1 + 2s + 2X + 4sX = (1 + 2s)(1 + 2X) ≤ (1 + 2s) · 3 · 2^G`. -/
theorem coupling_row (s X G : ℕ) (h : X ≤ 1 + G) :
    (1 + 2 * s + 2 * X + 4 * s * X : ℝ) ≤ (1 + 2 * s) * (3 * 2 ^ G) := by
  have e : (1 + 2 * s + 2 * X + 4 * s * X : ℝ) = (1 + 2 * s) * (1 + 2 * X) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (coupling_three X G h) (by positivity)

/-- Two large centres: `1 + 2X + 2Y + 4XY ≤ 9 · 2^{G + G'}`. -/
theorem coupling_two (X Y G G' : ℕ) (hX : X ≤ 1 + G) (hY : Y ≤ 1 + G') :
    (1 + 2 * X + 2 * Y + 4 * X * Y : ℝ) ≤ 9 * 2 ^ (G + G') := by
  have e : (1 + 2 * X + 2 * Y + 4 * X * Y : ℝ) = (1 + 2 * X) * (1 + 2 * Y) := by ring
  rw [e, pow_add, show (9 : ℝ) * (2 ^ G * 2 ^ G') = (3 * 2 ^ G) * (3 * 2 ^ G') by ring]
  exact mul_le_mul (coupling_three X G hX) (coupling_three Y G' hY) (by positivity) (by positivity)

/-! ### The initial contribution -/

/-- Summing the prefix masses over the exponents at one large centre: `∑_e (1/14) 17^{-e} =
(1/14)(17/16)`. -/
theorem initial_exponent_tsum : ∑' e : ℕ, 1 / 14 * (1 / 17 : ℝ) ^ e = 1 / 14 * (17 / 16) := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- The initial term of `multiple()`: `4 W (17/16)^b ≤ ⌈4 W 17^b / 16^b⌉`. Divided by `r_1 r_2`
(`den`) this is the paper's bound `4 (17/16)^b/(r_1 r_2)` for the initial contribution. -/
theorem initial_contribution (W b : ℕ) :
    4 * (W : ℝ) * (17 / 16) ^ b ≤ (CertStep.cdiv (4 * W * 17 ^ b) (16 ^ b) : ℝ) := by
  refine le_trans (le_of_eq ?_) (CertStep.le_cdiv _ _ (by positivity))
  rw [div_pow]; push_cast; ring

/-! ### The success probability under `ns` and the multiplier -/

/-- `28 P ≤ q d` means `a = 2P/(q d) ≤ 1/14`. -/
theorem a_le_one_div_14 (q P d : ℕ) (hqd : 0 < q * d) (h : 28 * P ≤ q * d) :
    (2 * P : ℝ) / (q * d) ≤ 1 / 14 := by
  have h' : (28 * P : ℝ) ≤ q * d := by exact_mod_cast h
  have hpos : (0 : ℝ) < q * d := by exact_mod_cast hqd
  rw [div_le_div_iff₀ hpos (by norm_num)]; linarith

/-- For `q ≥ 28` and any schedule: `28 P ≤ q d` (since `t ≤ P`, `d ≥ P`). -/
theorem stage_28 (T : List ℕ) (k q : ℕ) (hq : 28 ≤ q) : 28 * stageP q ≤ q * stageD T k q := by
  have ht := stageT_le T k (stageP q)
  have hd : stageP q ≤ stageD T k q := by unfold stageD; omega
  calc 28 * stageP q ≤ q * stageP q := Nat.mul_le_mul_right _ hq
    _ ≤ q * stageD T k q := Nat.mul_le_mul_left _ hd

/-- The primes `17, 19, 23` at their stages `k = 7, 8, 9` under `ns`. -/
theorem stage_28_small : 28 * stageP 17 ≤ 17 * stageD schedNs 7 17 ∧
    28 * stageP 19 ≤ 19 * stageD schedNs 8 19 ∧ 28 * stageP 23 ≤ 23 * stageD schedNs 9 23 := by
  decide

/-- **Replacing the success probability by `1/14`.** If `a ≤ a'` and the cost with the
multiplier on success (`v`) is at least the cost without (`u`), then
`(1 - a) u + a v ≤ (1 - a') u + a' v`. -/
theorem mix_le (a a' u v : ℝ) (ha : a ≤ a') (huv : u ≤ v) :
    (1 - a) * u + a * v ≤ (1 - a') * u + a' * v := by
  nlinarith

/-! ### `mixed7` -/

/-- **Lipschitz bound.** `φ_q(y) - φ_q(x) ≤ 2 (y - x)/D_q` for `x ≤ y`, `D_q = 2P - t > 0`. -/
theorem phi_lipschitz (P t x y : ℝ) (hD : 0 < 2 * P - t) (hxy : x ≤ y) :
    phi P t y - phi P t x ≤ 2 * (y - x) / (2 * P - t) := by
  unfold phi pos
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hD.le
  rcases le_total (2 * x - t) 0 with h1 | h1 <;> rcases le_total (2 * y - t) 0 with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, h1, h2] <;> linarith

/-- `D_7 = 12` under `ns` (stage `k = 4`), so the Lipschitz charge of one class is `2/D_7 = 1/6`. -/
theorem stageD_7 : stageD schedNs 4 7 = 12 := by decide

theorem lipschitz_7 : (2 : ℝ) / (stageD schedNs 4 7 : ℕ) = 1 / 6 := by
  rw [stageD_7]; norm_num

theorem stageD_5 : stageD schedNs 3 5 = 8 := by decide

/-- **Exchange of `5` and `7` in `mixed7`.** With `a_5 = 2 · 5/(5 D_5) = 1/4`, `φ_7(5) = 2/3` and
`φ_5(5) = 1` (counts `1 + 4` with the pair allowed): `a_5 φ_7(5) = 1/6 = (1/6) φ_5(5)`. -/
theorem exchange_57 :
    (2 * 5 : ℝ) / (5 * (stageD schedNs 3 5 : ℕ)) * phi 7 (stageT schedNs 4 7 : ℕ) 5 = 1 / 6 ∧
      1 / 6 * phi 5 (stageT schedNs 3 5 : ℕ) 5 = 1 / 6 := by
  have h1 : stageT schedNs 4 7 = 2 := by decide
  have h2 : stageT schedNs 3 5 = 2 := by decide
  rw [stageD_5, h1, h2]
  unfold phi pos
  norm_num

end Mixed

end NDCS
