/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the list envelope and the restoration of higher exponents (counting part)

This file contains the deterministic (pointwise) content of Section 6 of the paper ("Intersecting
lists without singletons") that the list program `NDCS/ListProg*.lean` takes for granted.

## Weighted envelopes

Fix a stage `q = q_k` and the finite set `P` of previous positions. After the alignment and the
dyadic majorization of Section 4 (`NDCS/AlignChain.lean`, `NDCS/Majorize.lean`), a previous position
`i` allows `2^{Y_i} - 1` positive exponents. A list count is then a *weighted envelope*

  `nFull w P y = ∑_{S ⊆ P} w(S) ∏_{i ∈ S} (2^{y_i} - 1)`,

where `w(S)` is the number of copies of a support `S ∪ {q}` that the lists may contain: `1` for the
base list (which contains every support) plus `3` for an extra list whose rule permits `S ∪ {q}`
(the convex average of Section 6 gives the coefficient three), minus what is known to be absent.
With binary variables (`y_i ∈ {0, 1}`) the envelope is `nBin w P y = ∑_{S ⊆ A} w(S)`, `A` the set of
successful positions.

* `keys_count_le` (**the envelope step, part (a)**): a family of distinct keys (exponent vectors of
  the factor `m` of the moduli `m q^b` of one list) whose supports lie in a family `Fam` has at most
  `∑_{S ⊆ P, S ∈ Fam} ∏_{i ∈ S} X_i` members with exponents at most `X`. For an extra list routed to
  a rule `r` (`NDCS.classify`), `Fam` is "`r` permits `S ∪ {q}`"; for the base list, every `S`.
* `nBin_wRule` (**binary count = `number`, with the pair subtraction**): for the rule weights
  `wRule r k cut z = 1 + 3·[r permits S ∪ {k}] - 4·[cut ∧ S = {z}]` the binary envelope is exactly
  `numberNat(kind, C, B, x, y, J) - 4 C cut` (`NDCS.Rule.number_eq_card`), the quantity of the list
  program (`ListProg.gCost`). The subtraction `4 C cut` removes, on a stage where the pair
  `{z, q}` with the small centre `z` of a star is absent, both the base pair and the extra pair.
* `env0`, `bin0` (**the envelope `G_0(j) = 4·2^j - 3`**): if `w ≤ 4` and `w(∅) ≤ 1`, then
  `nBin ≤ G_0(T)` and `nFull - nBin ≤ G_0(J) - G_0(T)` with `T = ∑ I_i`, `J = ∑ y_i`.
* `env1`, `bin1` (**the envelope `G_1(j) = G_0(j) - 3j`**): if moreover singletons `S` carry weight
  at most `1` ("no extra pair can occur"), then `nBin ≤ G_1(T)` and `nFull - nBin ≤ G_1(J) - G_1(T)`.
  This uses `2^{y} - 1 ≥ y` ("the number of positive choices at each position is `2^{Y_i} - 1 ≥ Y_i`").
* `restore_nat`: **the convexity step of Section 6.2** for `x ↦ (2x - t)₊`: from
  `nFull - nBin ≤ G(J) - G(T)` and `nBin ≤ G(T)`, `(2 nFull - t)₊ + (2G(T) - t)₊ ≤ (2 nBin - t)₊ +
  (2G(J) - t)₊`, i.e. `φ(nFull) ≤ φ(nBin) + φ(G(J)) - φ(G(T))`. This is how `Δ_0`, `Δ_1` of (6.2)
  restore the higher exponents on top of the binary estimate.
* `drop_one_nat`: **the base-pair saving**: removing one term from a count `N ≥ N₀` saves
  at least `min(2, (2N₀ - t)₊)`.

All statements are in `ℕ` with truncated subtraction, exactly as the certificate computes
`(2x - t)₊`. They are used in `NDCS/ListMathStage.lean` pointwise inside the expectations.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Sub.Basic
import NDCS.ListCount

namespace NDCS

namespace ListMath

open Finset

/-! ### Weighted envelopes -/

/-- The successful positions: `y_i ≥ 1`. -/
def supp (P : Finset ℕ) (y : ℕ → ℕ) : Finset ℕ := P.filter fun i => 1 ≤ y i

/-- The full envelope `∑_{S ⊆ P} w(S) ∏_{i ∈ S} (2^{y_i} - 1)`. -/
def nFull (w : Finset ℕ → ℕ) (P : Finset ℕ) (y : ℕ → ℕ) : ℕ :=
  ∑ S ∈ P.powerset, w S * ∏ i ∈ S, (2 ^ y i - 1)

/-- The binary envelope `∑_{S ⊆ A} w(S)`, `A` the successful positions. -/
def nBin (w : Finset ℕ → ℕ) (P : Finset ℕ) (y : ℕ → ℕ) : ℕ :=
  ∑ S ∈ (supp P y).powerset, w S

/-- `J = ∑_{i ∈ P} y_i`. -/
def jSum (P : Finset ℕ) (y : ℕ → ℕ) : ℕ := ∑ i ∈ P, y i

/-- `T = ∑_{i ∈ P} 1[y_i ≥ 1]`. -/
def tCnt (P : Finset ℕ) (y : ℕ → ℕ) : ℕ := (supp P y).card

theorem supp_sub (P : Finset ℕ) (y : ℕ → ℕ) : supp P y ⊆ P := filter_subset _ _

theorem one_le_of_mem_supp {P : Finset ℕ} {y : ℕ → ℕ} {i : ℕ} (h : i ∈ supp P y) : 1 ≤ y i :=
  (mem_filter.1 h).2

theorem one_le_two_pow_sub {y : ℕ} (h : 1 ≤ y) : 1 ≤ 2 ^ y - 1 := by
  have : 2 ≤ 2 ^ y := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) h
  omega

theorem le_two_pow_sub (y : ℕ) : y ≤ 2 ^ y - 1 := by
  have := Nat.lt_two_pow_self (n := y)
  omega

/-- The product over a subset of the successful positions is at least one. -/
theorem one_le_prod {P : Finset ℕ} {y : ℕ → ℕ} {S : Finset ℕ} (hS : S ⊆ supp P y) :
    1 ≤ ∏ i ∈ S, (2 ^ y i - 1) := by
  calc 1 = ∏ _i ∈ S, 1 := prod_const_one.symm
    _ ≤ ∏ i ∈ S, (2 ^ y i - 1) :=
      Finset.prod_le_prod' fun i hi => one_le_two_pow_sub (one_le_of_mem_supp (hS hi))

/-- Only subsets of the successful positions contribute to the full envelope. -/
theorem nFull_eq (w : Finset ℕ → ℕ) (P : Finset ℕ) (y : ℕ → ℕ) :
    nFull w P y = ∑ S ∈ (supp P y).powerset, w S * ∏ i ∈ S, (2 ^ y i - 1) := by
  unfold nFull
  symm
  apply sum_subset (powerset_mono.2 (supp_sub P y))
  intro S hS hS'
  rw [mem_powerset] at hS hS'
  obtain ⟨i, hiS, hi⟩ := not_subset.1 hS'
  have hy : y i = 0 := by
    by_contra h
    exact hi (mem_filter.2 ⟨hS hiS, by omega⟩)
  rw [prod_eq_zero hiS (by rw [hy]; rfl), mul_zero]

/-- `∑_{S ⊆ A} ∏_{i ∈ S} (2^{y_i} - 1) = 2^{∑_{i ∈ A} y_i}`. -/
theorem sum_prod_two_pow (A : Finset ℕ) (y : ℕ → ℕ) :
    ∑ S ∈ A.powerset, ∏ i ∈ S, (2 ^ y i - 1) = 2 ^ (∑ i ∈ A, y i) := by
  rw [← Finset.prod_one_add, ← Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  have : 1 ≤ 2 ^ y i := Nat.one_le_two_pow
  omega

theorem jSum_eq (P : Finset ℕ) (y : ℕ → ℕ) : jSum P y = ∑ i ∈ supp P y, y i := by
  unfold jSum supp
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  split_ifs with h
  · rfl
  · omega

theorem tCnt_le_jSum (P : Finset ℕ) (y : ℕ → ℕ) : tCnt P y ≤ jSum P y := by
  rw [jSum_eq, tCnt, card_eq_sum_ones]
  exact sum_le_sum fun i hi => one_le_of_mem_supp hi

theorem nBin_le_nFull (w : Finset ℕ → ℕ) (P : Finset ℕ) (y : ℕ → ℕ) : nBin w P y ≤ nFull w P y := by
  rw [nFull_eq, nBin]
  apply sum_le_sum
  intro S hS
  have := one_le_prod (mem_powerset.1 hS)
  calc w S = w S * 1 := (mul_one _).symm
    _ ≤ w S * ∏ i ∈ S, (2 ^ y i - 1) := Nat.mul_le_mul_left _ this

/-- The full envelope is at least the base count `2^J` when every weight is at least one. -/
theorem two_pow_le_nFull (w : Finset ℕ → ℕ) (P : Finset ℕ) (y : ℕ → ℕ)
    (hw : ∀ S ⊆ supp P y, 1 ≤ w S) : 2 ^ jSum P y ≤ nFull w P y := by
  rw [nFull_eq, jSum_eq, ← sum_prod_two_pow]
  apply sum_le_sum
  intro S hS
  have := hw S (mem_powerset.1 hS)
  calc ∏ i ∈ S, (2 ^ y i - 1) = 1 * ∏ i ∈ S, (2 ^ y i - 1) := (one_mul _).symm
    _ ≤ w S * ∏ i ∈ S, (2 ^ y i - 1) := Nat.mul_le_mul_right _ this

/-! ### The envelopes `G_0` and `G_1` -/

theorem term0 (w p : ℕ) (hw : w ≤ 4) (hp : 1 ≤ p) : w * p + 4 ≤ w + 4 * p := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have : w * p' ≤ 4 * p' := Nat.mul_le_mul_right _ hw
  nlinarith

theorem term1 (w p y : ℕ) (hw : w ≤ 1) (hyp : y ≤ p) (hp : 1 ≤ p) :
    w * p + 4 + 3 * y ≤ w + 4 * p + 3 := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have : w * p' ≤ 1 * p' := Nat.mul_le_mul_right _ hw
  nlinarith

/-- **The envelope `G_0`, higher exponents.** If `w ≤ 4` on the subsets of the successful positions,
`nFull + 4·2^T ≤ nBin + 4·2^J`, i.e. `nFull - nBin ≤ G_0(J) - G_0(T)`. -/
theorem env0 (w : Finset ℕ → ℕ) (P : Finset ℕ) (y : ℕ → ℕ) (hw : ∀ S ⊆ supp P y, w S ≤ 4) :
    nFull w P y + 4 * 2 ^ tCnt P y ≤ nBin w P y + 4 * 2 ^ jSum P y := by
  rw [nFull_eq, nBin, jSum_eq, ← sum_prod_two_pow, tCnt, ← card_powerset, card_eq_sum_ones,
    mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro S hS
  have hS' := mem_powerset.1 hS
  simpa using term0 (w S) _ (hw S hS') (one_le_prod hS')

/-- **The envelope `G_0`, binary part.** If `w ≤ 4` and `w(∅) ≤ 1`, `nBin + 3 ≤ 4·2^T`. -/
theorem bin0 (w : Finset ℕ → ℕ) (P : Finset ℕ) (y : ℕ → ℕ) (hw : ∀ S ⊆ supp P y, w S ≤ 4)
    (h0 : w ∅ ≤ 1) : nBin w P y + 3 ≤ 4 * 2 ^ tCnt P y := by
  have h3 : ∑ S ∈ (supp P y).powerset, (if S = ∅ then 3 else 0) = 3 := by
    rw [sum_ite_eq' _ (∅ : Finset ℕ)]; simp
  rw [nBin, tCnt, ← card_powerset, card_eq_sum_ones, mul_sum, ← h3, ← sum_add_distrib]
  apply sum_le_sum
  intro S hS
  split_ifs with h
  · subst h; omega
  · have := hw S (mem_powerset.1 hS); omega

/-- Sums over the singletons of `A`. -/
theorem sum_singletons (A : Finset ℕ) (f : Finset ℕ → ℕ) :
    ∑ S ∈ A.powerset, (if S.card = 1 then f S else 0) = ∑ i ∈ A, f {i} := by
  rw [← sum_filter]
  have : A.powerset.filter (fun S => S.card = 1) = A.powersetCard 1 := by
    rw [powersetCard_eq_filter]
  rw [this, powersetCard_one, sum_map]
  rfl

/-- **The envelope `G_1`, higher exponents.** If `w ≤ 4`, and `w ≤ 1` on singletons, on the subsets
of the successful positions, `nFull + 4·2^T + 3J ≤ nBin + 4·2^J + 3T`, i.e.
`nFull - nBin ≤ G_1(J) - G_1(T)` with `G_1(j) = 4·2^j - 3 - 3j`. -/
theorem env1 (w : Finset ℕ → ℕ) (P : Finset ℕ) (y : ℕ → ℕ) (hw : ∀ S ⊆ supp P y, w S ≤ 4)
    (h1 : ∀ S ⊆ supp P y, S.card = 1 → w S ≤ 1) :
    nFull w P y + 4 * 2 ^ tCnt P y + 3 * jSum P y ≤
      nBin w P y + 4 * 2 ^ jSum P y + 3 * tCnt P y := by
  set A := supp P y
  have hJ : 3 * jSum P y = ∑ S ∈ A.powerset, (if S.card = 1 then 3 * ∑ i ∈ S, y i else 0) := by
    rw [sum_singletons A (fun S => 3 * ∑ i ∈ S, y i), jSum_eq, mul_sum]
    simp [A]
  have hT : 3 * tCnt P y = ∑ S ∈ A.powerset, (if S.card = 1 then 3 else 0) := by
    rw [sum_singletons A (fun _ => 3), tCnt, card_eq_sum_ones, mul_sum]
    simp [A]
  rw [hJ, hT, nFull_eq, nBin, jSum_eq, ← sum_prod_two_pow, tCnt, ← card_powerset, card_eq_sum_ones,
    mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro S hS
  have hS' := mem_powerset.1 hS
  have hp := one_le_prod hS'
  split_ifs with hc
  · obtain ⟨i, rfl⟩ := card_eq_one.1 hc
    have hi : i ∈ A := hS' (mem_singleton_self i)
    have hyi := one_le_of_mem_supp hi
    simp only [prod_singleton, sum_singleton] at hp ⊢
    have := term1 (w {i}) (2 ^ y i - 1) (y i) (h1 {i} hS' hc) (le_two_pow_sub _) hp
    omega
  · have := term0 (w S) _ (hw S hS') hp
    omega

/-- **The envelope `G_1`, binary part.** `nBin + 3 + 3T ≤ 4·2^T`. -/
theorem bin1 (w : Finset ℕ → ℕ) (P : Finset ℕ) (y : ℕ → ℕ) (hw : ∀ S ⊆ supp P y, w S ≤ 4)
    (h0 : w ∅ ≤ 1) (h1 : ∀ S ⊆ supp P y, S.card = 1 → w S ≤ 1) :
    nBin w P y + 3 + 3 * tCnt P y ≤ 4 * 2 ^ tCnt P y := by
  set A := supp P y
  have h3 : ∑ S ∈ A.powerset, (if S = ∅ then 3 else 0) = 3 := by
    rw [sum_ite_eq' _ (∅ : Finset ℕ)]; simp
  have hT : 3 * tCnt P y = ∑ S ∈ A.powerset, (if S.card = 1 then 3 else 0) := by
    rw [sum_singletons A (fun _ => 3), tCnt, card_eq_sum_ones, mul_sum]
    simp [A]
  rw [hT, nBin, tCnt, ← card_powerset, card_eq_sum_ones, mul_sum, ← h3, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_le_sum
  intro S hS
  have hS' := mem_powerset.1 hS
  by_cases he : S = ∅
  · subst he; simp; omega
  · rw [if_neg he]
    split_ifs with hc
    · have := h1 S hS' hc; omega
    · have := hw S hS'; omega

/-! ### The convexity step and the saving, in `ℕ` -/

/-- **Convexity of `x ↦ (2x - t)₊` (Section 6.2).** If `N - Nb ≤ gJ - gT`, `Nb ≤ gT` and `Nb ≤ N`,
then `(2N - t)₊ + (2gT - t)₊ ≤ (2Nb - t)₊ + (2gJ - t)₊`. -/
theorem restore_nat (t N Nb gT gJ : ℕ) (h1 : N + gT ≤ Nb + gJ) (h2 : Nb ≤ gT) (h3 : Nb ≤ N) :
    (2 * N - t) + (2 * gT - t) ≤ (2 * Nb - t) + (2 * gJ - t) := by
  omega

/-- **Removing one term saves at least `min(2, (2N₀ - t)₊)`** when the count is at least `N₀`. -/
theorem drop_one_nat (t N N' N₀ s : ℕ) (hs : s ≤ 1) (hN : N' + s ≤ N) (h0 : s = 1 → N₀ ≤ N) :
    (2 * N' - t) + s * min 2 (2 * N₀ - t) ≤ 2 * N - t := by
  rcases Nat.lt_or_ge s 1 with h | h
  · have : s = 0 := by omega
    subst this; simp; omega
  · have : s = 1 := by omega
    subst this
    have := h0 rfl
    simp only [one_mul]
    omega

/-! ### The rule weights and the binary count -/

section rule

open Classical

/-- **The rule weights**: `1` (base list) `+ 3` (an extra list whose rule `r` permits `S ∪ {k}`),
`- 4` for the pair `{z}` on a stage where it is absent (`cut = 1`). -/
noncomputable def wRule (r : Rule ℕ) (k cut z : ℕ) (S : Finset ℕ) : ℕ :=
  1 + 3 * (if r.Permits (insert k S) then 1 else 0) - 4 * (if cut = 1 ∧ S = {z} then 1 else 0)

theorem wRule_le (r : Rule ℕ) (k cut z : ℕ) (S : Finset ℕ) : wRule r k cut z S ≤ 4 := by
  unfold wRule; split_ifs <;> omega

/-- A permitted support has at least two elements. -/
theorem Rule.two_le_card {r : Rule ℕ} (hr : r.Distinct) {S : Finset ℕ} (h : r.Permits S) :
    2 ≤ S.card := by
  cases r with
  | rank4 => simp only [Rule.Permits] at h; omega
  | triple x y z => simp only [Rule.Permits] at h; omega
  | pair x y =>
    simp only [Rule.Permits] at h
    rcases h with rfl | h
    · simp only [Rule.Distinct] at hr; rw [card_pair hr]
    · omega
  | fork c x y =>
    simp only [Rule.Permits, Rule.Distinct] at h hr
    rcases h with rfl | rfl | h
    · rw [card_pair hr.1]
    · rw [card_pair hr.2.1]
    · omega
  | triangle x y z => simp only [Rule.Permits] at h; exact h.1
  | star c x y z => simp only [Rule.Permits] at h; exact h.1

theorem wRule_empty (r : Rule ℕ) (hr : r.Distinct) (k cut z : ℕ) : wRule r k cut z ∅ = 1 := by
  unfold wRule
  have : ¬ r.Permits (insert k ∅) := fun h => by
    have := Rule.two_le_card hr h; simp at this
  rw [if_neg this]
  have : ¬ (cut = 1 ∧ (∅ : Finset ℕ) = {z}) := fun h => by simpa using h.2
  rw [if_neg this]

/-- Without a cut the rule weights are at least one (the base list contains every support). -/
theorem one_le_wRule (r : Rule ℕ) (k z : ℕ) (S : Finset ℕ) : 1 ≤ wRule r k 0 z S := by
  unfold wRule; split_ifs <;> simp_all

/-- On singletons, the rule weight is at most one unless the rule permits the pair. -/
theorem wRule_single_le (r : Rule ℕ) (k cut z i : ℕ) (h : ¬ r.Permits {k, i}) :
    wRule r k cut z {i} ≤ 1 := by
  unfold wRule
  rw [show insert k ({i} : Finset ℕ) = {k, i} from rfl, if_neg h]
  omega

/-- **The binary envelope of the rule weights is the certificate's `number`, with the pair
subtraction.** For a rule `r` with distinct designated elements, a current position `k ∉ P` and the
successful set `A = supp P y`: `nBin = number(kind, |A ∩ centres|, |A ∩ leaves|, x, y, |A \ (centres
∪ leaves)|) - 4 |A ∩ centres| cut`, provided that a cut only occurs for a star with centre `z ≠ k`. -/
theorem nBin_wRule {r : Rule ℕ} (hr : r.Distinct) (P : Finset ℕ) (y : ℕ → ℕ) {k : ℕ} (hk : k ∉ P)
    (cut z : ℕ) (hcut : cut ≤ 1)
    (hstar : cut = 1 → z ≠ k ∧ ∃ a b c, r = .star z a b c) :
    nBin (wRule r k cut z) P y =
      numberNat r.kind (supp P y ∩ r.centres).card (supp P y ∩ r.leaves).card
        (if k ∈ r.centres then 1 else 0) (if k ∈ r.leaves then 1 else 0)
        (supp P y \ (r.centres ∪ r.leaves)).card -
        4 * (supp P y ∩ r.centres).card * cut := by
  set A := supp P y
  have hkA : k ∉ A := fun h => hk (supp_sub P y h)
  rw [Rule.number_eq_card hr A hkA]
  -- the base and extra counts
  have hbase : ∑ S ∈ A.powerset, (1 + 3 * (if r.Permits (insert k S) then 1 else 0)) =
      2 ^ A.card + 3 * (A.powerset.filter fun T => r.Permits (insert k T)).card := by
    rw [sum_add_distrib, ← mul_sum, sum_boole]
    simp [card_powerset]
  -- the subtracted pair
  have hpair : ∑ S ∈ A.powerset, 4 * (if cut = 1 ∧ S = {z} then 1 else 0) =
      4 * (A ∩ r.centres).card * cut := by
    rcases Nat.lt_or_ge cut 1 with h0 | h1
    · have : cut = 0 := by omega
      subst this; simp
    · have hc1 : cut = 1 := by omega
      subst hc1
      obtain ⟨hzk, a, b, c, rfl⟩ := hstar rfl
      have hcen : (A ∩ (Rule.star z a b c).centres) = if z ∈ A then {z} else ∅ := by
        simp only [Rule.centres]
        split_ifs with h
        · exact inter_singleton_of_mem h
        · exact inter_singleton_of_notMem h
      rw [hcen]
      simp only [true_and, ← mul_sum]
      rw [sum_ite_eq' A.powerset ({z} : Finset ℕ) (fun _ => 1)]
      simp only [mem_powerset, singleton_subset_iff]
      split_ifs <;> simp
  -- termwise
  have hterm : ∀ S ∈ A.powerset, wRule r k cut z S + 4 * (if cut = 1 ∧ S = {z} then 1 else 0) =
      1 + 3 * (if r.Permits (insert k S) then 1 else 0) := by
    intro S _
    unfold wRule
    by_cases hc : cut = 1 ∧ S = {z}
    · obtain ⟨hc1, rfl⟩ := hc
      obtain ⟨hzk, a, b, c, rfl⟩ := hstar hc1
      have hp : (Rule.star z a b c).Permits (insert k {z}) := by
        simp only [Rule.Permits]
        refine ⟨?_, Or.inl (mem_insert_of_mem (mem_singleton_self z))⟩
        rw [show insert k ({z} : Finset ℕ) = {k, z} from rfl, card_pair (Ne.symm hzk)]
      rw [if_pos hp, if_pos ⟨hc1, rfl⟩]
    · rw [if_neg hc]; omega
  have hsum : nBin (wRule r k cut z) P y + 4 * (A ∩ r.centres).card * cut =
      2 ^ A.card + 3 * (A.powerset.filter fun T => r.Permits (insert k T)).card := by
    rw [← hpair, ← hbase, nBin, ← sum_add_distrib]
    exact sum_congr rfl hterm
  omega

end rule

/-! ### Part (a): the count of eligible keys of one list -/

/-- **The envelope step for one list.** Keys are exponent vectors `e` (the exponents of the factor
`m` of a modulus `m q^b` at the previous positions; distinct moduli of a list give distinct keys).
If every key vanishes outside `P` and its support lies in `Fam`, then the keys with exponents at most
`X` number at most `∑_{S ⊆ P, S ∈ Fam} ∏_{i ∈ S} X_i`. -/
theorem keys_count_le (K : Finset (ℕ → ℕ)) (P : Finset ℕ) (X : ℕ → ℕ) (Fam : Finset ℕ → Prop)
    [DecidablePred Fam]
    (hK : ∀ e ∈ K, (∀ i ∉ P, e i = 0) ∧ Fam (P.filter fun i => e i ≠ 0)) :
    (K.filter fun e => ∀ i ∈ P, e i ≤ X i).card ≤
      ∑ S ∈ P.powerset.filter Fam, ∏ i ∈ S, X i := by
  classical
  set E := K.filter fun e => ∀ i ∈ P, e i ≤ X i
  -- each key lies in the fibre of its support
  have hcover : E ⊆ (P.powerset.filter Fam).biUnion fun S =>
      E.filter fun e => (P.filter fun i => e i ≠ 0) = S := by
    intro e he
    have heK := (mem_filter.1 he).1
    rw [mem_biUnion]
    exact ⟨P.filter fun i => e i ≠ 0,
      mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), (hK e heK).2⟩, mem_filter.2 ⟨he, rfl⟩⟩
  refine (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun S hS => ?_))
  -- the fibre of `S` injects into `∏_{i ∈ S} [1, X_i]`
  have hSP : S ⊆ P := mem_powerset.1 (mem_filter.1 hS).1
  have hinj : Set.InjOn (fun e : ℕ → ℕ => fun i (_ : i ∈ S) => e i)
      (E.filter fun e => (P.filter fun i => e i ≠ 0) = S : Finset (ℕ → ℕ)) := by
    intro e₁ h₁ e₂ h₂ heq
    have h₁' := mem_filter.1 (Finset.mem_coe.1 h₁)
    have h₂' := mem_filter.1 (Finset.mem_coe.1 h₂)
    funext i
    by_cases hi : i ∈ S
    · exact congrFun (congrFun heq i) hi
    · have z₁ : e₁ i = 0 := by
        by_cases hiP : i ∈ P
        · by_contra h
          exact hi (h₁'.2 ▸ mem_filter.2 ⟨hiP, h⟩)
        · exact (hK e₁ (mem_filter.1 h₁'.1).1).1 i hiP
      have z₂ : e₂ i = 0 := by
        by_cases hiP : i ∈ P
        · by_contra h
          exact hi (h₂'.2 ▸ mem_filter.2 ⟨hiP, h⟩)
        · exact (hK e₂ (mem_filter.1 h₂'.1).1).1 i hiP
      rw [z₁, z₂]
  have hmaps : ∀ e ∈ (E.filter fun e => (P.filter fun i => e i ≠ 0) = S),
      (fun i (_ : i ∈ S) => e i) ∈ S.pi fun i => Icc 1 (X i) := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_filter.1 he
    rw [mem_pi]
    intro i hi
    rw [mem_Icc]
    have hne : e i ≠ 0 := by
      have : i ∈ P.filter fun i => e i ≠ 0 := he2 ▸ hi
      exact (mem_filter.1 this).2
    exact ⟨Nat.one_le_iff_ne_zero.2 hne, (mem_filter.1 he1).2 i (hSP hi)⟩
  calc (E.filter fun e => (P.filter fun i => e i ≠ 0) = S).card
      ≤ (S.pi fun i => Icc 1 (X i)).card := card_le_card_of_injOn _ hmaps hinj
    _ = ∏ i ∈ S, X i := by
      rw [card_pi]
      apply prod_congr rfl
      intro i _
      simp

/-- The base list: at most `∏_{i ∈ P} (1 + X_i)` keys, i.e. the envelope with all weights one. -/
theorem base_count_le (K : Finset (ℕ → ℕ)) (P : Finset ℕ) (X : ℕ → ℕ)
    (hK : ∀ e ∈ K, ∀ i ∉ P, e i = 0) :
    (K.filter fun e => ∀ i ∈ P, e i ≤ X i).card ≤ ∏ i ∈ P, (1 + X i) := by
  classical
  have := keys_count_le K P X (fun _ => True) (fun e he => ⟨hK e he, trivial⟩)
  rw [filter_true_of_mem (fun _ _ => trivial), ← prod_one_add] at this
  exact this

end ListMath

end NDCS
