/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the convex average over the three extra lists

On a slice routed to the list case (`Assembly.ListsCase`), the eligible moduli at a stage come from
the base list and the three extra lists `A`, `B`, `C`. After the comparison of Section 4 the count
at stage `k` is an envelope `nFull (M + b_A + b_B + b_C)`, where `M k S` is the weight of the base
list on the support `S ∪ {q_k}` (at most one) and `b_X k S` that of the list `X` (at most one, and
zero unless the rule of `X` permits the support). Section 6 ("the convex average") bounds

  `φ(N + b_A + b_B + b_C) ≤ (φ(N + 3 b_A) + φ(N + 3 b_B) + φ(N + 3 b_C)) / 3`,

so that each extra list is treated alone with coefficient three: this is the weight
`wk = M + 3 b_X` of `ListMath.list_criterion`.

* `nFull_add4`, `nFull_add3`: the envelope is additive in the weights.
* `fullK_avg`: the convex average for the stage costs `fullK` (pointwise `ListMath.triple_avg`
  inside the expectation `EY`).
* `lists_avg_program`: **the three lists with the certificate's integers.** If each list `X` is
  routed to a rule `r_X` with an admissible role assignment and the weights `M + 3 b_X` satisfy the
  rule weights (`hwk` of `list_criterion`), then
  `W ∑_k E φ_k(nFull(M + b_A + b_B + b_C)) ≤ (V_A + V_B + V_C)/3 + W ∑_k tail(k)`, with
  `V_X = dpValue(r_X) + progCost(r_X)` the value of the label of `X` (`list_<rule><pivot>` of
  `no_singleton` without the continuation and `EPS`).
* `lists_avg_criterion`: the corresponding form of the slice criterion: from
  `1 ≤ init + ∑_k E φ_k(nFull(M + b_A + b_B + b_C)) + rest` (the comparison of Section 4 on the
  list slice) follows `1 ≤ init + (V_A/W + V_B/W + V_C/W)/3 + ∑_k tail(k) + rest`.

What is *not* proved here: the hypothesis `hcrit` itself (coverage of the list slice, alignment and
majorization, envelope count), the weights from the moduli, and the admissible assignment
(see `NDCS/ListInstAdm.lean` for the latter and for a sufficient condition for `hwk`).
-/
import NDCS.ListMathTotal

namespace NDCS

namespace ListInst

open Finset ListMath ListProg

/-! ### Additivity of the envelope -/

theorem nFull_add4 (M a b c : Finset ℕ → ℕ) (P : Finset ℕ) (y : ℕ → ℕ) :
    nFull (fun S => M S + a S + b S + c S) P y =
      nFull M P y + nFull a P y + nFull b P y + nFull c P y := by
  unfold nFull
  simp only [add_mul, sum_add_distrib]

theorem nFull_add3 (M a : Finset ℕ → ℕ) (P : Finset ℕ) (y : ℕ → ℕ) :
    nFull (fun S => M S + 3 * a S) P y = nFull M P y + 3 * nFull a P y := by
  unfold nFull
  simp only [add_mul, sum_add_distrib, mul_sum, mul_assoc]

/-! ### The convex average for the stage costs -/

section avg

variable {π : ℕ → ℕ → ℝ} {B L : ℕ} {qs0 T : List ℕ}

/-- **The convex average of Section 6** for one stage: the cost with the three extra lists is at
most the average of the costs with one extra list at coefficient three. -/
theorem fullK_avg (h : LawOK π B L qs0 T) (k : ℕ) (M a b c : Finset ℕ → ℕ) :
    fullK π B qs0 T (fun S => M S + a S + b S + c S) k ≤
      (fullK π B qs0 T (fun S => M S + 3 * a S) k + fullK π B qs0 T (fun S => M S + 3 * b S) k +
        fullK π B qs0 T (fun S => M S + 3 * c S) k) / 3 := by
  unfold fullK
  rw [← EY_add, ← EY_add, div_eq_mul_inv, mul_comm, ← EY_mul]
  apply EY_mono π B h.nonneg
  intro z
  rw [nFull_add4, nFull_add3, nFull_add3, nFull_add3]
  have := triple_avg (tAt qs0 T k) (dAt qs0 T k) (nFull M (Pf k) z) (nFull a (Pf k) z)
    (nFull b (Pf k) z) (nFull c (Pf k) z)
  linarith

/-- The sum over the stages of `fullK_avg`. -/
theorem sum_fullK_avg (h : LawOK π B L qs0 T) (s : Finset ℕ) (M a b c : ℕ → Finset ℕ → ℕ) :
    ∑ k ∈ s, fullK π B qs0 T (fun S => M k S + a k S + b k S + c k S) k ≤
      (∑ k ∈ s, fullK π B qs0 T (fun S => M k S + 3 * a k S) k +
        ∑ k ∈ s, fullK π B qs0 T (fun S => M k S + 3 * b k S) k +
        ∑ k ∈ s, fullK π B qs0 T (fun S => M k S + 3 * c k S) k) / 3 := by
  rw [← sum_add_distrib, ← sum_add_distrib, sum_div]
  exact sum_le_sum fun k _ => fullK_avg h k (M k) (a k) (b k) (c k)

end avg

/-! ### One extra list routed to a rule -/

/-- The data of one extra list routed to a rule (positions `3, 4, …` for the primes `5, 7, …`):
its rule, the pivot and cut of the label, and the admissible role assignment of the list program;
the weights `M + 3 b` satisfy the rule weights (`hwk` of `ListMath.list_criterion`). -/
structure Routed (qs0 : List ℕ) (I : Finset ℕ) (M b : ℕ → Finset ℕ → ℕ) where
  /-- the rule (on positions) -/
  r : Rule ℕ
  /-- the pivot of the label (`3` unless a star; `3`, `4`, `5` for a star centred at `5`, `7`,
  `≥ 11`) -/
  pivot : ℕ
  /-- the stages where the pair `{centre, q_k}` of a star with a small centre is absent -/
  cutF : ℕ → ℕ
  distinct : r.Distinct
  adm : Admissible r.kind pivot (2 + qs0.length) (roleOf r) cutF
  hwk : ∀ k ∈ Ico 3 (3 + qs0.length), ∀ S ⊆ Pf k,
    (M k S + 3 * b k S) + (if SaveAt r I k ∧ S = {3} then 1 else 0) ≤
      wRule r k (cutF k) (centreOf r) S

/-- The value of the label of a routed list: `dpValue + progCost` (`list_<rule><pivot>` of
`no_singleton` before the continuation `tail(s)[0][4]` and `EPS`). -/
noncomputable def Routed.value {qs0 : List ℕ} {I : Finset ℕ} {M b : ℕ → Finset ℕ → ℕ}
    (X : Routed qs0 I M b) (T : List ℕ) (W L : ℕ) : ℝ :=
  dpValue X.r.kind X.pivot qs0 T W L + progCost X.r X.pivot qs0 T W L

section main

variable {π : ℕ → ℕ → ℝ} {B L : ℕ} {qs0 T : List ℕ}

/-- **The three extra lists with the certificate's integers.** -/
theorem lists_avg_program (h : LawOK π B L qs0 T) (hq : Good qs0) (hne : qs0 ≠ []) (W : ℕ)
    (hpc : probCheck qs0 T (2 + qs0.length) = true) (ha3 : probAt qs0 T 3 = 1 / 4)
    (I : Finset ℕ) (hI : I.card ≤ 4) (M bA bB bC : ℕ → Finset ℕ → ℕ)
    (XA : Routed qs0 I M bA) (XB : Routed qs0 I M bB) (XC : Routed qs0 I M bC) :
    (W : ℝ) * ∑ k ∈ Ico 3 (3 + qs0.length),
        fullK π B qs0 T (fun S => M k S + bA k S + bB k S + bC k S) k ≤
      (XA.value T W L + XB.value T W L + XC.value T W L) / 3 +
        W * ∑ k ∈ Ico 3 (3 + qs0.length), tailK π B L qs0 T k := by
  have hA := list_program h hq hne W hpc XA.r XA.distinct XA.pivot XA.cutF XA.adm I hI ha3
    (fun k S => M k S + 3 * bA k S) XA.hwk
  have hB := list_program h hq hne W hpc XB.r XB.distinct XB.pivot XB.cutF XB.adm I hI ha3
    (fun k S => M k S + 3 * bB k S) XB.hwk
  have hC := list_program h hq hne W hpc XC.r XC.distinct XC.pivot XC.cutF XC.adm I hI ha3
    (fun k S => M k S + 3 * bC k S) XC.hwk
  have hav := sum_fullK_avg h (Ico 3 (3 + qs0.length)) M bA bB bC
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have := mul_le_mul_of_nonneg_left hav hW
  unfold Routed.value
  rw [mul_div_assoc', mul_add, mul_add] at this
  linarith

/-- **The list case of the slice criterion, averaged over the three extra lists.** -/
theorem lists_avg_criterion (h : LawOK π B L qs0 T) (hq : Good qs0) (hne : qs0 ≠ []) (W : ℕ)
    (hW : 0 < W) (hpc : probCheck qs0 T (2 + qs0.length) = true) (ha3 : probAt qs0 T 3 = 1 / 4)
    (I : Finset ℕ) (hI : I.card ≤ 4) (M bA bB bC : ℕ → Finset ℕ → ℕ)
    (XA : Routed qs0 I M bA) (XB : Routed qs0 I M bB) (XC : Routed qs0 I M bC) (init rest : ℝ)
    (hcrit : 1 ≤ init + ∑ k ∈ Ico 3 (3 + qs0.length),
        fullK π B qs0 T (fun S => M k S + bA k S + bB k S + bC k S) k + rest) :
    1 ≤ init + (XA.value T W L / W + XB.value T W L / W + XC.value T W L / W) / 3 +
      ∑ k ∈ Ico 3 (3 + qs0.length), tailK π B L qs0 T k + rest := by
  have hp := lists_avg_program h hq hne W hpc ha3 I hI M bA bB bC XA XB XC
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  set F := ∑ k ∈ Ico 3 (3 + qs0.length),
    fullK π B qs0 T (fun S => M k S + bA k S + bB k S + bC k S) k
  have hF : F ≤ (XA.value T W L / W + XB.value T W L / W + XC.value T W L / W) / 3 +
      ∑ k ∈ Ico 3 (3 + qs0.length), tailK π B L qs0 T k := by
    have e : (XA.value T W L / W + XB.value T W L / W + XC.value T W L / W) / 3 =
        ((XA.value T W L + XB.value T W L + XC.value T W L) / 3) / W := by
      field_simp
    rw [e, div_add' _ _ _ hW'.ne', le_div_iff₀ hW']
    linarith
  linarith

end main

end ListInst

end NDCS
