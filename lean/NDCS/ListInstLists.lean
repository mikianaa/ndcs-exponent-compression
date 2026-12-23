/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the list case of the routing, up to the comparison of Section 4

This file combines `NDCS/ListInstAvg.lean` (convex average and list program for three lists),
`NDCS/ListInstAdm.lean` (admissible role assignment, rule weights) and `NDCS/ListInstRule.lean`
(rule on primes to rule on positions, label of a key) into the list case of `Assembly.CaseBounds`
in the form

  `1 ≤ init + (V(k_A)/W + V(k_B)/W + V(k_C)/W)/3 + ∑_{3 ≤ k ≤ 2 + |qs0|} tail(k) + rest`,

where `V(k) = labelValue k = dpValue + progCost` of the label `labelOf k` of the certificate
(`list_rank43, list_triple3, list_pair3, list_fork3, list_triangle3, list_star3/4/5` of
`no_singleton` before the continuation `tail('ns')[0][4]` and `EPS`), `tail(k)` is the truncation
`E[φ(G_0(J')) ; J' ≥ L]` and `rest` the stages beyond the finite computation.

* `progCostK`, `progCost_eq`: the program's correction depends only on the label.
* `ListHyp qs0 I M b r`: the hypotheses on one extra list with rule `r` (on primes): distinct
  designated elements, `StarOK`, designated elements primes `≥ 5`, base weights `M ≤ 1` with the
  base-pair saving outside `I`, extra weights `b ≤ 1[rule permits]`, and the pair stages `Pres` of a
  star with a small centre (at most `capOf` of them after the centre; at the other stages after the
  centre the weights of the pair vanish). All weights are on positions (`ruleMap pos r`).
* `lists_key_criterion`: from `hcrit` (the slice criterion for the list slice with the weight
  `M + b_A + b_B + b_C`) and `ListHyp` for each list, the displayed inequality with the keys of the
  three rules.
* `lists_case_criterion`: the same starting from `Assembly.ListsCase`, for the rules that
  `ListsCase` provides, given the obligation `ListObl` for these rules.

## What remains (not proved here)

`ListObl` packages exactly the open mathematical steps for the real slices:
1. `hcrit`: coverage of the list slice (`Assembly.SliceFacts`, `Slice.cover_space`) through
   `Slice.slice_criterion_pow`, the alignment (`AlignChain`) and majorization (`Majorize`,
   `Dyadic`) to `1 ≤ init + ∑_k fullK (M k + b_A k + b_B k + b_C k) k + rest` (the list analogue of
   `GridCase.grid_criterion`, with the envelope count `ListMath.keys_count_le` /
   `ListMath.base_count_le`), with `init = 0` and `rest` the stages past `2 + |qs0|`;
2. the base and extra weights from the moduli (`M ≤ 1`, `b_X ≤ 1[rule permits]`), the set `I` of at
   most four stages with a base pair `5 q^e` when a list is routed to rank4, triple or pair, and the
   pair stages of a star with a small centre `p ∈ {5, 7}` (at most `p - 1` of them);
3. that the designated elements of the rules can be taken prime and `≥ 5`.
The final numerical step (in the certificate library, which may import `ListRunValue*` and
`ListRunTotal`) is: `labelValue k qsAll schedNs (10^42) 45` is evaluated by `value`,
`Delta.deltaRun_full`, `Fifth.star5gain_full` (and the savings and the peak) of
`NDCS/ListRunValue<label>.lean`, and `certificate_le_<label>` and `lists_lt` of
`NDCS/ListRunTotal.lean` give `V + contTail + EPS ≤ list_<label> < 0.998 W`; together with a bound
`rest + ∑ tail ≤ (contTail + EPS)/W` (gap 3 of `lean/ROADMAP.md`: `ListProg.Run.list_tail_bound` for
the stages beyond `N` and the truncation `J' ≥ 45`) this gives `1 < 1`.
-/
import NDCS.ListInstRule

namespace NDCS

namespace ListInst

open Finset ListMath ListProg

/-! ### The value of a label -/

/-- `progCost` as a function of the label. -/
noncomputable def progCostK (kind : RuleKind) (pivot : ℕ) (qs0 T : List ℕ) (W L : ℕ) : ℝ :=
  match kind with
  | .rank4 | .triple => ((deltaRun qs0 T W L).2.1 : ℝ) - savings qs0 T W L
  | .pair => ((deltaRun qs0 T W L).2.1 : ℝ) - savings qs0 T W L + (deltaRun qs0 T W L).2.2
  | .fork | .triangle => ((deltaRun qs0 T W L).1 : ℝ)
  | .star => if pivot = 3 then ((deltaRun qs0 T W L).1 : ℝ) - (fifthRun qs0 T W L).2
      else ((deltaRun qs0 T W L).1 : ℝ)

theorem progCost_eq (r : Rule ℕ) (pivot : ℕ) (qs0 T : List ℕ) (W L : ℕ) :
    progCost r pivot qs0 T W L = progCostK r.kind pivot qs0 T W L := by
  cases r <;> rfl

/-- **The value of a list key**: `dpValue + progCost` of its label (`list_<label>` of the
certificate before the continuation and `EPS`). -/
noncomputable def labelValue (k : Assembly.ListKey) (qs0 T : List ℕ) (W L : ℕ) : ℝ :=
  dpValue (labelOf k).1 (labelOf k).2 qs0 T W L + progCostK (labelOf k).1 (labelOf k).2 qs0 T W L

/-! ### The hypotheses on one list -/

open Classical in
/-- The hypotheses on one extra list with rule `r` (on primes); see the module docstring. -/
structure ListHyp (qs0 : List ℕ) (I : Finset ℕ) (M b : ℕ → Finset ℕ → ℕ) (r : Rule ℕ) : Prop where
  distinct : r.Distinct
  starOK : Assembly.StarOK r
  primes : ∀ e ∈ elems r, e.Prime ∧ 5 ≤ e
  base : ∀ k ∈ Ico 3 (3 + qs0.length), ∀ S ⊆ Pf k,
    M k S + (if SaveAt (ruleMap pos r) I k ∧ S = {3} then 1 else 0) ≤ 1
  extra : ∀ k ∈ Ico 3 (3 + qs0.length), ∀ S ⊆ Pf k,
    b k S ≤ if (ruleMap pos r).Permits (insert k S) then 1 else 0
  pres : ∃ Pres : Finset ℕ,
    (∀ c x y z, ruleMap pos r = .star c x y z → c < 5 → (Pres.filter (c < ·)).card ≤ capOf c) ∧
    (∀ k ∈ Ico 3 (3 + qs0.length), cutOf (ruleMap pos r) Pres k = 1 →
      M k {centreOf (ruleMap pos r)} = 0 ∧ b k {centreOf (ruleMap pos r)} = 0)

/-- The routed list of `ListHyp`. -/
noncomputable def ListHyp.routed {qs0 : List ℕ} {I : Finset ℕ} {M b : ℕ → Finset ℕ → ℕ}
    {r : Rule ℕ} (h : ListHyp qs0 I M b r) : Routed qs0 I M b :=
  routed_of qs0 I M b (ruleMap pos r) (distinct_pos r h.distinct fun e he => (h.primes e he).1)
    (centres_ruleMap_ge r h.primes) (Classical.choose h.pres) (Classical.choose_spec h.pres).1
    h.base h.extra (Classical.choose_spec h.pres).2

theorem ListHyp.value_eq {qs0 : List ℕ} {I : Finset ℕ} {M b : ℕ → Finset ℕ → ℕ}
    {r : Rule ℕ} (h : ListHyp qs0 I M b r) (T : List ℕ) (W L : ℕ) :
    h.routed.value T W L = labelValue (Assembly.keyOf r) qs0 T W L := by
  have hl := label_ruleMap r h.starOK
  unfold Routed.value labelValue
  rw [← hl, progCost_eq]
  rfl

/-! ### The list case -/

section main

variable {π : ℕ → ℕ → ℝ} {B L : ℕ} {qs0 T : List ℕ}

/-- **The list case with the keys of the three rules.** -/
theorem lists_key_criterion (h : LawOK π B L qs0 T) (hq : Good qs0) (hne : qs0 ≠ []) (W : ℕ)
    (hW : 0 < W) (hpc : probCheck qs0 T (2 + qs0.length) = true) (ha3 : probAt qs0 T 3 = 1 / 4)
    (I : Finset ℕ) (hI : I.card ≤ 4) (M bA bB bC : ℕ → Finset ℕ → ℕ) (rA rB rC : Rule ℕ)
    (hA : ListHyp qs0 I M bA rA) (hB : ListHyp qs0 I M bB rB) (hC : ListHyp qs0 I M bC rC)
    (init rest : ℝ)
    (hcrit : 1 ≤ init + ∑ k ∈ Ico 3 (3 + qs0.length),
        fullK π B qs0 T (fun S => M k S + bA k S + bB k S + bC k S) k + rest) :
    1 ≤ init + (labelValue (Assembly.keyOf rA) qs0 T W L / W +
        labelValue (Assembly.keyOf rB) qs0 T W L / W +
        labelValue (Assembly.keyOf rC) qs0 T W L / W) / 3 +
      ∑ k ∈ Ico 3 (3 + qs0.length), tailK π B L qs0 T k + rest := by
  have := lists_avg_criterion h hq hne W hW hpc ha3 I hI M bA bB bC hA.routed hB.routed hC.routed
    init rest hcrit
  rwa [hA.value_eq, hB.value_eq, hC.value_eq] at this

/-- **The open obligations of the list case** for given rules of the three lists: a law, weights,
the saving set `I` and the slice criterion `hcrit`. -/
def ListObl (π : ℕ → ℕ → ℝ) (B : ℕ) (qs0 T : List ℕ) (init rest : ℝ) (rA rB rC : Rule ℕ) :
    Prop :=
  ∃ (I : Finset ℕ) (M bA bB bC : ℕ → Finset ℕ → ℕ), I.card ≤ 4 ∧
    ListHyp qs0 I M bA rA ∧ ListHyp qs0 I M bB rB ∧ ListHyp qs0 I M bC rC ∧
    1 ≤ init + ∑ k ∈ Ico 3 (3 + qs0.length),
        fullK π B qs0 T (fun S => M k S + bA k S + bB k S + bC k S) k + rest

/-- **The list case of the routing.** On a slice in `ListsCase` with keys `k_A, k_B, k_C`, if the
open obligations `ListObl` hold for the rules that `ListsCase` provides, then
`1 ≤ init + (V(k_A)/W + V(k_B)/W + V(k_C)/W)/3 + ∑ tail + rest`. -/
theorem lists_case_criterion (h : LawOK π B L qs0 T) (hq : Good qs0) (hne : qs0 ≠ []) (W : ℕ)
    (hW : 0 < W) (hpc : probCheck qs0 T (2 + qs0.length) = true) (ha3 : probAt qs0 T 3 = 1 / 4)
    {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ} {kA kB kC : Assembly.ListKey}
    (_hctx : Assembly.SliceCtx D a b v) (hcase : Assembly.ListsCase D b v kA kB kC)
    (init rest : ℝ)
    (hobl : ∀ rA rB rC : Rule ℕ,
      (rA.Distinct ∧ Assembly.StarOK rA ∧ Assembly.keyOf rA = kA ∧
        ∀ d ∈ slice D b v, InA D d → rA.Permits (Assembly.proj d).primeFactors) →
      (rB.Distinct ∧ Assembly.StarOK rB ∧ Assembly.keyOf rB = kB ∧
        ∀ d ∈ slice D b v, InB D b v d → rB.Permits (Assembly.proj d).primeFactors) →
      (rC.Distinct ∧ Assembly.StarOK rC ∧ Assembly.keyOf rC = kC ∧
        ∀ d ∈ slice D b v, InC D b v d → rC.Permits (Assembly.proj d).primeFactors) →
      ListObl π B qs0 T init rest rA rB rC) :
    1 ≤ init + (labelValue kA qs0 T W L / W + labelValue kB qs0 T W L / W +
        labelValue kC qs0 T W L / W) / 3 +
      ∑ k ∈ Ico 3 (3 + qs0.length), tailK π B L qs0 T k + rest := by
  obtain ⟨⟨-, rA, hA1, hA2, hA3, hA4⟩, ⟨-, rB, hB1, hB2, hB3, hB4⟩, ⟨-, rC, hC1, hC2, hC3, hC4⟩⟩ :=
    hcase
  obtain ⟨I, M, bA, bB, bC, hI, hlA, hlB, hlC, hcrit⟩ :=
    hobl rA rB rC ⟨hA1, hA2, hA3, hA4⟩ ⟨hB1, hB2, hB3, hB4⟩ ⟨hC1, hC2, hC3, hC4⟩
  have := lists_key_criterion h hq hne W hW hpc ha3 I hI M bA bB bC rA rB rC hlA hlB hlC init rest
    hcrit
  rwa [hA3, hB3, hC3] at this

end main

end ListInst

end NDCS
