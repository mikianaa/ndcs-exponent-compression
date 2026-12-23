/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the admissible role assignment of a routed list, and the rule weights

The list program (`NDCS/ListProg*.lean`) is sound for every *admissible* assignment of roles
(`ListProg.Admissible`): the label `(kind, pivot)`, the roles centre/leaf/ordinary of the positions
`3, …, K`, and the stages `cutF` where the pair `{z, q_k}` of a star with a small centre `z` is
absent. This file constructs the assignment from the rule of a list (on positions: `3` is the
prime `5`, `4` the prime `7`, …):

* `pivotOf r`: `3` unless `r` is a star; for a star with centre at position `c`, `c` if `c < 5`
  (centre `5` or `7`: the labels `star3`, `star4`), and `5` otherwise (centre `≥ 11`: `star5`).
* `cutOf r Pres`: for a star with a small centre `c`, a cut (`1`) at every stage `k > c` outside the
  set `Pres` of stages where the pair `{c, k}` is present; `0` otherwise.
* `adm_of_rule`: **the assignment `(pivotOf r, roleOf r, cutOf r Pres)` is admissible**, provided
  the centre is at a position `≥ 3` (the moduli are prime to `6`) and, for a star with a small
  centre `c`, at most `capOf c` (`4` for `c = 3`, i.e. the prime `5`; `6` for `c = 4`, the prime `7`)
  stages after `c` carry the pair (the paper's "at most `p - 1` pair stages after a small centre
  `p`"; this bound is a hypothesis here).
* `hwk_of`: **a sufficient condition for the rule weights** (`hwk` of `ListMath.list_criterion`)
  with the weights `M + 3 b` of `NDCS/ListInstAvg.lean`: the base weight is at most one and vanishes
  on `{3}` at the saving stages, the extra weight is at most one and only on permitted supports,
  and both vanish on the pair `{c}` at a cut stage.
* `routed_of`: the data `ListInst.Routed` from these hypotheses.
-/
import NDCS.ListInstAvg

namespace NDCS

namespace ListInst

open Finset ListMath ListProg

/-! ### The label and the cut of a rule -/

/-- The pivot of the label of a rule (positions: `3` is the prime `5`, `4` the prime `7`). -/
def pivotOf : Rule ℕ → ℕ
  | .star c _ _ _ => if c < 5 then c else 5
  | _ => 3

/-- The cut stages of a star with a small centre `c`: the stages `k > c` outside `Pres`. -/
def cutOf (r : Rule ℕ) (Pres : Finset ℕ) (k : ℕ) : ℕ :=
  match r with
  | .star c _ _ _ => if c < 5 ∧ c < k ∧ k ∉ Pres then 1 else 0
  | _ => 0

theorem cutOf_le (r : Rule ℕ) (Pres : Finset ℕ) (k : ℕ) : cutOf r Pres k ≤ 1 := by
  cases r <;> simp only [cutOf] <;> (try split_ifs) <;> omega

theorem star_of_cutOf {r : Rule ℕ} {Pres : Finset ℕ} {k : ℕ} (h : cutOf r Pres k = 1) :
    ∃ c x y z, r = .star c x y z ∧ c < 5 ∧ c < k ∧ k ∉ Pres := by
  cases r with
  | star c x y z =>
    simp only [cutOf] at h
    split_ifs at h with hc
    · exact ⟨c, x, y, z, rfl, hc⟩
  | _ => simp [cutOf] at h

/-! ### Counting along `before` -/

theorem countP_mem_le (l : List ℕ) (hl : l.Nodup) (s : Finset ℕ) :
    l.countP (fun i => decide (i ∈ s)) ≤ s.card := by
  rw [List.countP_eq_length_filter]
  have hnd : (l.filter fun i => decide (i ∈ s)).Nodup := hl.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  apply card_le_card
  intro i hi
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
  exact hi.2

theorem card_centres_le (r : Rule ℕ) : r.centres.card ≤ r.kind.nC := by
  cases r <;> simp [Rule.centres, Rule.kind, RuleKind.nC]

theorem card_leaves_le (r : Rule ℕ) : r.leaves.card ≤ r.kind.nL := by
  cases r with
  | rank4 => simp [Rule.leaves, Rule.kind, RuleKind.nL]
  | triple x y z => exact card_le_three
  | pair x y => exact card_le_two
  | fork c x y => exact card_le_two
  | triangle x y z => exact card_le_three
  | star c x y z => exact card_le_three

theorem roleOf_leaf_mem {r : Rule ℕ} {i : ℕ} (h : roleOf r i = .leaf) : i ∈ r.leaves := by
  unfold roleOf at h
  split_ifs at h with h1 h2
  exact h2

/-! ### Admissibility -/

/-- **The admissible assignment of a rule.** -/
theorem adm_of_rule (r : Rule ℕ) (hc3 : ∀ c ∈ r.centres, 3 ≤ c) (K : ℕ) (Pres : Finset ℕ)
    (hcap : ∀ c x y z, r = .star c x y z → c < 5 → (Pres.filter (c < ·)).card ≤ capOf c) :
    Admissible r.kind (pivotOf r) K (roleOf r) (cutOf r Pres) where
  piv := by
    cases r with
    | star c x y z =>
      have := hc3 c (by simp [Rule.centres])
      simp only [pivotOf]; split_ifs <;> omega
    | _ => simp [pivotOf]
  piv3 := by
    intro hk
    cases r with
    | star c x y z => exact absurd rfl hk
    | _ => rfl
  centres := by
    unfold stC
    refine le_trans ?_ ((countP_mem_le _ (before_nodup (K + 1)) r.centres).trans (card_centres_le r))
    apply List.countP_mono_left
    intro i _ hi
    simp only [decide_eq_true_eq] at hi ⊢
    exact (roleOf_centre r i).1 hi
  leaves := by
    unfold stB
    refine le_trans ?_ ((countP_mem_le _ (before_nodup (K + 1)) r.leaves).trans (card_leaves_le r))
    apply List.countP_mono_left
    intro i _ hi
    simp only [decide_eq_true_eq] at hi ⊢
    exact roleOf_leaf_mem hi
  small := by
    intro hs hp i _
    obtain ⟨c, a, b, d, rfl⟩ := star_of_kind hs
    simp only [pivotOf] at hp ⊢
    split_ifs at hp ⊢ with hc
    · rw [roleOf_centre]; simp [Rule.centres]
    · omega
  large := by
    intro hs hp i _ hi
    obtain ⟨c, a, b, d, rfl⟩ := star_of_kind hs
    rw [roleOf_centre] at hi
    simp only [Rule.centres, mem_singleton] at hi
    subst hi
    simp only [pivotOf] at hp
    split_ifs at hp with hc <;> omega
  cut := by
    intro i _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (cutOf_le r Pres i) with h0 | h1
    · exact Or.inl h0
    · obtain ⟨c, x, y, z, rfl, hc, hci, -⟩ := star_of_cutOf h1
      refine Or.inr ⟨h1, rfl, ?_⟩
      simp only [pivotOf, if_pos hc]
      exact ⟨hc, hci⟩
  cap := by
    intro hs hp
    obtain ⟨c, a, b, d, rfl⟩ := star_of_kind hs
    have hc : c < 5 := by
      simp only [pivotOf] at hp; split_ifs at hp with h <;> omega
    simp only [pivotOf, if_pos hc]
    refine le_trans ?_ ((countP_mem_le _ (before_nodup (K + 1)) (Pres.filter (c < ·))).trans
      (hcap c a b d rfl hc))
    unfold stU
    apply List.countP_mono_left
    intro i _ hi
    simp only [decide_eq_true_eq, mem_filter] at hi ⊢
    obtain ⟨-, -, hci, h0⟩ := hi
    refine ⟨?_, hci⟩
    by_contra hP
    simp only [cutOf, if_pos (⟨hc, hci, hP⟩ : c < 5 ∧ c < i ∧ i ∉ Pres)] at h0
    exact one_ne_zero h0

/-! ### The rule weights -/

open Classical in
/-- **A sufficient condition for `hwk`.** -/
theorem hwk_of (r : Rule ℕ) (I Pres : Finset ℕ) (M b : ℕ → Finset ℕ → ℕ) (k : ℕ)
    (S : Finset ℕ)
    (hM : M k S + (if SaveAt r I k ∧ S = {3} then 1 else 0) ≤ 1)
    (hb : b k S ≤ if r.Permits (insert k S) then 1 else 0)
    (hcut : cutOf r Pres k = 1 → S = {centreOf r} → M k S = 0 ∧ b k S = 0) :
    (M k S + 3 * b k S) + (if SaveAt r I k ∧ S = {3} then 1 else 0) ≤
      wRule r k (cutOf r Pres k) (centreOf r) S := by
  unfold wRule
  by_cases hc : cutOf r Pres k = 1 ∧ S = {centreOf r}
  · obtain ⟨hM0, hb0⟩ := hcut hc.1 hc.2
    obtain ⟨c, x, y, z, rfl, -⟩ := star_of_cutOf hc.1
    have hns : ¬ (SaveAt (.star c x y z) I k ∧ S = {3}) := by
      rintro ⟨⟨hs, -⟩, -⟩
      rcases hs with h | h | h <;> simp [Rule.kind] at h
    rw [if_neg hns, hM0, hb0]
    omega
  · rw [if_neg hc]
    split_ifs at hb hM ⊢ <;> omega

open Classical in
/-- **A routed list** from a rule on positions and the weight conditions of `hwk_of`. -/
noncomputable def routed_of (qs0 : List ℕ) (I : Finset ℕ) (M b : ℕ → Finset ℕ → ℕ) (r : Rule ℕ)
    (hr : r.Distinct) (hc3 : ∀ c ∈ r.centres, 3 ≤ c) (Pres : Finset ℕ)
    (hcap : ∀ c x y z, r = .star c x y z → c < 5 → (Pres.filter (c < ·)).card ≤ capOf c)
    (hM : ∀ k ∈ Ico 3 (3 + qs0.length), ∀ S ⊆ Pf k,
      M k S + (if SaveAt r I k ∧ S = {3} then 1 else 0) ≤ 1)
    (hb : ∀ k ∈ Ico 3 (3 + qs0.length), ∀ S ⊆ Pf k,
      b k S ≤ if r.Permits (insert k S) then 1 else 0)
    (hcut : ∀ k ∈ Ico 3 (3 + qs0.length), cutOf r Pres k = 1 →
      M k {centreOf r} = 0 ∧ b k {centreOf r} = 0) :
    Routed qs0 I M b where
  r := r
  pivot := pivotOf r
  cutF := cutOf r Pres
  distinct := hr
  adm := adm_of_rule r hc3 _ Pres hcap
  hwk := fun k hk S hS => hwk_of r I Pres M b k S (hM k hk S hS) (hb k hk S hS)
    (fun h1 h2 => by subst h2; exact hcut k hk h1)

@[simp] theorem routed_of_r (qs0 : List ℕ) (I : Finset ℕ) (M b : ℕ → Finset ℕ → ℕ) (r : Rule ℕ)
    (hr hc3 Pres hcap hM hb hcut) :
    (routed_of qs0 I M b r hr hc3 Pres hcap hM hb hcut).r = r := rfl

@[simp] theorem routed_of_pivot (qs0 : List ℕ) (I : Finset ℕ) (M b : ℕ → Finset ℕ → ℕ)
    (r : Rule ℕ) (hr hc3 Pres hcap hM hb hcut) :
    (routed_of qs0 I M b r hr hc3 Pres hcap hM hb hcut).pivot = pivotOf r := rfl

end ListInst

end NDCS
