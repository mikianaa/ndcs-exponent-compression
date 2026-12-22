/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the total cost of a singleton-free list bounded by the list program

This file assembles the mathematical content of Section 6 of the paper that the list program
(`NDCS/ListProg*.lean`) leaves out, for one extra list routed to a rule `r` of `NDCS.classify`.

## The statement

Positions `3, …, K` (`K = 2 + |qs0|`, primes `qs0 = [5, 7, 11, …]`) carry the roles of the rule
(`roleOf r`: centre, leaf, ordinary). At the stage `k` the true count of eligible moduli of the list,
after the comparison of Section 4 and the convexity step of Section 6 (coefficient three), is a
weighted envelope `nFull (wk k)` (`NDCS/ListMathCount.lean`) whose weights are dominated by the rule
weights:

  `wk k S + 1[save k ∧ S = {5}] ≤ wRule r k (cutF k) z S`   (`hwk`),

where `wRule r k cut z S = 1 + 3·[r permits S ∪ {q_k}] - 4·[cut ∧ S = {z}]` (base list plus the
tripled extra list, minus the pair `{z, q_k}` with the small centre `z` of a star on the stages where
it is absent), and `save k` says that for the rules rank4, triple and pair the base pair `5 q_k^e` is
absent (at all stages `k ≥ 4` outside a set `I` of at most four stages).

* `list_total` (**the mathematical content of Sections 6.1–6.2**): for every law `π` satisfying
  `LawOK` and every admissible role assignment (`ListProg.Admissible`, which encodes the star pivots
  and the cap of pair slots),

    `∑_{3 ≤ k ≤ K} E φ_k(nFull (wk k)) ≤ ∑_k stageCost k + ∑_k corrK k + ∑_k tail(k)`,

  where `stageCost` is the binary cost of the list program, `corrK` is the higher-exponent correction
  of the rule (`Δ_1` for rank4 and triple, `Δ_1` plus one `Δ_0 - Δ_1` at the completion of the leaf pair
  for pair, `Δ_0` otherwise) minus the base-pair savings (rank4, triple, pair) and minus the deduction
  `3/4(Δ_0 - Δ_1)` (star centred at `5`), and `tail(k) = E[φ(G_0(J')) ; J' ≥ L]`.
* `list_program`: the same with the certificate's integers: `W · LHS ≤ dpValue + progCost + W ∑ tail`,
  where `progCost` is exactly the Python `cost` of `no_singleton` (`other - savings`,
  `other - savings + peak`, `extra`, `extra - star5gain`). It combines `list_total` with
  `ListProg.dp_sound`, `ListProg.deltaRun_sound`, `ListProg.fifthRun_sound`.
* `list_criterion`: if the comparison of Section 4 gives
  `1 ≤ init + ∑_k E φ_k(nFull (wk k)) + rest` (the slice criterion, with `rest` the stages beyond
  the finite computation), then `1 ≤ init + (dpValue + progCost)/W + ∑ tail + rest`.

## What is assumed, and how it is to be instantiated

* `LawOK π B L qs0 T`: the law of the dominating variables (the paper's `Y_i`, truncated at
  `B - 1 ≥ L`); its satisfiability is shown by `lawOK_trunc` (`NDCS/ListMathLaw.lean`) for the
  truncated `lawPt`.
* `hwk`: the envelope step. For one list, `NDCS.ListMath.keys_count_le` bounds the eligible keys of
  the list by the envelope of the permitted supports; `NDCS.classify` provides the rule `r` from the
  intersecting, singleton-free supports (`NDCS/TernarySlice.lean`, `NDCS/Routing.lean`); the convex
  average `triple_avg` reduces the three extra lists to one list with coefficient three. The
  instantiation of the alignment and majorization of Section 4 for lists (the list analogue of
  `GridCase.stage_le_gen`), which turns coverage into the hypothesis of `list_criterion`, is not
  done here.
* `Admissible`, `I.card ≤ 4`: the routing facts (position of the star centre, at most `p - 1` pair
  stages after a small centre `p`, at most four base pairs `5 q^e`).
* `probAt qs0 T 3 = 1/4` (`a_5 = 1/4`), which holds for the schedule `ns` (`probAt_three_ns`).
* `probCheck` (the calculation check of Section 6.1), required by `ListProg.dp_sound`.
-/
import NDCS.ListMathStage

namespace NDCS

namespace ListMath

open Finset ListProg CertStep

/-! ### Roles from a rule -/

/-- The role of a position in the rule `r`. -/
def roleOf (r : Rule ℕ) (i : ℕ) : Role :=
  if i ∈ r.centres then .centre else if i ∈ r.leaves then .leaf else .ord

/-- The centre of a fork or a star (`0` otherwise). -/
def centreOf : Rule ℕ → ℕ
  | .fork c _ _ => c
  | .star c _ _ _ => c
  | _ => 0

theorem roleOf_centre (r : Rule ℕ) (i : ℕ) : roleOf r i = .centre ↔ i ∈ r.centres := by
  unfold roleOf; split_ifs with h1 h2 <;> simp [h1]

theorem roleOf_leaf (r : Rule ℕ) (hr : r.Distinct) (i : ℕ) : roleOf r i = .leaf ↔ i ∈ r.leaves := by
  have hd := Rule.disjoint_centres_leaves hr
  unfold roleOf
  by_cases h1 : i ∈ r.centres
  · rw [if_pos h1]; simp only [reduceCtorEq, false_iff]; exact disjoint_left.1 hd h1
  · rw [if_neg h1]; by_cases h2 : i ∈ r.leaves <;> simp [h2]

theorem roleOf_ord (r : Rule ℕ) (i : ℕ) :
    roleOf r i = .ord ↔ i ∉ r.centres ∧ i ∉ r.leaves := by
  unfold roleOf
  by_cases h1 : i ∈ r.centres <;> by_cases h2 : i ∈ r.leaves <;> simp [h1, h2]

theorem cnt_centre (r : Rule ℕ) (k : ℕ) (z : ℕ → ℕ) :
    cntRole (roleOf r) .centre (before k) z = (supp (Pf k) z ∩ r.centres).card := by
  unfold cntRole
  rw [countP_eq_card _ (before_nodup k)]
  congr 1
  ext i
  simp [supp, Pf, roleOf_centre]
  tauto

theorem cnt_leaf (r : Rule ℕ) (hr : r.Distinct) (k : ℕ) (z : ℕ → ℕ) :
    cntRole (roleOf r) .leaf (before k) z = (supp (Pf k) z ∩ r.leaves).card := by
  unfold cntRole
  rw [countP_eq_card _ (before_nodup k)]
  congr 1
  ext i
  simp [supp, Pf, roleOf_leaf r hr]
  tauto

theorem cnt_ord (r : Rule ℕ) (k : ℕ) (z : ℕ → ℕ) :
    cntRole (roleOf r) .ord (before k) z = (supp (Pf k) z \ (r.centres ∪ r.leaves)).card := by
  unfold cntRole
  rw [countP_eq_card _ (before_nodup k)]
  congr 1
  ext i
  simp only [mem_filter, List.mem_toFinset, roleOf_ord, decide_eq_true_eq, supp, Pf, mem_sdiff,
    mem_union, not_or]
  tauto

theorem card_parts (A C Lv : Finset ℕ) (hd : Disjoint C Lv) :
    (A ∩ C).card + (A ∩ Lv).card + (A \ (C ∪ Lv)).card = A.card := by
  have h1 : (A ∩ C).card + (A ∩ Lv).card = (A ∩ (C ∪ Lv)).card := by
    rw [inter_union_distrib_left, card_union_of_disjoint]
    exact disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hd)
  rw [h1, card_inter_add_card_sdiff]

/-- **The binary part is the program's stage cost.** For the rule weights, `E[φ(nBin) ; T < L]` is
`ListProg.stageCost` of the rule's kind and roles. -/
theorem binK_eq_stageCost {π : ℕ → ℕ → ℝ} {B L : ℕ} {qs0 T : List ℕ} (h : LawOK π B L qs0 T)
    (r : Rule ℕ) (hr : r.Distinct) (cutF : ℕ → ℕ) (k : ℕ) (hcut : cutF k ≤ 1)
    (hstar : cutF k = 1 → centreOf r ≠ k ∧ ∃ a b c, r = .star (centreOf r) a b c) :
    binK π B L qs0 T (wRule r k (cutF k) (centreOf r)) k =
      stageCost r.kind qs0 T L (roleOf r) cutF k := by
  unfold stageCost binK
  rw [← EY_bexp π B (by have := h.L1; have := h.LB; omega) (probAt qs0 T) (roleOf r) (before k)
    (before_nodup k) (fun i _ => h.sum_one i) (fun i _ => h.zero i) _ (fun _ => 0)]
  apply EY_congr
  intro z _
  rw [cnt_centre, cnt_leaf r hr, cnt_ord]
  have hd := Rule.disjoint_centres_leaves hr
  have hx : xOf (codeOf (roleOf r k)) = if k ∈ r.centres then 1 else 0 := by
    simp [xOf_codeOf, roleOf_centre]
  have hy : yOf (codeOf (roleOf r k)) = if k ∈ r.leaves then 1 else 0 := by
    simp [yOf_codeOf, roleOf_leaf r hr]
  rw [hx, hy]
  unfold gCost
  rw [card_parts _ _ _ hd, ← tCnt]
  congr 2
  · rw [nBin_wRule hr (Pf k) z (k_notMem_Pf k) (cutF k) (centreOf r) hcut hstar]

/-! ### Facts from the admissible assignment -/

section adm

variable {r : Rule ℕ} {pivot K : ℕ} {cutF : ℕ → ℕ}

theorem star_of_kind (h : r.kind = .star) : ∃ c a b d, r = .star c a b d := by
  cases r <;> simp_all [Rule.kind]

/-- The centre of a star with a small centre is at the pivot. -/
theorem centre_eq_pivot (hA : Admissible r.kind pivot K (roleOf r) cutF) (hs : r.kind = .star)
    (hp : pivot < 5) (hK : pivot ≤ K) : centreOf r = pivot ∧ ∃ a b c, r = .star pivot a b c := by
  obtain ⟨c, a, b, d, rfl⟩ := star_of_kind hs
  have hmem : pivot ∈ before (K + 1) := by rw [mem_before]; have := hA.piv; omega
  have := (hA.small hs hp pivot hmem).2 rfl
  rw [roleOf_centre] at this
  simp only [Rule.centres, mem_singleton] at this
  subst this
  exact ⟨rfl, a, b, d, rfl⟩

theorem cut_facts (hA : Admissible r.kind pivot K (roleOf r) cutF) (k : ℕ) (hk : k ∈ before (K + 1)) :
    cutF k ≤ 1 ∧ (cutF k = 1 → centreOf r ≠ k ∧ ∃ a b c, r = .star (centreOf r) a b c) := by
  rcases hA.cut k hk with h0 | ⟨h1, hs, hp, hpk⟩
  · exact ⟨by omega, fun h => absurd h (by omega)⟩
  · refine ⟨by omega, fun _ => ?_⟩
    have hK : pivot ≤ K := by rw [mem_before] at hk; omega
    obtain ⟨hc, a, b, c, hr⟩ := centre_eq_pivot hA hs hp hK
    refine ⟨by omega, a, b, c, by rw [hc]; exact hr⟩

theorem cut_zero (hA : Admissible r.kind pivot K (roleOf r) cutF) (hs : r.kind ≠ .star) (k : ℕ)
    (hk : k ∈ before (K + 1)) : cutF k = 0 := by
  rcases hA.cut k hk with h0 | ⟨_, h, _⟩
  · exact h0
  · exact absurd h hs

end adm

/-! ### The per-stage correction of each rule -/

/-- The stage `k*` at which the leaf pair of the pair rule is completed. -/
def kstar : Rule ℕ → ℕ
  | .pair x y => max x y
  | _ => 0

/-- Rules with the base-pair saving. -/
def HasSave (r : Rule ℕ) : Prop := r.kind = .rank4 ∨ r.kind = .triple ∨ r.kind = .pair

/-- The stages with a saving: `k ≥ 4` outside the at most four stages `I` of base pairs `5 q^e`. -/
def SaveAt (r : Rule ℕ) (I : Finset ℕ) (k : ℕ) : Prop := HasSave r ∧ 4 ≤ k ∧ k ∉ I

instance (r : Rule ℕ) (I : Finset ℕ) (k : ℕ) : Decidable (SaveAt r I k) := by
  unfold SaveAt HasSave; infer_instance

/-- **The correction of Section 6.2 at stage `k`** for the rule `r` (pivot `pivot` for a star):
`Δ_1` (rank4, triple; pair except at `k*`), `Δ_0` (pair at `k*`, fork, triangle, star), minus the
saving `s(k)` (rank4, triple, pair) and the deduction `g5(k)` (star centred at `5`). -/
noncomputable def corrK (qs0 T : List ℕ) (L : ℕ) (r : Rule ℕ) (pivot : ℕ) (I : Finset ℕ)
    (k : ℕ) : ℝ :=
  match r with
  | .rank4 | .triple .. =>
      deltaK qs0 T L w1 k - (if 4 ≤ k ∧ k ∉ I then sK qs0 T L k else 0)
  | .pair .. =>
      (if k = kstar r then deltaK qs0 T L w0 k else deltaK qs0 T L w1 k) -
        (if 4 ≤ k ∧ k ∉ I then sK qs0 T L k else 0)
  | .fork .. | .triangle .. => deltaK qs0 T L w0 k
  | .star .. => deltaK qs0 T L w0 k - (if pivot = 3 ∧ 4 ≤ k then g5K qs0 T L k else 0)

theorem card_pair_le (k i : ℕ) : ({k, i} : Finset ℕ).card ≤ 2 := card_le_two

/-- A singleton `{i}` with `i < k` is not permitted together with `k` unless the rule permits a
pair; for rank4 and triple never. -/
theorem not_permits_rank4 (k i : ℕ) : ¬ (Rule.rank4 : Rule ℕ).Permits {k, i} := by
  simp only [Rule.Permits]; have := card_pair_le k i; omega

theorem not_permits_triple (x y z k i : ℕ) : ¬ (Rule.triple x y z).Permits {k, i} := by
  simp only [Rule.Permits]; have := card_pair_le k i; omega

theorem not_permits_pair (x y k i : ℕ) (hik : i < k) (hk : k ≠ max x y) :
    ¬ (Rule.pair x y).Permits {k, i} := by
  simp only [Rule.Permits]
  have := card_pair_le k i
  rintro (h | ⟨h, _⟩)
  · have hk' : k ∈ ({x, y} : Finset ℕ) := h ▸ mem_insert_self k {i}
    have hi' : i ∈ ({x, y} : Finset ℕ) := h ▸ mem_insert_of_mem (mem_singleton_self i)
    simp only [mem_insert, mem_singleton] at hk' hi'
    omega
  · omega

theorem not_permits_star5 (a b c k i : ℕ) (hd : (Rule.star 3 a b c).Distinct) (hk : 4 ≤ k)
    (hi : i ≠ 3) : ¬ (Rule.star 3 a b c).Permits {k, i} := by
  simp only [Rule.Permits, Rule.Distinct] at hd ⊢
  rintro ⟨_, h | ⟨ha, hb, hc⟩⟩
  · simp only [mem_insert, mem_singleton] at h; omega
  · simp only [mem_insert, mem_singleton] at ha hb hc; omega

section stage

variable {π : ℕ → ℕ → ℝ} {B L : ℕ} {qs0 T : List ℕ}

theorem fullK_mono (h : LawOK π B L qs0 T) (k : ℕ) (wt w : Finset ℕ → ℕ)
    (hw : ∀ S ⊆ Pf k, wt S ≤ w S) : fullK π B qs0 T wt k ≤ fullK π B qs0 T w k := by
  unfold fullK
  apply EY_mono π B h.nonneg
  intro z
  apply cR_mono
  unfold nFull
  exact sum_le_sum fun S hS => Nat.mul_le_mul_right _ (hw S (mem_powerset.1 hS))

/-- **One stage of a routed list.** -/
theorem stage_rule (h : LawOK π B L qs0 T) (r : Rule ℕ) (hr : r.Distinct) (pivot K : ℕ)
    (cutF : ℕ → ℕ) (hA : Admissible r.kind pivot K (roleOf r) cutF) (I : Finset ℕ)
    (ha3 : probAt qs0 T 3 = 1 / 4) (k : ℕ) (hk : k ∈ before (K + 1))
    (wt : Finset ℕ → ℕ)
    (hwt : ∀ S ⊆ Pf k, wt S + (if SaveAt r I k ∧ S = {3} then 1 else 0) ≤
      wRule r k (cutF k) (centreOf r) S) :
    fullK π B qs0 T wt k ≤ stageCost r.kind qs0 T L (roleOf r) cutF k +
      corrK qs0 T L r pivot I k + tailK π B L qs0 T k := by
  obtain ⟨hcut1, hstar⟩ := cut_facts hA k hk
  have hbin := binK_eq_stageCost h r hr cutF k hcut1 hstar
  set w := wRule r k (cutF k) (centreOf r)
  have hw4 : ∀ S ⊆ Pf k, w S ≤ 4 := fun S _ => wRule_le _ _ _ _ _
  have hw0 : w ∅ ≤ 1 := (wRule_empty r hr _ _ _).le
  have hk3 : 3 ≤ k := (mem_before.1 hk).1
  have hkK : k ≤ K := by have := (mem_before.1 hk).2; omega
  -- the saving stage, for the rules rank4, triple and pair (no cut there)
  have hsave : HasSave r → fullK π B qs0 T wt k ≤ fullK π B qs0 T w k -
      (if 4 ≤ k ∧ k ∉ I then sK qs0 T L k else 0) := by
    intro hs
    have hns : r.kind ≠ .star := by
      rcases hs with h1 | h1 | h1 <;> rw [h1] <;> simp
    have hc0 := cut_zero hA hns k hk
    split_ifs with hkI
    · apply stage_save h k hkI.1 (by rw [ha3]) wt w
      · intro S hS
        have := hwt S hS
        simp only [SaveAt, hs, hkI.1, hkI.2, true_and, not_false_eq_true] at this
        exact this
      · intro S _
        simp only [w, hc0]
        exact one_le_wRule r k _ S
    · rw [sub_zero]
      apply fullK_mono h k wt w
      intro S hS
      have := hwt S hS
      omega
  have hle : fullK π B qs0 T wt k ≤ fullK π B qs0 T w k := by
    apply fullK_mono h k wt w
    intro S hS
    have := hwt S hS
    omega
  cases r with
  | rank4 =>
    have hs : HasSave .rank4 := Or.inl rfl
    have h1 := stage_mode1 h k w hw4 hw0 (fun S hS hc => by
      obtain ⟨i, rfl⟩ := card_eq_one.1 hc
      exact wRule_single_le _ _ _ _ _ (not_permits_rank4 k i))
    have := hsave hs
    simp only [corrK]
    rw [hbin] at h1
    linarith
  | triple x y z =>
    have hs : HasSave (.triple x y z) := Or.inr (Or.inl rfl)
    have h1 := stage_mode1 h k w hw4 hw0 (fun S hS hc => by
      obtain ⟨i, rfl⟩ := card_eq_one.1 hc
      exact wRule_single_le _ _ _ _ _ (not_permits_triple x y z k i))
    have := hsave hs
    simp only [corrK]
    rw [hbin] at h1
    linarith
  | pair x y =>
    have hs : HasSave (.pair x y) := Or.inr (Or.inr rfl)
    have := hsave hs
    simp only [corrK, kstar]
    by_cases hks : k = max x y
    · rw [if_pos hks]
      have h0 := stage_mode0 h k w hw4 hw0
      rw [hbin] at h0
      linarith
    · rw [if_neg hks]
      have h1 := stage_mode1 h k w hw4 hw0 (fun S hS hc => by
        obtain ⟨i, rfl⟩ := card_eq_one.1 hc
        have hi : i ∈ Pf k := hS (mem_singleton_self i)
        have hik : i < k := (mem_before.1 (List.mem_toFinset.1 hi)).2
        exact wRule_single_le _ _ _ _ _ (not_permits_pair x y k i hik hks))
      rw [hbin] at h1
      linarith
  | fork c x y =>
    have h0 := stage_mode0 h k w hw4 hw0
    simp only [corrK]
    rw [hbin] at h0
    linarith
  | triangle x y z =>
    have h0 := stage_mode0 h k w hw4 hw0
    simp only [corrK]
    rw [hbin] at h0
    linarith
  | star c x y z =>
    simp only [corrK]
    by_cases hg : pivot = 3 ∧ 4 ≤ k
    · rw [if_pos hg]
      -- the centre is at position `3`
      obtain ⟨hc, -⟩ := centre_eq_pivot hA rfl (by omega) (by omega)
      simp only [centreOf] at hc
      have hc3 : c = 3 := hc.trans hg.1
      subst hc3
      have hgain := stage_gain h k hg.2 (by rw [ha3]) w hw4 hw0 (fun z' hz3 S hS hc => by
        obtain ⟨i, rfl⟩ := card_eq_one.1 hc
        have hi : i ∈ supp (Pf k) z' := hS (mem_singleton_self i)
        have hi3 : i ≠ 3 := fun e => by
          have := one_le_of_mem_supp hi; rw [e, hz3] at this; omega
        exact wRule_single_le _ _ _ _ _ (not_permits_star5 x y z k i hr hg.2 hi3))
      rw [hbin] at hgain
      linarith
    · rw [if_neg hg, sub_zero]
      have h0 := stage_mode0 h k w hw4 hw0
      rw [hbin] at h0
      linarith

end stage

/-! ### The total over the stages -/

section total

variable {π : ℕ → ℕ → ℝ} {B L : ℕ} {qs0 T : List ℕ}

/-- **The total cost of a routed list (Sections 6.1–6.2).** -/
theorem list_total (h : LawOK π B L qs0 T) (r : Rule ℕ) (hr : r.Distinct) (pivot : ℕ)
    (cutF : ℕ → ℕ) (hA : Admissible r.kind pivot (2 + qs0.length) (roleOf r) cutF) (I : Finset ℕ)
    (ha3 : probAt qs0 T 3 = 1 / 4) (wk : ℕ → Finset ℕ → ℕ)
    (hwk : ∀ k ∈ Ico 3 (3 + qs0.length), ∀ S ⊆ Pf k,
      wk k S + (if SaveAt r I k ∧ S = {3} then 1 else 0) ≤ wRule r k (cutF k) (centreOf r) S) :
    ∑ k ∈ Ico 3 (3 + qs0.length), fullK π B qs0 T (wk k) k ≤
      ∑ k ∈ Ico 3 (3 + qs0.length), stageCost r.kind qs0 T L (roleOf r) cutF k +
      ∑ k ∈ Ico 3 (3 + qs0.length), corrK qs0 T L r pivot I k +
      ∑ k ∈ Ico 3 (3 + qs0.length), tailK π B L qs0 T k := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  have hk' : k ∈ before (2 + qs0.length + 1) := by
    rw [mem_before]; have := mem_Ico.1 hk; omega
  exact stage_rule h r hr pivot _ cutF hA I ha3 k hk' (wk k) (hwk k hk)

/-! ### The certificate's integers -/

theorem deltaGo_peak_ge (T : List ℕ) : ∀ (qs : List ℕ) (k : ℕ) (f v : List ℕ) (e o p : ℤ),
    p ≤ (deltaGo T qs k f v e o p).2.2
  | [], _, _, _, _, _, _ => le_rfl
  | q :: qs, k, f, v, e, o, p => by
    simp only [deltaGo, force_eq, forceZ_eq, forceList_eq]
    exact (le_max_left _ _).trans (deltaGo_peak_ge T qs _ _ _ _ _ _)

theorem peak_nonneg (qs0 T : List ℕ) (W L : ℕ) : 0 ≤ (deltaRun qs0 T W L).2.2 :=
  deltaGo_peak_ge T qs0 3 _ _ 0 0 0

/-- **The program's cost of the label** (`cost` in `no_singleton` of `verify_general.py`, without the
continuation `tail(s)[0][4]` and `EPS`). -/
noncomputable def progCost (r : Rule ℕ) (pivot : ℕ) (qs0 T : List ℕ) (W L : ℕ) : ℝ :=
  match r with
  | .rank4 | .triple .. => ((deltaRun qs0 T W L).2.1 : ℝ) - savings qs0 T W L
  | .pair .. => ((deltaRun qs0 T W L).2.1 : ℝ) - savings qs0 T W L + (deltaRun qs0 T W L).2.2
  | .fork .. | .triangle .. => ((deltaRun qs0 T W L).1 : ℝ)
  | .star .. => if pivot = 3 then ((deltaRun qs0 T W L).1 : ℝ) - (fifthRun qs0 T W L).2
      else ((deltaRun qs0 T W L).1 : ℝ)

theorem sum_save (qs0 T : List ℕ) (L : ℕ) (I : Finset ℕ) :
    ∑ k ∈ Ico 3 (3 + qs0.length), (if 4 ≤ k ∧ k ∉ I then sK qs0 T L k else 0) =
      ∑ k ∈ (Ico 4 (3 + qs0.length)).filter (· ∉ I), sK qs0 T L k := by
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext k; simp only [mem_filter, mem_Ico]
  exact ⟨fun ⟨⟨_, b⟩, c, d⟩ => ⟨⟨c, b⟩, d⟩, fun ⟨⟨a, b⟩, d⟩ => ⟨⟨by omega, b⟩, a, d⟩⟩

theorem sum_gain (qs0 T : List ℕ) (L : ℕ) :
    ∑ k ∈ Ico 3 (3 + qs0.length), (if 3 = 3 ∧ 4 ≤ k then g5K qs0 T L k else 0) =
      ∑ k ∈ Ico 4 (3 + qs0.length), g5K qs0 T L k := by
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext k; simp only [mem_filter, mem_Ico, true_and]; omega

theorem pair_sum (s : Finset ℕ) (kk : ℕ) (f g : ℕ → ℝ) :
    ∑ k ∈ s, (if k = kk then f k else g k) =
      ∑ k ∈ s, g k + (if kk ∈ s then f kk - g kk else 0) := by
  have : ∑ k ∈ s, (if k = kk then f k else g k) =
      ∑ k ∈ s, (g k + if k = kk then f k - g k else 0) :=
    sum_congr rfl fun k _ => by split_ifs <;> ring
  rw [this, sum_add_distrib, sum_ite_eq']

/-- **The corrections are bounded by the program's corrections.** -/
theorem corr_le (r : Rule ℕ) (pivot : ℕ) (qs0 T : List ℕ) (hq : Good qs0) (hne : qs0 ≠ [])
    (W L : ℕ) (hL : 1 ≤ L) (I : Finset ℕ) (hI : I.card ≤ 4) :
    (W : ℝ) * ∑ k ∈ Ico 3 (3 + qs0.length), corrK qs0 T L r pivot I k ≤ progCost r pivot qs0 T W L := by
  obtain ⟨d0, d1, d2⟩ := deltaRun_sound qs0 T hq W L hL
  obtain ⟨f1, f2⟩ := fifthRun_sound qs0 T hq hne W L hL
  have hsv := f2 I hI
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  cases r with
  | rank4 =>
    simp only [corrK, progCost]
    rw [sum_sub_distrib, sum_save, mul_sub]
    linarith
  | triple x y z =>
    simp only [corrK, progCost]
    rw [sum_sub_distrib, sum_save, mul_sub]
    linarith
  | pair x y =>
    have hc : ∀ k, corrK qs0 T L (.pair x y) pivot I k =
        (if k = max x y then deltaK qs0 T L w0 k else deltaK qs0 T L w1 k) -
          (if 4 ≤ k ∧ k ∉ I then sK qs0 T L k else 0) := fun k => rfl
    rw [sum_congr rfl fun k _ => hc k]
    simp only [progCost]
    rw [sum_sub_distrib, sum_save, mul_sub, pair_sum]
    have hp := peak_nonneg qs0 T W L
    have hp' : (0 : ℝ) ≤ ((deltaRun qs0 T W L).2.2 : ℝ) := by exact_mod_cast hp
    split_ifs with hm
    · have := d2 (max x y) hm
      push_cast at this
      rw [mul_add] at this
      linarith
    · linarith
  | fork c x y =>
    simp only [corrK, progCost]
    linarith
  | triangle x y z =>
    simp only [corrK, progCost]
    linarith
  | star c x y z =>
    simp only [corrK, progCost]
    by_cases hp : pivot = 3
    · rw [if_pos hp]
      subst hp
      rw [sum_sub_distrib, sum_gain, mul_sub]
      linarith
    · rw [if_neg hp]
      simp only [hp, false_and, if_false, sub_zero]
      linarith

/-- **The total cost of a routed list, with the certificate's integers.** `W` times the sum over
the stages `3, …, 2 + |qs0|` of the true list costs is at most `dpValue + progCost + W ∑ tail`. -/
theorem list_program (h : LawOK π B L qs0 T) (hq : Good qs0) (hne : qs0 ≠ []) (W : ℕ)
    (hpc : probCheck qs0 T (2 + qs0.length) = true)
    (r : Rule ℕ) (hr : r.Distinct) (pivot : ℕ)
    (cutF : ℕ → ℕ) (hA : Admissible r.kind pivot (2 + qs0.length) (roleOf r) cutF) (I : Finset ℕ)
    (hI : I.card ≤ 4) (ha3 : probAt qs0 T 3 = 1 / 4) (wk : ℕ → Finset ℕ → ℕ)
    (hwk : ∀ k ∈ Ico 3 (3 + qs0.length), ∀ S ⊆ Pf k,
      wk k S + (if SaveAt r I k ∧ S = {3} then 1 else 0) ≤ wRule r k (cutF k) (centreOf r) S) :
    (W : ℝ) * ∑ k ∈ Ico 3 (3 + qs0.length), fullK π B qs0 T (wk k) k ≤
      dpValue r.kind pivot qs0 T W L + progCost r pivot qs0 T W L +
      W * ∑ k ∈ Ico 3 (3 + qs0.length), tailK π B L qs0 T k := by
  have ht := list_total h r hr pivot cutF hA I ha3 wk hwk
  have hdp := dp_sound r.kind pivot qs0 T hq W L h.L1 hpc (roleOf r) cutF hA
  have hc := corr_le r pivot qs0 T hq hne W L h.L1 I hI
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have := mul_le_mul_of_nonneg_left ht hW
  rw [mul_add, mul_add] at this
  linarith

/-- **The list case of the slice criterion.** If the comparison of Section 4 gives
`1 ≤ init + ∑_k E φ_k(nFull (wk k)) + rest` for a slice routed to the list case with rule `r`, then
`1 ≤ init + (dpValue + progCost) / W + ∑_k tail(k) + rest`: the right side is the certificate's
value of the label (`list_<rule><pivot>` without the continuation and `EPS`) divided by `W`, plus the
truncation tails. -/
theorem list_criterion (h : LawOK π B L qs0 T) (hq : Good qs0) (hne : qs0 ≠ []) (W : ℕ)
    (hW : 0 < W) (hpc : probCheck qs0 T (2 + qs0.length) = true)
    (r : Rule ℕ) (hr : r.Distinct) (pivot : ℕ)
    (cutF : ℕ → ℕ) (hA : Admissible r.kind pivot (2 + qs0.length) (roleOf r) cutF) (I : Finset ℕ)
    (hI : I.card ≤ 4) (ha3 : probAt qs0 T 3 = 1 / 4) (wk : ℕ → Finset ℕ → ℕ)
    (hwk : ∀ k ∈ Ico 3 (3 + qs0.length), ∀ S ⊆ Pf k,
      wk k S + (if SaveAt r I k ∧ S = {3} then 1 else 0) ≤ wRule r k (cutF k) (centreOf r) S)
    (init rest : ℝ)
    (hcrit : 1 ≤ init + ∑ k ∈ Ico 3 (3 + qs0.length), fullK π B qs0 T (wk k) k + rest) :
    1 ≤ init + (dpValue r.kind pivot qs0 T W L + progCost r pivot qs0 T W L) / W +
      ∑ k ∈ Ico 3 (3 + qs0.length), tailK π B L qs0 T k + rest := by
  have hp := list_program h hq hne W hpc r hr pivot cutF hA I hI ha3 wk hwk
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have : ∑ k ∈ Ico 3 (3 + qs0.length), fullK π B qs0 T (wk k) k ≤
      (dpValue r.kind pivot qs0 T W L + progCost r pivot qs0 T W L) / W +
      ∑ k ∈ Ico 3 (3 + qs0.length), tailK π B L qs0 T k := by
    rw [div_add' _ _ _ hW'.ne', le_div_iff₀ hW']
    linarith
  linarith

end total

/-! ### The convex average of Section 6 -/

/-- **The convex average** `φ(M + b₁ + b₂ + b₃) ≤ (φ(M + 3b₁) + φ(M + 3b₂) + φ(M + 3b₃)) / 3`
in integer form: three extra lists are bounded by single lists with coefficient three. -/
theorem triple_avg_nat (t M b₁ b₂ b₃ : ℕ) :
    3 * (2 * (M + b₁ + b₂ + b₃) - t) ≤
      (2 * (M + 3 * b₁) - t) + (2 * (M + 3 * b₂) - t) + (2 * (M + 3 * b₃) - t) := by
  omega

theorem triple_avg (t d M b₁ b₂ b₃ : ℕ) :
    cR t d (M + b₁ + b₂ + b₃) ≤
      (cR t d (M + 3 * b₁) + cR t d (M + 3 * b₂) + cR t d (M + 3 * b₃)) / 3 := by
  unfold cR
  have h := triple_avg_nat t M b₁ b₂ b₃
  have h' : (3 : ℝ) * ((2 * (M + b₁ + b₂ + b₃) - t : ℕ) : ℝ) ≤
      ((2 * (M + 3 * b₁) - t : ℕ) : ℝ) + ((2 * (M + 3 * b₂) - t : ℕ) : ℝ) +
        ((2 * (M + 3 * b₃) - t : ℕ) : ℝ) := by exact_mod_cast h
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have e : (((2 * (M + 3 * b₁) - t : ℕ) : ℝ) / d + ((2 * (M + 3 * b₂) - t : ℕ) : ℝ) / d +
      ((2 * (M + 3 * b₃) - t : ℕ) : ℝ) / d) / 3 =
      ((((2 * (M + 3 * b₁) - t : ℕ) : ℝ) + ((2 * (M + 3 * b₂) - t : ℕ) : ℝ) +
        ((2 * (M + 3 * b₃) - t : ℕ) : ℝ)) / 3) / d := by ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hd

/-! ### `a_5 = 1/4` for the schedule `ns` -/

theorem probAt_three_ns (l : List ℕ) : probAt (5 :: l) GridCert.schedNs 3 = 1 / 4 := by
  simp [probAt, PAt, qAt, dAt, tAt, GridCert.stageP, GridCert.stageT, GridCert.schedNs]
  norm_num

end ListMath

end NDCS
