/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6.1: the count formula for singleton-free lists

Section 6.1 of the paper ("Maximizing the binary costs") bounds the binary count of a list governed
by one of the rules of `NDCS/Rules.lean` by

  `2^(j+c+b) + 3 ∑_{u ≤ c} ∑_{v ≤ b} ∑_{i ≤ j} C(b,v) C(j,i) R(u+x, v+y, 1+u+v+i)`,

where `c, b, j` are the successful centres, leaves and ordinary primes, `(x, y)` is the role of the
current prime and `R(u, v, w)` indicates that a support with `u` centres, `v` leaves and size `w` is
permitted. The certificate `verification/experiments/verify_general.py` implements `R` as
`permits(rule, c, b, size)` and the count as `number(rule, ac, ab, xc, xb, j)`.

This file proves:

* `permitsNum`, a transcription of `permits`, and `Rule.permits_iff`: for distinct designated
  elements, `r.Permits S` holds iff `permitsNum r.kind |S ∩ centres| |S ∩ leaves| |S|`. So
  permission depends only on these three numbers (`Rule.permits_congr`).
* `numberNat`, a transcription of `number`, and the counting theorem `Rule.card_permitted`: for an
  available set `A` and a current prime `p ∉ A`, the number of `T ⊆ A` with `insert p T` permitted
  is `cnt` (the triple binomial sum, with the factor `C(c,u)`, which is `1` since a rule has at most
  one centre). Hence `Rule.number_eq_card` identifies `numberNat` with
  `2^|A| + 3 · #{permitted T}` and `Rule.list_count_le` bounds the base list `2^|A|` plus up to
  three extra lists of permitted supports by `numberNat`.
* The monotonicity facts of the role exchange, for counts within the rule's numbers of designated
  elements (`RuleKind.nC`, `RuleKind.nL`): an ordinary success turned into a leaf success
  (`number_leaf_ge`) or into a centre success (`number_centre_ge`), and a leaf success turned into a
  centre success (`number_leafToCentre_ge`), never decrease `numberNat`. The feasibility bounds
  are necessary: e.g. `number('fork', 0, 5, 0, 0, 0) < number('fork', 0, 4, 0, 0, 1)`, because
  `permits` is not monotone in `b` beyond the actual number of leaves (fork has `b == 2`).

Use: the envelope step of Section 6 bounds the number `F` of eligible moduli at a stage of a
singleton-free list by `numberNat` evaluated at the successes, and the dynamic program over roles
uses the monotonicity facts to move successes to the most influential positions.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import NDCS.Rules

namespace NDCS

open Finset

/-- The six kinds of rule, forgetting the designated elements. -/
inductive RuleKind
  | rank4 | triple | pair | fork | triangle | star
  deriving DecidableEq

/-- Number of designated centres of a rule kind (`RULES` in the certificate). -/
def RuleKind.nC : RuleKind → ℕ
  | .fork => 1
  | .star => 1
  | _ => 0

/-- Number of designated leaves of a rule kind (`RULES` in the certificate). -/
def RuleKind.nL : RuleKind → ℕ
  | .rank4 => 0
  | .pair => 2
  | .fork => 2
  | _ => 3

/-- Transcription of `permits(rule, c, b, size)` from `verify_general.py`. -/
def permitsNum (k : RuleKind) (c b size : ℕ) : Bool :=
  if size < 2 then false else
  match k with
  | .rank4 => decide (4 ≤ size)
  | .triple => decide (3 ≤ size) && decide (1 ≤ b)
  | .pair => if size = 2 then decide (b = 2) else decide (1 ≤ b)
  | .fork => if size = 2 then decide (c = 1) && decide (b = 1) else decide (c = 1) || decide (b = 2)
  | .triangle => decide (2 ≤ c + b)
  | .star => decide (c = 1) || decide (b = 3)

/-- Transcription of `number(rule, ac, ab, xc, xb, j)` from `verify_general.py`. -/
def numberNat (k : RuleKind) (ac ab xc xb j : ℕ) : ℕ :=
  2 ^ (j + ac + ab) + 3 * ∑ c ∈ range (ac + 1), ∑ b ∈ range (ab + 1),
    ab.choose b * ∑ i ∈ range (j + 1), if permitsNum k (c + xc) (b + xb) (1 + c + b + i) then
      j.choose i else 0

variable {α : Type*} [DecidableEq α]

/-- The kind of a rule. -/
def Rule.kind : Rule α → RuleKind
  | .rank4 => .rank4
  | .triple .. => .triple
  | .pair .. => .pair
  | .fork .. => .fork
  | .triangle .. => .triangle
  | .star .. => .star

/-- The designated centres (as in `RULES`, the triangle has three leaves and no centre). -/
def Rule.centres : Rule α → Finset α
  | .fork c _ _ => {c}
  | .star c _ _ _ => {c}
  | _ => ∅

/-- The designated leaves. -/
def Rule.leaves : Rule α → Finset α
  | .rank4 => ∅
  | .triple x y z => {x, y, z}
  | .pair x y => {x, y}
  | .fork _ x y => {x, y}
  | .triangle x y z => {x, y, z}
  | .star _ x y z => {x, y, z}

/-! ### Part (a): permission depends only on the three numbers -/

theorem card_inter_insert {S T : Finset α} {a : α} (ha : a ∉ T) :
    (S ∩ insert a T).card = (S ∩ T).card + if a ∈ S then 1 else 0 := by
  by_cases h : a ∈ S
  · rw [inter_insert_of_mem h, card_insert_of_notMem (by simp [ha]), if_pos h]
  · rw [inter_insert_of_notMem h, if_neg h, add_zero]

theorem card_inter_singleton' (S : Finset α) (a : α) :
    (S ∩ {a}).card = if a ∈ S then 1 else 0 := by
  have := card_inter_insert (S := S) (T := ∅) (a := a) (notMem_empty a)
  simpa using this

theorem eq_pair_iff {S : Finset α} {x y : α} (hxy : x ≠ y) :
    S = {x, y} ↔ S.card = 2 ∧ x ∈ S ∧ y ∈ S := by
  constructor
  · rintro rfl
    exact ⟨card_pair hxy, by simp, by simp⟩
  · rintro ⟨h2, hx, hy⟩
    symm
    apply eq_of_subset_of_card_le
    · intro w hw
      rw [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hx
      · exact hy
    · rw [h2, card_pair hxy]

omit [DecidableEq α] in
theorem Rule.centres_card_le (r : Rule α) : r.centres.card ≤ r.kind.nC := by
  cases r <;> simp [Rule.centres, Rule.kind, RuleKind.nC]

theorem Rule.leaves_card_le (r : Rule α) : r.leaves.card ≤ r.kind.nL := by
  cases r with
  | rank4 => simp [Rule.leaves, Rule.kind, RuleKind.nL]
  | triple x y z => exact (card_le_three).trans (by simp [Rule.kind, RuleKind.nL])
  | pair x y => exact (card_le_two).trans (by simp [Rule.kind, RuleKind.nL])
  | fork c x y => exact (card_le_two).trans (by simp [Rule.kind, RuleKind.nL])
  | triangle x y z => exact (card_le_three).trans (by simp [Rule.kind, RuleKind.nL])
  | star c x y z => exact (card_le_three).trans (by simp [Rule.kind, RuleKind.nL])

theorem Rule.disjoint_centres_leaves {r : Rule α} (hr : r.Distinct) :
    Disjoint r.centres r.leaves := by
  cases r with
  | fork c x y =>
    obtain ⟨h1, h2, -⟩ := hr
    simp [Rule.centres, Rule.leaves, h1, h2]
  | star c x y z =>
    obtain ⟨h1, h2, h3, -⟩ := hr
    simp [Rule.centres, Rule.leaves, h1, h2, h3]
  | _ => simp [Rule.centres]

/-- **Part (a).** For distinct designated elements, permission is the certificate's `permits`
applied to the numbers of centres and leaves in `S` and the size of `S`. -/
theorem Rule.permits_iff {r : Rule α} (hr : r.Distinct) (S : Finset α) :
    r.Permits S ↔
      permitsNum r.kind (S ∩ r.centres).card (S ∩ r.leaves).card S.card = true := by
  cases r with
  | rank4 =>
    simp only [Rule.Permits, Rule.kind, permitsNum]
    constructor
    · intro h; rw [if_neg (by omega)]; simpa using h
    · intro h; split_ifs at h; simpa using h
  | triple x y z =>
    obtain ⟨hxy, hxz, hyz⟩ := hr
    have hc : (S ∩ {x, y, z}).card = (if x ∈ S then 1 else 0) + ((if y ∈ S then 1 else 0) +
        (if z ∈ S then 1 else 0)) := by
      rw [card_inter_insert (by simp [hxy, hxz]), card_inter_insert (by simp [hyz]),
        card_inter_singleton']
      ring
    simp only [Rule.Permits, Rule.kind, Rule.leaves, permitsNum, hc]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S <;>
      simp [hx, hy, hz] <;> omega
  | pair x y =>
    have hr : x ≠ y := hr
    have hc : (S ∩ {x, y}).card = (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
      rw [card_inter_insert (by simp [hr]), card_inter_singleton']
      ring
    have hle : (S ∩ {x, y}).card ≤ S.card := card_le_card inter_subset_left
    simp only [Rule.Permits, Rule.kind, Rule.leaves, permitsNum, eq_pair_iff hr]
    simp only [hc] at hle ⊢
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy] at hle ⊢ <;> omega
  | fork c x y =>
    obtain ⟨hcx, hcy, hxy⟩ := hr
    have hc : (S ∩ {x, y}).card = (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
      rw [card_inter_insert (by simp [hxy]), card_inter_singleton']
      ring
    have hc3 : (S ∩ {c, x, y}).card = (if c ∈ S then 1 else 0) + ((if x ∈ S then 1 else 0) +
        (if y ∈ S then 1 else 0)) := by
      rw [card_inter_insert (by simp [hcx, hcy]), hc]
      ring
    have hle : (S ∩ {c, x, y}).card ≤ S.card := card_le_card inter_subset_left
    simp only [Rule.Permits, Rule.kind, Rule.centres, Rule.leaves, permitsNum, eq_pair_iff hcx,
      eq_pair_iff hcy, card_inter_singleton']
    simp only [hc]
    rw [hc3] at hle
    by_cases h0 : c ∈ S <;> by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      simp [h0, hx, hy] at hle ⊢ <;> omega
  | triangle x y z =>
    obtain ⟨hxy, hxz, hyz⟩ := hr
    have hc : (S ∩ {x, y, z}).card = (if x ∈ S then 1 else 0) + ((if y ∈ S then 1 else 0) +
        (if z ∈ S then 1 else 0)) := by
      rw [card_inter_insert (by simp [hxy, hxz]), card_inter_insert (by simp [hyz]),
        card_inter_singleton']
      ring
    have hle : (S ∩ {x, y, z}).card ≤ S.card := card_le_card inter_subset_left
    simp only [Rule.Permits, Rule.kind, Rule.centres, Rule.leaves, permitsNum, inter_empty,
      card_empty, zero_add]
    simp only [hc]
    rw [hc] at hle
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S <;>
      simp [hx, hy, hz] at hle ⊢ <;> omega
  | star c x y z =>
    obtain ⟨hcx, hcy, hcz, hxy, hxz, hyz⟩ := hr
    have hc : (S ∩ {x, y, z}).card = (if x ∈ S then 1 else 0) + ((if y ∈ S then 1 else 0) +
        (if z ∈ S then 1 else 0)) := by
      rw [card_inter_insert (by simp [hxy, hxz]), card_inter_insert (by simp [hyz]),
        card_inter_singleton']
      ring
    simp only [Rule.Permits, Rule.kind, Rule.centres, Rule.leaves, permitsNum,
      card_inter_singleton', hc]
    by_cases h0 : c ∈ S <;> by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      by_cases hz : z ∈ S <;> simp [h0, hx, hy, hz] <;> omega

/-- Permission depends only on (number of centres, number of leaves, size). -/
theorem Rule.permits_congr {r : Rule α} (hr : r.Distinct) {S S' : Finset α}
    (hc : (S ∩ r.centres).card = (S' ∩ r.centres).card)
    (hb : (S ∩ r.leaves).card = (S' ∩ r.leaves).card) (hs : S.card = S'.card) :
    r.Permits S ↔ r.Permits S' := by
  rw [Rule.permits_iff hr, Rule.permits_iff hr, hc, hb, hs]

/-! ### Part (b): the binomial count -/

/-- The indicator `R(u, v, w)` of the paper. -/
def Rind (k : RuleKind) (a b s : ℕ) : ℕ := if permitsNum k a b s then 1 else 0

/-- The triple binomial sum `∑_{u ≤ c} ∑_{v ≤ b} ∑_{i ≤ j} C(c,u) C(b,v) C(j,i) F(u,v,i)`. -/
def S3 (c b j : ℕ) (F : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  ∑ u ∈ range (c + 1), c.choose u * ∑ v ∈ range (b + 1), b.choose v *
    ∑ i ∈ range (j + 1), j.choose i * F u v i

/-- The number of permitted subsets: `c` centres, `b` leaves, `j` ordinary primes available, the
current prime having role `(x, y)`. -/
def cnt (k : RuleKind) (c b j x y : ℕ) : ℕ :=
  S3 c b j (fun u v i => Rind k (u + x) (v + y) (1 + u + v + i))

/-- Pascal's rule inside a binomial sum. -/
theorem sum_choose_succ (n : ℕ) (f : ℕ → ℕ) :
    ∑ u ∈ range (n + 1 + 1), (n + 1).choose u * f u =
      ∑ u ∈ range (n + 1), n.choose u * f u + ∑ u ∈ range (n + 1), n.choose u * f (u + 1) := by
  rw [sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_succ_succ, add_mul, sum_add_distrib, Nat.choose_zero_right]
  rw [sum_range_succ (fun u => n.choose (u + 1) * f (u + 1)), Nat.choose_succ_self, zero_mul,
    add_zero, sum_range_succ' (fun u => n.choose u * f u)]
  simp only [Nat.choose_zero_right]
  ring

theorem S3_succ_j (c b j : ℕ) (F : ℕ → ℕ → ℕ → ℕ) :
    S3 c b (j + 1) F = S3 c b j F + S3 c b j (fun u v i => F u v (i + 1)) := by
  unfold S3
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_add, sum_choose_succ]

theorem S3_succ_b (c b j : ℕ) (F : ℕ → ℕ → ℕ → ℕ) :
    S3 c (b + 1) j F = S3 c b j F + S3 c b j (fun u v i => F u (v + 1) i) := by
  unfold S3
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_add]
  congr 1
  exact sum_choose_succ b (fun v => ∑ i ∈ range (j + 1), j.choose i * F u v i)

theorem S3_succ_c (c b j : ℕ) (F : ℕ → ℕ → ℕ → ℕ) :
    S3 (c + 1) b j F = S3 c b j F + S3 c b j (fun u v i => F (u + 1) v i) := by
  unfold S3
  exact sum_choose_succ c (fun u => ∑ v ∈ range (b + 1), b.choose v *
    ∑ i ∈ range (j + 1), j.choose i * F u v i)

theorem S3_mono {c b j : ℕ} {F G : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ u ≤ c, ∀ v ≤ b, ∀ i ≤ j, F u v i ≤ G u v i) : S3 c b j F ≤ S3 c b j G := by
  unfold S3
  refine sum_le_sum fun u hu => Nat.mul_le_mul_left _ ?_
  refine sum_le_sum fun v hv => Nat.mul_le_mul_left _ ?_
  refine sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  rw [mem_range] at hu hv hi
  exact h u (by omega) v (by omega) i (by omega)

/-- Summing over subsets of a disjoint union. -/
theorem sum_powerset_union {β : Type*} [AddCommMonoid β] {X Y : Finset α} (h : Disjoint X Y)
    (f : Finset α → β) :
    ∑ T ∈ (X ∪ Y).powerset, f T = ∑ U ∈ X.powerset, ∑ V ∈ Y.powerset, f (U ∪ V) := by
  rw [← sum_product' (f := fun U V => f (U ∪ V))]
  symm
  refine sum_nbij' (fun q => q.1 ∪ q.2) (fun T => (T ∩ X, T ∩ Y)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_product, mem_powerset] at hq ⊢
    exact union_subset_union hq.1 hq.2
  · intro T hT
    simp only [mem_product, mem_powerset] at hT ⊢
    exact ⟨inter_subset_right, inter_subset_right⟩
  · intro q hq
    simp only [mem_product, mem_powerset] at hq
    have hd := disjoint_left.mp h
    ext a
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨ha | ha, hx⟩
        · exact ha
        · exact absurd (hq.2 ha) (hd hx)
      · intro ha; exact ⟨Or.inl ha, hq.1 ha⟩
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨ha | ha, hy⟩
        · exact absurd hy (hd (hq.1 ha))
        · exact ha
      · intro ha; exact ⟨Or.inr ha, hq.2 ha⟩
  · intro T hT
    simp only [mem_powerset] at hT
    dsimp only
    rw [← inter_union_distrib_left, inter_eq_left.mpr hT]
  · intro q _
    rfl

theorem inter_eq_of_parts {U V W X : Finset α} (hU : U ⊆ X) (hV : Disjoint V X)
    (hW : Disjoint W X) : X ∩ (U ∪ (V ∪ W)) = U := by
  ext a
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hx, ha | ha | ha⟩
    · exact ha
    · exact absurd hx (disjoint_left.mp hV ha)
    · exact absurd hx (disjoint_left.mp hW ha)
  · intro ha; exact ⟨hU ha, Or.inl ha⟩

/-- **Part (b), the count.** For distinct designated elements, an available set `A` and a current
prime `p ∉ A`, the number of `T ⊆ A` for which `T` together with `p` is permitted is the triple
binomial sum over the available centres, leaves and ordinary primes. -/
theorem Rule.card_permitted {r : Rule α} (hr : r.Distinct) (A : Finset α) {p : α} (hp : p ∉ A)
    [DecidablePred fun T => r.Permits (insert p T)] :
    (A.powerset.filter fun T => r.Permits (insert p T)).card =
      cnt r.kind (A ∩ r.centres).card (A ∩ r.leaves).card (A \ (r.centres ∪ r.leaves)).card
        (if p ∈ r.centres then 1 else 0) (if p ∈ r.leaves then 1 else 0) := by
  set C := r.centres
  set L := r.leaves
  have hCL : Disjoint C L := Rule.disjoint_centres_leaves hr
  set X := A ∩ C
  set Y := A ∩ L
  set Z := A \ (C ∪ L)
  have hA : A = X ∪ (Y ∪ Z) := by
    ext a; simp only [X, Y, Z, mem_union, mem_inter, mem_sdiff]; tauto
  have hYZ : Disjoint Y Z := by
    rw [disjoint_left]; intro a ha hz
    simp only [Y, Z, mem_inter, mem_sdiff, mem_union] at ha hz; tauto
  have hXYZ : Disjoint X (Y ∪ Z) := by
    rw [disjoint_left]; intro a ha hz
    simp only [X, Y, Z, mem_inter, mem_sdiff, mem_union] at ha hz
    rcases hz with hz | hz
    · exact disjoint_left.mp hCL ha.2 hz.2
    · tauto
  rw [card_filter, hA, sum_powerset_union hXYZ]
  simp_rw [sum_powerset_union hYZ]
  -- evaluate each term
  have key : ∀ U ∈ X.powerset, ∀ V ∈ Y.powerset, ∀ W ∈ Z.powerset,
      (if r.Permits (insert p (U ∪ (V ∪ W))) then 1 else 0) =
        Rind r.kind (U.card + if p ∈ C then 1 else 0) (V.card + if p ∈ L then 1 else 0)
          (1 + U.card + V.card + W.card) := by
    intro U hU V hV W hW
    rw [mem_powerset] at hU hV hW
    have hUC : U ⊆ C := hU.trans inter_subset_right
    have hVL : V ⊆ L := hV.trans inter_subset_right
    have hWA : W ⊆ A := hW.trans sdiff_subset
    have hWCL : Disjoint W (C ∪ L) := by
      rw [disjoint_left]; intro a ha; exact (mem_sdiff.mp (hW ha)).2
    have hpT : p ∉ U ∪ (V ∪ W) := by
      intro h
      apply hp
      simp only [mem_union] at h
      rcases h with h | h | h
      · exact (hU h |> mem_inter.mp).1
      · exact (hV h |> mem_inter.mp).1
      · exact hWA h
    have hC : C ∩ (U ∪ (V ∪ W)) = U :=
      inter_eq_of_parts hUC (disjoint_of_subset_left hVL hCL.symm)
        (disjoint_of_subset_right subset_union_left hWCL)
    have hL : L ∩ (V ∪ (U ∪ W)) = V :=
      inter_eq_of_parts hVL (disjoint_of_subset_left hUC hCL)
        (disjoint_of_subset_right subset_union_right hWCL)
    have hUVW : U ∪ (V ∪ W) = V ∪ (U ∪ W) := by
      rw [← union_assoc, union_comm U V, union_assoc]
    have h1 : (insert p (U ∪ (V ∪ W)) ∩ C).card = U.card + if p ∈ C then 1 else 0 := by
      rw [inter_comm, card_inter_insert hpT, hC]
    have h2 : (insert p (U ∪ (V ∪ W)) ∩ L).card = V.card + if p ∈ L then 1 else 0 := by
      rw [inter_comm, card_inter_insert hpT, hUVW, hL]
    have hdUV : Disjoint U (V ∪ W) := disjoint_of_subset_left hU
      (disjoint_of_subset_right (union_subset_union hV hW) hXYZ)
    have hdVW : Disjoint V W := disjoint_of_subset_left hV (disjoint_of_subset_right hW hYZ)
    have h3 : (insert p (U ∪ (V ∪ W))).card = 1 + U.card + V.card + W.card := by
      rw [card_insert_of_notMem hpT, card_union_of_disjoint hdUV, card_union_of_disjoint hdVW]
      ring
    have hP := Rule.permits_iff hr (insert p (U ∪ (V ∪ W)))
    rw [h1, h2, h3] at hP
    unfold Rind
    by_cases h : r.Permits (insert p (U ∪ (V ∪ W)))
    · rw [if_pos h, if_pos (hP.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hP.mpr h'))]
  rw [sum_congr rfl fun U hU => sum_congr rfl fun V hV => sum_congr rfl fun W hW => key U hU V hV W hW]
  unfold cnt S3
  rw [(sum_powerset_apply_card (fun u => ∑ V ∈ Y.powerset, ∑ W ∈ Z.powerset,
    Rind r.kind (u + if p ∈ C then 1 else 0) (V.card + if p ∈ L then 1 else 0)
      (1 + u + V.card + W.card)) (x := X))]
  refine sum_congr rfl fun u _ => ?_
  rw [smul_eq_mul]
  congr 1
  rw [(sum_powerset_apply_card (fun v => ∑ W ∈ Z.powerset,
    Rind r.kind (u + if p ∈ C then 1 else 0) (v + if p ∈ L then 1 else 0)
      (1 + u + v + W.card)) (x := Y))]
  refine sum_congr rfl fun v _ => ?_
  rw [smul_eq_mul]
  congr 1
  rw [(sum_powerset_apply_card (fun i =>
    Rind r.kind (u + if p ∈ C then 1 else 0) (v + if p ∈ L then 1 else 0)
      (1 + u + v + i)) (x := Z))]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]

/-- The certificate's `number` is the base count plus three times `cnt` (at most one centre). -/
theorem numberNat_eq (k : RuleKind) (ac ab xc xb j : ℕ) (hac : ac ≤ 1) :
    numberNat k ac ab xc xb j = 2 ^ (j + ac + ab) + 3 * cnt k ac ab j xc xb := by
  unfold numberNat cnt S3
  congr 2
  refine sum_congr rfl fun u hu => ?_
  have hu1 : ac.choose u = 1 := by
    rw [mem_range] at hu
    rcases Nat.lt_or_ge u 1 with h | h
    · rw [show u = 0 by omega, Nat.choose_zero_right]
    · rw [show u = ac by omega, Nat.choose_self]
  rw [hu1, one_mul]
  refine sum_congr rfl fun v _ => ?_
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold Rind
  by_cases h : permitsNum k (u + xc) (v + xb) (1 + u + v + i) = true <;> simp [h]

omit [DecidableEq α] in
theorem Rule.nC_le_one (r : Rule α) : r.kind.nC ≤ 1 := by
  cases r <;> simp [Rule.kind, RuleKind.nC]

/-- **Part (b), the list count.** `number` equals `2^|A|` plus three times the number of permitted
subsets, with the certificate's arguments read off from the available set and the current role. -/
theorem Rule.number_eq_card {r : Rule α} (hr : r.Distinct) (A : Finset α) {p : α} (hp : p ∉ A)
    [DecidablePred fun T => r.Permits (insert p T)] :
    numberNat r.kind (A ∩ r.centres).card (A ∩ r.leaves).card
        (if p ∈ r.centres then 1 else 0) (if p ∈ r.leaves then 1 else 0)
        (A \ (r.centres ∪ r.leaves)).card =
      2 ^ A.card + 3 * (A.powerset.filter fun T => r.Permits (insert p T)).card := by
  have hc : (A ∩ r.centres).card ≤ 1 :=
    (card_le_card inter_subset_right).trans ((Rule.centres_card_le r).trans (Rule.nC_le_one r))
  rw [numberNat_eq _ _ _ _ _ _ hc, Rule.card_permitted hr A hp]
  congr 2
  have hCL := Rule.disjoint_centres_leaves hr
  have hA : A = (A \ (r.centres ∪ r.leaves)) ∪ ((A ∩ r.centres) ∪ (A ∩ r.leaves)) := by
    ext a; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have h1 : Disjoint (A ∩ r.centres) (A ∩ r.leaves) :=
    disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hCL)
  have h2 : Disjoint (A \ (r.centres ∪ r.leaves)) ((A ∩ r.centres) ∪ (A ∩ r.leaves)) := by
    rw [disjoint_left]; intro a ha hb
    simp only [mem_sdiff, mem_union, mem_inter] at ha hb; tauto
  conv_rhs => rw [hA, card_union_of_disjoint h2, card_union_of_disjoint h1]
  ring

/-- **The list count.** The base list (all `2^|A|` subsets) together with up to three extra lists of
permitted supports has at most `number(...)` members. Empty families cover fewer extra lists. -/
theorem Rule.list_count_le {r : Rule α} (hr : r.Distinct) (A : Finset α) {p : α} (hp : p ∉ A)
    (F : Fin 3 → Finset (Finset α))
    (hF : ∀ i, ∀ T ∈ F i, T ⊆ A ∧ r.Permits (insert p T)) :
    2 ^ A.card + ∑ i, (F i).card ≤
      numberNat r.kind (A ∩ r.centres).card (A ∩ r.leaves).card
        (if p ∈ r.centres then 1 else 0) (if p ∈ r.leaves then 1 else 0)
        (A \ (r.centres ∪ r.leaves)).card := by
  classical
  rw [Rule.number_eq_card hr A hp]
  have hsub : ∀ i, (F i).card ≤ (A.powerset.filter fun T => r.Permits (insert p T)).card := by
    intro i
    refine card_le_card fun T hT => ?_
    obtain ⟨h1, h2⟩ := hF i T hT
    exact mem_filter.mpr ⟨mem_powerset.mpr h1, h2⟩
  have : ∑ i, (F i).card ≤ ∑ _i : Fin 3, (A.powerset.filter fun T => r.Permits (insert p T)).card :=
    sum_le_sum fun i _ => hsub i
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-! ### The role exchange -/

theorem Rind_leaf {k : RuleKind} {a b s : ℕ} (ha : a ≤ k.nC) (hb : b + 1 ≤ k.nL)
    (hs : a + b + 1 ≤ s) : Rind k a b s ≤ Rind k a (b + 1) s := by
  cases k <;> simp only [Rind, permitsNum, RuleKind.nC, RuleKind.nL] at ha hb ⊢ <;>
    split_ifs <;> simp_all

theorem Rind_centre {k : RuleKind} {a b s : ℕ} (ha : a + 1 ≤ k.nC) (hb : b ≤ k.nL) : Rind k a b s ≤ Rind k (a + 1) b s := by
  cases k <;> simp only [Rind, permitsNum, RuleKind.nC, RuleKind.nL] at ha hb ⊢ <;>
    split_ifs <;> simp_all

theorem Rind_leafToCentre {k : RuleKind} {a b s : ℕ} (ha : a + 1 ≤ k.nC) (hb : b + 1 ≤ k.nL) :
    Rind k a (b + 1) s ≤ Rind k (a + 1) b s := by
  cases k <;> simp only [Rind, permitsNum, RuleKind.nC, RuleKind.nL] at ha hb ⊢ <;>
    split_ifs <;> simp_all

theorem cnt_leaf {k : RuleKind} {c b j x y : ℕ} (hxy : x + y ≤ 1) (hc : c + x ≤ k.nC)
    (hb : b + 1 + y ≤ k.nL) : cnt k c b (j + 1) x y ≤ cnt k c (b + 1) j x y := by
  unfold cnt
  rw [S3_succ_j, S3_succ_b]
  refine Nat.add_le_add_left (S3_mono fun u hu v hv i _ => ?_) _
  have := Rind_leaf (k := k) (a := u + x) (b := v + y) (s := 1 + u + v + (i + 1)) (by omega)
    (by omega) (by omega)
  rw [show v + 1 + y = v + y + 1 by omega, show 1 + u + (v + 1) + i = 1 + u + v + (i + 1) by omega]
  exact this

theorem cnt_centre {k : RuleKind} {c b j x y : ℕ} (hc : c + 1 + x ≤ k.nC)
    (hb : b + y ≤ k.nL) : cnt k c b (j + 1) x y ≤ cnt k (c + 1) b j x y := by
  unfold cnt
  rw [S3_succ_j, S3_succ_c]
  refine Nat.add_le_add_left (S3_mono fun u hu v hv i _ => ?_) _
  have := Rind_centre (k := k) (a := u + x) (b := v + y) (s := 1 + u + v + (i + 1)) (by omega)
    (by omega)
  rw [show u + 1 + x = u + x + 1 by omega, show 1 + (u + 1) + v + i = 1 + u + v + (i + 1) by omega]
  exact this

theorem cnt_leafToCentre {k : RuleKind} {c b j x y : ℕ} (hc : c + 1 + x ≤ k.nC)
    (hb : b + 1 + y ≤ k.nL) : cnt k c (b + 1) j x y ≤ cnt k (c + 1) b j x y := by
  unfold cnt
  rw [S3_succ_b, S3_succ_c]
  refine Nat.add_le_add_left (S3_mono fun u hu v hv i _ => ?_) _
  have := Rind_leafToCentre (k := k) (a := u + x) (b := v + y) (s := 1 + u + (v + 1) + i)
    (by omega) (by omega)
  rw [show u + 1 + x = u + x + 1 by omega, show v + 1 + y = v + y + 1 by omega,
    show 1 + (u + 1) + v + i = 1 + u + (v + 1) + i by omega]
  exact this

theorem RuleKind.nC_le_one (k : RuleKind) : k.nC ≤ 1 := by
  cases k <;> simp [RuleKind.nC]

/-- **Role exchange, ordinary to leaf.** Turning an ordinary success into a leaf success does not
decrease `number`, as long as the leaves stay within the rule's leaves. -/
theorem number_leaf_ge {k : RuleKind} {ac ab x y j : ℕ} (hxy : x + y ≤ 1) (hc : ac + x ≤ k.nC)
    (hb : ab + 1 + y ≤ k.nL) : numberNat k ac ab x y (j + 1) ≤ numberNat k ac (ab + 1) x y j := by
  have hac : ac ≤ 1 := by have := k.nC_le_one; omega
  rw [numberNat_eq _ _ _ _ _ _ hac, numberNat_eq _ _ _ _ _ _ hac,
    show j + 1 + ac + ab = j + ac + (ab + 1) by omega]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (cnt_leaf hxy hc hb)) _

/-- **Role exchange, ordinary to centre.** -/
theorem number_centre_ge {k : RuleKind} {ac ab x y j : ℕ}
    (hc : ac + 1 + x ≤ k.nC) (hb : ab + y ≤ k.nL) :
    numberNat k ac ab x y (j + 1) ≤ numberNat k (ac + 1) ab x y j := by
  have hac : ac + 1 ≤ 1 := by have := k.nC_le_one; omega
  rw [numberNat_eq _ _ _ _ _ _ (by omega : ac ≤ 1), numberNat_eq _ _ _ _ _ _ hac,
    show j + 1 + ac + ab = j + (ac + 1) + ab by omega]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (cnt_centre hc hb)) _

/-- **Role exchange, leaf to centre.** Replacing a successful leaf by a successful centre does
not decrease `number` (before the pair subtraction `4c` of the capped star, which is why the paper
does not use this exchange there). -/
theorem number_leafToCentre_ge {k : RuleKind} {ac ab x y j : ℕ} (hc : ac + 1 + x ≤ k.nC)
    (hb : ab + 1 + y ≤ k.nL) : numberNat k ac (ab + 1) x y j ≤ numberNat k (ac + 1) ab x y j := by
  have hac : ac + 1 ≤ 1 := by have := k.nC_le_one; omega
  rw [numberNat_eq _ _ _ _ _ _ (by omega : ac ≤ 1), numberNat_eq _ _ _ _ _ _ hac,
    show j + ac + (ab + 1) = j + (ac + 1) + ab by omega]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (cnt_leafToCentre hc hb)) _

/-- Sanity checks against the certificate's values of `number`. -/
example : numberNat .star 0 2 1 0 3 = 125 ∧ numberNat .fork 0 1 0 1 2 = 17 ∧
    numberNat .pair 0 1 0 1 2 = 23 := by decide
end NDCS
