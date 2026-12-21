/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: intersecting families without singletons

The paper bounds a singleton-free intersecting list by choosing roles once for the whole list:

| Rule | Designated elements | Permitted supports |
| --- | --- | --- |
| rank4 | none | size at least four |
| triple | three leaves | size at least three and meeting the leaves |
| pair | two leaves | the leaf pair, or size at least three meeting the leaves |
| fork | centre and two leaves | a centre–leaf pair, or size at least three containing the centre or both leaves |
| triangle | three leaves | containing at least two leaves |
| star | centre and three leaves | containing the centre or all three leaves |

In all rows supports have size at least two. **Every pairwise intersecting family of sets of size at
least two lies in one of these families** (with distinct designated elements). The proof follows the
paper: with no pair take a triple if one exists; one or two distinct pairs give the pair and fork rules;
three or more pairwise intersecting pairs form a triangle or have a common centre, and then any support
avoiding the centre contains three specified neighbours.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith

namespace NDCS

open Finset

variable {α : Type*} [DecidableEq α]

/-- The six rules, with their designated elements. -/
inductive Rule (α : Type*)
  | rank4
  | triple (x y z : α)
  | pair (x y : α)
  | fork (c x y : α)
  | triangle (x y z : α)
  | star (c x y z : α)

/-- The designated elements of a rule are distinct. -/
def Rule.Distinct : Rule α → Prop
  | .rank4 => True
  | .triple x y z => x ≠ y ∧ x ≠ z ∧ y ≠ z
  | .pair x y => x ≠ y
  | .fork c x y => c ≠ x ∧ c ≠ y ∧ x ≠ y
  | .triangle x y z => x ≠ y ∧ x ≠ z ∧ y ≠ z
  | .star c x y z => c ≠ x ∧ c ≠ y ∧ c ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

/-- The supports permitted by a rule. -/
def Rule.Permits : Rule α → Finset α → Prop
  | .rank4, S => 4 ≤ S.card
  | .triple x y z, S => 3 ≤ S.card ∧ (x ∈ S ∨ y ∈ S ∨ z ∈ S)
  | .pair x y, S => S = {x, y} ∨ (3 ≤ S.card ∧ (x ∈ S ∨ y ∈ S))
  | .fork c x y, S => S = {c, x} ∨ S = {c, y} ∨ (3 ≤ S.card ∧ (c ∈ S ∨ (x ∈ S ∧ y ∈ S)))
  | .triangle x y z, S =>
      2 ≤ S.card ∧ ((x ∈ S ∧ y ∈ S) ∨ (x ∈ S ∧ z ∈ S) ∨ (y ∈ S ∧ z ∈ S))
  | .star c x y z, S => 2 ≤ S.card ∧ (c ∈ S ∨ (x ∈ S ∧ y ∈ S ∧ z ∈ S))

/-- A family is intersecting if any two members meet. -/
def Intersecting (F : Finset (Finset α)) : Prop := ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

theorem meets {F : Finset (Finset α)} (hF : Intersecting F) {A B : Finset α} (hA : A ∈ F)
    (hB : B ∈ F) {x y : α} (hAxy : A = {x, y}) : x ∈ B ∨ y ∈ B := by
  obtain ⟨z, hz⟩ := hF A hA B hB
  rw [mem_inter, hAxy, mem_insert, mem_singleton] at hz
  rcases hz with ⟨rfl | rfl, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- Two different pairs that meet share exactly one element. -/
theorem two_pairs {A B : Finset α} (hA : A.card = 2) (hB : B.card = 2) (hAB : A ≠ B)
    (hmeet : (A ∩ B).Nonempty) : ∃ c x y, x ≠ y ∧ c ≠ x ∧ c ≠ y ∧ A = {c, x} ∧ B = {c, y} := by
  obtain ⟨c, hc⟩ := hmeet
  rw [mem_inter] at hc
  obtain ⟨a1, a2, ha12, rfl⟩ := card_eq_two.mp hA
  obtain ⟨b1, b2, hb12, rfl⟩ := card_eq_two.mp hB
  simp only [mem_insert, mem_singleton] at hc
  -- normalise so that `c` is the first element of both pairs
  have hA' : ∃ x, c ≠ x ∧ ({a1, a2} : Finset α) = {c, x} := by
    rcases hc.1 with rfl | rfl
    · exact ⟨a2, ha12, rfl⟩
    · exact ⟨a1, Ne.symm ha12, pair_comm _ _⟩
  have hB' : ∃ y, c ≠ y ∧ ({b1, b2} : Finset α) = {c, y} := by
    rcases hc.2 with rfl | rfl
    · exact ⟨b2, hb12, rfl⟩
    · exact ⟨b1, Ne.symm hb12, pair_comm _ _⟩
  obtain ⟨x, hcx, hAx⟩ := hA'
  obtain ⟨y, hcy, hBy⟩ := hB'
  refine ⟨c, x, y, ?_, hcx, hcy, hAx, hBy⟩
  rintro rfl
  exact hAB (hAx.trans hBy.symm)

/-- **Classification of singleton-free intersecting families (Section 6).** -/
theorem classify (F : Finset (Finset α)) (hF : Intersecting F) (h2 : ∀ S ∈ F, 2 ≤ S.card) :
    ∃ r : Rule α, r.Distinct ∧ ∀ S ∈ F, r.Permits S := by
  set P := F.filter (fun S => S.card = 2) with hP
  have hPF : ∀ S ∈ P, S ∈ F ∧ S.card = 2 := fun S hS => mem_filter.mp hS
  have hnotP : ∀ S ∈ F, S ∉ P → 3 ≤ S.card := by
    intro S hS hSP
    have : S.card ≠ 2 := fun h => hSP (mem_filter.mpr ⟨hS, h⟩)
    have := h2 S hS
    omega
  rcases Nat.lt_or_ge P.card 2 with hlt | hge
  · rcases Nat.lt_or_ge P.card 1 with h0 | h1
    · -- no pair
      have hP0 : P = ∅ := card_eq_zero.mp (by omega)
      have h3 : ∀ S ∈ F, 3 ≤ S.card := fun S hS => hnotP S hS (by rw [hP0]; exact notMem_empty S)
      by_cases hT : ∃ T ∈ F, T.card = 3
      · obtain ⟨T, hTF, hT3⟩ := hT
        obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT3
        refine ⟨.triple x y z, ⟨hxy, hxz, hyz⟩, fun S hS => ⟨h3 S hS, ?_⟩⟩
        obtain ⟨w, hw⟩ := hF _ hTF S hS
        rw [mem_inter] at hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with ⟨rfl | rfl | rfl, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · push Not at hT
        refine ⟨.rank4, trivial, fun S hS => ?_⟩
        have := h3 S hS
        have := hT S hS
        show 4 ≤ S.card
        omega
    · -- exactly one pair
      obtain ⟨A, hPA⟩ := card_eq_one.mp (by omega : P.card = 1)
      have hA : A ∈ P := by rw [hPA]; exact mem_singleton_self A
      obtain ⟨hAF, hA2⟩ := hPF A hA
      obtain ⟨x, y, hxy, hAxy⟩ := card_eq_two.mp hA2
      refine ⟨.pair x y, hxy, fun S hS => ?_⟩
      by_cases hSP : S ∈ P
      · rw [hPA, mem_singleton] at hSP
        exact Or.inl (hSP.trans hAxy)
      · exact Or.inr ⟨hnotP S hS hSP, meets hF hAF hS hAxy⟩
  · -- at least two pairs
    obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < P.card)
    obtain ⟨hAF, hA2⟩ := hPF A hA
    obtain ⟨hBF, hB2⟩ := hPF B hB
    obtain ⟨c, x, y, hxy, hcx, hcy, hAeq, hBeq⟩ := two_pairs hA2 hB2 hAB (hF A hAF B hBF)
    by_cases hthree : ∃ C ∈ P, C ≠ A ∧ C ≠ B
    · obtain ⟨C, hC, hCA, hCB⟩ := hthree
      obtain ⟨hCF, hC2⟩ := hPF C hC
      by_cases hcC : c ∈ C
      · -- a common centre
        obtain ⟨u, v, huv, hCuv⟩ := card_eq_two.mp hC2
        have hz : ∃ z, z ≠ c ∧ C = {c, z} := by
          rw [hCuv, mem_insert, mem_singleton] at hcC
          rcases hcC with rfl | rfl
          · exact ⟨v, Ne.symm huv, hCuv⟩
          · exact ⟨u, huv, hCuv.trans (pair_comm _ _)⟩
        obtain ⟨z, hzc, hCz⟩ := hz
        have hzx : x ≠ z := by rintro rfl; exact hCA (hCz.trans hAeq.symm)
        have hzy : y ≠ z := by rintro rfl; exact hCB (hCz.trans hBeq.symm)
        refine ⟨.star c x y z, ⟨hcx, hcy, Ne.symm hzc, hxy, hzx, hzy⟩, fun S hS => ⟨h2 S hS, ?_⟩⟩
        by_cases hcS : c ∈ S
        · exact Or.inl hcS
        · right
          refine ⟨?_, ?_, ?_⟩
          · exact (meets hF hAF hS hAeq).resolve_left hcS
          · exact (meets hF hBF hS hBeq).resolve_left hcS
          · exact (meets hF hCF hS hCz).resolve_left hcS
      · -- a triangle
        have hxC : x ∈ C := (meets hF hAF hCF hAeq).resolve_left hcC
        have hyC : y ∈ C := (meets hF hBF hCF hBeq).resolve_left hcC
        have hCxy : C = {x, y} := by
          symm
          apply eq_of_subset_of_card_le
          · intro w hw
            rw [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact hxC
            · exact hyC
          · rw [hC2, card_pair hxy]
        refine ⟨.triangle c x y, ⟨hcx, hcy, hxy⟩, fun S hS => ⟨h2 S hS, ?_⟩⟩
        have h1 := meets hF hAF hS hAeq
        have h2' := meets hF hBF hS hBeq
        have h3 := meets hF hCF hS hCxy
        tauto
    · -- exactly two pairs: a fork
      push Not at hthree
      refine ⟨.fork c x y, ⟨hcx, hcy, hxy⟩, fun S hS => ?_⟩
      by_cases hSP : S ∈ P
      · by_cases hSA : S = A
        · exact Or.inl (hSA.trans hAeq)
        · exact Or.inr (Or.inl ((hthree S hSP hSA).trans hBeq))
      · right; right
        refine ⟨hnotP S hS hSP, ?_⟩
        have h1 := meets hF hAF hS hAeq
        have h2' := meets hF hBF hS hBeq
        tauto

end NDCS
