/- Adapted from NDCS, Copyright (c) 2026 Yu Hashimoto; see LICENSE-upstream-NDCS.txt. -/
import NDCS.Rules

namespace NDCSGeneral
open Finset NDCS
variable {α : Type*} [DecidableEq α]

/-- Property (H): every support of size at most three meets every support. -/
def ShortIntersecting (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A.card ≤ 3 → (A ∩ B).Nonempty

theorem short_meets {F : Finset (Finset α)} (hF : ShortIntersecting F) {A B : Finset α}
    (hA : A ∈ F) (hB : B ∈ F) {x y : α} (hAxy : A = {x,y}) : x ∈ B ∨ y ∈ B := by
  have hs : A.card ≤ 3 := by rw [hAxy]; exact le_trans (card_insert_le _ _) (by simp)
  obtain ⟨z, hz⟩ := hF A hA B hB hs
  rw [mem_inter, hAxy, mem_insert, mem_singleton] at hz
  rcases hz with ⟨rfl | rfl, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- A singleton forces all members into its star. -/
theorem singleton_star {F : Finset (Finset α)} {p : α} (hF : ShortIntersecting F)
    (hp : {p} ∈ F) {S : Finset α} (hS : S ∈ F) : p ∈ S := by
  obtain ⟨z, hz⟩ := hF {p} hp S hS (by simp)
  rw [mem_inter, mem_singleton] at hz
  rw [← hz.1]
  exact hz.2

/-- The earlier six-rule classification depends only on short supports meeting all others.
    Proof adapted from the pinned NDCS.Rules.classify, with every intersection justified by (H). -/
theorem classify_short (F : Finset (Finset α)) (hF : ShortIntersecting F) (h2 : ∀ S ∈ F, 2 ≤ S.card) :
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
        obtain ⟨w, hw⟩ := hF _ hTF S hS (by simp [card_insert_of_notMem, hxy, hxz, hyz])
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
      · exact Or.inr ⟨hnotP S hS hSP, short_meets hF hAF hS hAxy⟩
  · -- at least two pairs
    obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < P.card)
    obtain ⟨hAF, hA2⟩ := hPF A hA
    obtain ⟨hBF, hB2⟩ := hPF B hB
    obtain ⟨c, x, y, hxy, hcx, hcy, hAeq, hBeq⟩ := two_pairs hA2 hB2 hAB (hF A hAF B hBF (by omega))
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
          · exact (short_meets hF hAF hS hAeq).resolve_left hcS
          · exact (short_meets hF hBF hS hBeq).resolve_left hcS
          · exact (short_meets hF hCF hS hCz).resolve_left hcS
      · -- a triangle
        have hxC : x ∈ C := (short_meets hF hAF hCF hAeq).resolve_left hcC
        have hyC : y ∈ C := (short_meets hF hBF hCF hBeq).resolve_left hcC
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
        have h1 := short_meets hF hAF hS hAeq
        have h2' := short_meets hF hBF hS hBeq
        have h3 := short_meets hF hCF hS hCxy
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
        have h1 := short_meets hF hAF hS hAeq
        have h2' := short_meets hF hBF hS hBeq
        tauto


end NDCSGeneral
