/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

Structural copy-count witnesses for the small-centre routing cases.
-/
import NDCS.AssemblyLemmas
namespace NDCS
namespace InstOne
open Finset Assembly
/-- A tag for each of the four distinct-modulus lists. -/
noncomputable def sliceTag (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (d : ℕ) : ℕ :=
  open Classical in
  if InBase D d then 0 else if InA D d then 1 else if InB D b v d then 2 else 3

theorem sliceTag_cases (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (d : ℕ)
    (hd : d ∈ slice D b v) :
    (sliceTag D b v d = 0 ∧ InBase D d) ∨
    (sliceTag D b v d = 1 ∧ InA D d) ∨
    (sliceTag D b v d = 2 ∧ InB D b v d) ∨
    (sliceTag D b v d = 3 ∧ InC D b v d) := by
  classical
  rcases slice_lists D b v d hd with h | h | h | h
  · exact Or.inl ⟨by simp [sliceTag, h], h⟩
  · have hb : ¬ InBase D d := fun h' => h'.2.elim (fun hd => hd h.2.1) (fun hd => hd h.2.2)
    exact Or.inr (Or.inl ⟨by simp [sliceTag, hb, h], h⟩)
  · have hb : ¬ InBase D d := fun h' => h'.1 h.1
    have ha : ¬ InA D d := fun h' => h'.1 h.1
    exact Or.inr (Or.inr (Or.inl ⟨by simp [sliceTag, hb, ha, h], h⟩))
  · have hb : ¬ InBase D d := fun h' => h'.1 h.1
    have ha : ¬ InA D d := fun h' => h'.1 h.1
    have hB : ¬ InB D b v d := fun h' => h'.2.2.elim (fun he => he h.2.1)
      (fun he => he ⟨h.2.2.2.1, h.2.2.2.2⟩)
    exact Or.inr (Or.inr (Or.inr ⟨by simp [sliceTag, hb, ha, hB], h⟩))

theorem sliceTag_inj {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) :
    ∀ d ∈ slice D b v, ∀ e ∈ slice D b v,
      sliceTag D b v d = sliceTag D b v e → proj d = proj e → d = e := by
  intro d hd e he ht hm
  by_contra hne
  apply ctx.lists.1 d hd e he hne ?_ hm
  rcases sliceTag_cases D b v d hd with ⟨hdt, hb⟩ | ⟨hdt, ha⟩ | ⟨hdt, hB⟩ | ⟨hdt, hC⟩ <;>
    rcases sliceTag_cases D b v e he with ⟨het, hb'⟩ | ⟨het, ha'⟩ | ⟨het, hB'⟩ | ⟨het, hC'⟩ <;>
    try omega
  · exact Or.inl ⟨hb, hb'⟩
  · exact Or.inr (Or.inl ⟨ha, ha'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hB, hB'⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hC, hC'⟩))

theorem sliceTag_base {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ} {p : ℕ}
    (hcen : AllCentred D b v p) :
    ∀ d ∈ slice D b v, ¬ p ∣ proj d → sliceTag D b v d = 0 := by
  intro d hd hnd
  rcases sliceTag_cases D b v d hd with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exact (hnd (hcen d hd (Or.inl h))).elim
  · exact (hnd (hcen d hd (Or.inr (Or.inl h)))).elim
  · exact (hnd (hcen d hd (Or.inr (Or.inr h)))).elim

theorem sliceTag_four (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) :
    ∀ d ∈ slice D b v, sliceTag D b v d ∈ range 4 := by
  intro d hd
  rcases sliceTag_cases D b v d hd with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide

theorem sliceTag_three {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (h6 : 6 ∈ D) :
    ∀ d ∈ slice D b v, sliceTag D b v d ∈ ({0, 2, 3} : Finset ℕ) := by
  intro d hd
  rcases sliceTag_cases D b v d hd with ⟨h, _⟩ | ⟨h, ha⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; decide
  · exact (slice_A_empty_of_six D a ctx.counter.ndcs
      (ctx.counter.mem_of_le5 Nat.prime_two (by decide)) ctx.counter.not4 h6 b v d hd ha).elim
  · rw [h]; decide
  · rw [h]; decide

theorem slice_copy_card {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (p : ℕ) (S : Finset ℕ)
    (hS : ∀ l ∈ slice D b v, sliceTag D b v l ∈ S) :
    ((slice D b v).filter (fun l => proj l = p)).card ≤ S.card := by
  classical
  refine card_le_card_of_injOn (sliceTag D b v) ?_ ?_
  · intro l hl
    exact mem_coe.2 (hS l (mem_filter.1 (mem_coe.1 hl)).1)
  · intro l hl l' hl' ht
    obtain ⟨hI, hn⟩ := mem_filter.1 (mem_coe.1 hl)
    obtain ⟨hI', hn'⟩ := mem_filter.1 (mem_coe.1 hl')
    exact sliceTag_inj ctx l hI l' hI' ht (hn.trans hn'.symm)

/-- Restricting the tag count to the core-only classes allows us to use the sharper
routing information even when all four lists are present. -/
theorem slice_copy_card_restricted {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (p : ℕ) (S : Finset ℕ)
    (hS : ∀ l ∈ slice D b v, proj l = p → sliceTag D b v l ∈ S) :
    ((slice D b v).filter (fun l => proj l = p)).card ≤ S.card := by
  classical
  refine card_le_card_of_injOn (sliceTag D b v) ?_ ?_
  · intro l hl
    obtain ⟨hI, hn⟩ := mem_filter.1 (mem_coe.1 hl)
    exact mem_coe.2 (hS l hI hn)
  · intro l hl l' hl' ht
    obtain ⟨hI, hn⟩ := mem_filter.1 (mem_coe.1 hl)
    obtain ⟨hI', hn'⟩ := mem_filter.1 (mem_coe.1 hl')
    exact sliceTag_inj ctx l hI l' hI' ht (hn.trans hn'.symm)

theorem copies_le_three_noA {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (p : ℕ)
    (hA : ∀ l ∈ slice D b v, InA D l → proj l ≠ p) :
    ((slice D b v).filter (fun l => proj l = p)).card ≤ 3 := by
  have hh := slice_copy_card_restricted ctx p {0, 2, 3} (by
    intro l hl hn
    rcases sliceTag_cases D b v l hl with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; decide
    · exact (hA l hl h hn).elim
    · rw [h]; decide
    · rw [h]; decide)
  exact hh.trans (by decide)

theorem copies_le_three_noC {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (p : ℕ)
    (hC : ∀ l ∈ slice D b v, InC D b v l → proj l ≠ p) :
    ((slice D b v).filter (fun l => proj l = p)).card ≤ 3 := by
  have hh := slice_copy_card_restricted ctx p {0, 1, 2} (by
    intro l hl hn
    rcases sliceTag_cases D b v l hl with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · exact (hC l hl h hn).elim)
  exact hh.trans (by decide)

theorem copies_le_two_noAC {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (p : ℕ)
    (hA : ∀ l ∈ slice D b v, InA D l → proj l ≠ p)
    (hC : ∀ l ∈ slice D b v, InC D b v l → proj l ≠ p) :
    ((slice D b v).filter (fun l => proj l = p)).card ≤ 2 := by
  have hh := slice_copy_card_restricted ctx p {0, 2} (by
    intro l hl hn
    rcases sliceTag_cases D b v l hl with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · rw [h]; decide
    · exact (hA l hl h hn).elim
    · rw [h]; decide
    · exact (hC l hl h hn).elim)
  exact hh.trans (by decide)

/-- A singleton-free list A cannot supply a copy of the centre prime. -/
theorem noA_core_of_nosing {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ} {p : ℕ}
    (hp : p.Prime) (hA : ∀ l ∈ slice D b v, InA D l → ¬ IsSing (proj l)) :
    ∀ l ∈ slice D b v, InA D l → proj l ≠ p := by
  intro l hl ha he
  exact hA l hl ha ⟨p, hp, 1, le_rfl, he.trans (pow_one p).symm⟩

/-- A copy on the other ternary slice rules out a second copy from list C on this slice.
Only the two original moduli with the prescribed parity reductions could supply it. -/
theorem noC_core_of_other_slice {D : Finset ℕ} {a b : ℕ → ℤ} {v w : ℤ}
    (ctx : SliceCtx D a b v) (hvw : ¬ v ≡ w [ZMOD 3])
    (p d' : ℕ) (hB' : InB D b w d') (hn' : proj d' = p) :
    ∀ d ∈ slice D b v, InC D b v d → proj d ≠ p := by
  intro d hd hC hn
  obtain ⟨hhI, hhB, hhn⟩ := ctx.C_to_B hd hC
  have hdD := (mem_erase.1 (mem_erase_of_slice hd)).2
  have hodd := (half_odd_gt d (ctx.counter.gt d hdD)
      (mem_erase.1 (mem_erase_of_slice hd)).1 (ctx.counter.not4 d hdD)).1
  by_cases h2 : 2 ∣ d'
  · have he : d' = d := same_list_inj
      (iff_of_true h2 hC.2.1) (iff_of_true hB'.1 hC.1) (hn'.trans hn.symm)
    subst d'
    exact hvw (hC.2.2.1.symm.trans hB'.2.1)
  · have he : d' = half d := same_list_inj
      (iff_of_false h2 hodd) (iff_of_true hB'.1 hhB.1) (hn'.trans (hhn.trans hn).symm)
    subst d'
    exact hvw (hhB.2.1.symm.trans hB'.2.1)

end InstOne
end NDCS
