/- Counting distinct arithmetic source indices in the four ternary lists.
   This is reusable for all two-centre routing cases. -/
import NDCSGeneral.Double3Centre7
import NDCSGeneral.TwoCoreCount

namespace NDCSGeneral
open NDCS Finset

theorem residual_list_card_one (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (m : ℕ)
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ d e, P d → P e →
      (InBase D d ∧ InBase D e) ∨ (InA D d ∧ InA D e) ∨
        (InB D b v d ∧ InB D b v e) ∨ (InC D b v d ∧ InC D b v e)) :
    ((residualIndices D b v m).filter P).card≤1 := by
  apply card_le_one.mpr
  intro d hd e he
  obtain ⟨hdres,hdP⟩ := mem_filter.mp hd
  obtain ⟨heres,heP⟩ := mem_filter.mp he
  obtain ⟨hdsl,hdm⟩ := mem_filter.mp hdres
  obtain ⟨hesl,hem⟩ := mem_filter.mp heres
  by_contra hne
  exact weak_list_injective D b v (fun _ _ _ _ hn hh => half_two_copies hn hh)
    d hdsl e hesl hne (hP d e hdP heP) (hdm.trans hem.symm)

theorem residual_four_lists_count (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (m : ℕ)
    (a₁ b₁ c₁ : ℕ)
    (ha : ∀ d∈slice D b v, red 3 (half d)=m → InA D d → 1≤a₁)
    (hb : ∀ d∈slice D b v, red 3 (half d)=m → InB D b v d → 1≤b₁)
    (hc : ∀ d∈slice D b v, red 3 (half d)=m → InC D b v d → 1≤c₁) :
    (residualIndices D b v m).card≤1+a₁+b₁+c₁ := by
  classical
  let I := residualIndices D b v m
  let L := I.filter (InBase D)
  let A := I.filter (InA D)
  let B := I.filter (InB D b v)
  let C := I.filter (InC D b v)
  have hL : L.card≤1 := residual_list_card_one D b v m _ (fun _ _ hd he => Or.inl ⟨hd,he⟩)
  have hA0 : A.card≤1 := residual_list_card_one D b v m _ (fun _ _ hd he => Or.inr (Or.inl ⟨hd,he⟩))
  have hB0 : B.card≤1 := residual_list_card_one D b v m _ (fun _ _ hd he => Or.inr (Or.inr (Or.inl ⟨hd,he⟩)))
  have hC0 : C.card≤1 := residual_list_card_one D b v m _ (fun _ _ hd he => Or.inr (Or.inr (Or.inr ⟨hd,he⟩)))
  have hA : A.card≤a₁ := by
    by_cases hh : A.Nonempty
    · obtain ⟨d,hd⟩ := hh
      obtain ⟨hdI,hdA⟩ := mem_filter.mp hd
      exact hA0.trans (ha d (mem_filter.mp hdI).1 (mem_filter.mp hdI).2 hdA)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hh]
  have hB : B.card≤b₁ := by
    by_cases hh : B.Nonempty
    · obtain ⟨d,hd⟩ := hh
      obtain ⟨hdI,hdB⟩ := mem_filter.mp hd
      exact hB0.trans (hb d (mem_filter.mp hdI).1 (mem_filter.mp hdI).2 hdB)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hh]
  have hC : C.card≤c₁ := by
    by_cases hh : C.Nonempty
    · obtain ⟨d,hd⟩ := hh
      obtain ⟨hdI,hdC⟩ := mem_filter.mp hd
      exact hC0.trans (hc d (mem_filter.mp hdI).1 (mem_filter.mp hdI).2 hdC)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hh]
  have hsub : I⊆L∪A∪B∪C := by
    intro d hd
    rcases slice_lists D b v d (mem_filter.mp hd).1 with h | h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hd,h⟩)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hd,h⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hd,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hd,h⟩)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h' := card_union_le (L∪A) B
  have h'' := card_union_le L A
  change I.card≤1+a₁+b₁+c₁
  omega

theorem two_stars_count (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (p r : ℕ)
    (hA : ∀ d∈slice D b v, InA D d → r∣red 3 (half d))
    (hB : ∀ d∈slice D b v, InB D b v d → p∣red 3 (half d))
    (hC : ∀ d∈slice D b v, InC D b v d → p∣red 3 (half d) ∧ r∣red 3 (half d))
    (m : ℕ) :
    (residualIndices D b v m).card≤typeWeight 2 2 4 (decide (p∣m),decide (r∣m)) := by
  have h := residual_four_lists_count D b v m
    (if r∣m then 1 else 0) (if p∣m then 1 else 0) (if p∣m ∧ r∣m then 1 else 0)
    (fun d hd hm ha => by rw [if_pos (hm ▸ hA d hd ha)])
    (fun d hd hm hb => by rw [if_pos (hm ▸ hB d hd hb)])
    (fun d hd hm hc => by rw [if_pos (hm ▸ hC d hd hc)])
  by_cases hp : p∣m <;> by_cases hr : r∣m <;> simpa [typeWeight,hp,hr] using h

end NDCSGeneral
