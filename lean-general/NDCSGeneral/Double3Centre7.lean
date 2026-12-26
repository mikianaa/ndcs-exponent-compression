/- Second complete routed case: a doubled 3, singleton centre 7.
   Reuse average7 by presenting the same slice twice. At most 3 core
   copies per support gives at most 6 across the duplicated slice. -/
import NDCSGeneral.Average7Routing

namespace NDCSGeneral
open NDCS Finset

theorem residual_nonternary_le_one (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ)
    (hA : ∀ d∈slice D b v, ¬ InA D d) (m : ℕ) :
    ((residualIndices D b v m).filter (fun d => ¬3∣half d)).card ≤ 1 := by
  apply card_le_one.mpr
  intro d hd e he
  obtain ⟨hdres,hd3⟩ := mem_filter.mp hd
  obtain ⟨heres,he3⟩ := mem_filter.mp he
  obtain ⟨hdsl,hdm⟩ := mem_filter.mp hdres
  obtain ⟨hesl,hem⟩ := mem_filter.mp heres
  have hb (l : ℕ) (hl : l∈slice D b v) (h3 : ¬ 3∣half l) : InBase D l := by
    rcases slice_lists D b v l hl with h | h | h | h
    · exact h
    · exact (hA l hl h).elim
    · exact (h3 h.1).elim
    · exact (h3 h.1).elim
  by_contra hne
  exact weak_list_injective D b v (fun _ _ _ _ hn hh => half_two_copies hn hh)
    d hdsl e hesl hne (Or.inl ⟨hb d hdsl hd3,hb e hesl he3⟩) (hdm.trans hem.symm)

theorem residual_count_le_three_of_noA (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ)
    (hA : ∀ d∈slice D b v, ¬ InA D d) (m : ℕ) :
    (residualIndices D b v m).card ≤ 3 := by
  have hnon := residual_nonternary_le_one D b v hA m
  have hter := card_le_card (ternary_sources_two (D:=D) (b:=b) (v:=v) (m:=m))
  have hpair : ({3*m,6*m} : Finset ℕ).card ≤ 2 := by
    simpa only [card_singleton] using card_insert_le (3*m) ({6*m} : Finset ℕ)
  have hsum := card_filter_add_card_filter_not (s:=residualIndices D b v m) (fun d => 3∣half d)
  change ((residualIndices D b v m).filter (fun d => 3∣half d)).card ≤ _ at hter
  omega

theorem single_slice_three_noncover
    (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (br : ℕ → ℤ)
    (hD : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d)
    (hgt : ∀ d∈slice D b v, 1<red 3 (half d))
    (hcop : ∀ d∈slice D b v, ¬2∣red 3 (half d) ∧ ¬3∣red 3 (half d))
    (hthree : ∀ m, (residualIndices D b v m).card ≤ 3)
    (hfree : ∀ m, ¬7∣m → (residualIndices D b v m).card ≤ 1) :
    ¬ CoversFam (slice D b v) (fun d => red 3 (half d)) br := by
  intro hcov
  have he (side : Bool) : (if side then v else v)=v := by split_ifs <;> rfl
  have hf : ∀ side : Bool, (residualIndices D b (if side then v else v) 7).card ≤ 3 := by
    intro s
    simpa [he] using hthree 7
  refine average7_scheduled_bounds_noncover D b v v (fun _ => br) hf
    (fun side m => by rw [he]; exact (hthree m).trans (by decide))
    (fun m => by have := hthree m; omega) hD hsq ?_ ?_ ?_ ?_
  · intro side d hd
    rw [he] at hd
    exact hgt d hd
  · intro side d hd
    rw [he] at hd
    exact hcop d hd
  · intro side m hm
    rw [he]
    exact hfree m hm
  · intro side
    rw [he]
    exact hcov

theorem double3_centre7_weak_case_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ)
    (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D) (h6 : 6∈D)
    (hb : ∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2, half d=3 → ¬ b d ≡ v [ZMOD 3])
    (hBC : ∃ d∈slice D b v, (InB D b v d ∨ InC D b v d) ∧ red 3 (half d)=7) :
    ¬ Covers D a := by
  classical
  intro hcov
  have h4 : ∀ d∈D, ¬ 4∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  have h9 : ∀ d∈D, ¬ 9∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_three (hsq d hd)
  have hpar : CoversFam (D.erase 2) half b := by
    intro t
    obtain ⟨d,hd,hx⟩ := hcov (a 2+1+2*t)
    have hne : d ≠ 2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := (Int.modEq_iff_dvd).1 hx
      omega
    exact ⟨d,mem_erase.mpr ⟨hne,hd⟩,(hb d (mem_erase.mpr ⟨hne,hd⟩) t).2 hx⟩
  obtain ⟨br,_,_,hc⟩ := fibre_geometry (D.erase 2) half b hpar 3 Nat.prime_three v
  have hcov' : CoversFam (slice D b v) (fun d => red 3 (half d)) br := by simpa [slice] using hc
  have hne1 := slice_one_lt D b v h4 hgt havail
  have hcop := slice_coprime_six D b v h4 h9 hgt
  have hA : ∀ d∈slice D b v, ¬ InA D d := fun d hd => weak_A_empty_of_six hgt hW h2 h4 h6 hd
  obtain ⟨hSA,hSBC⟩ := weak_slice_support_geometry hgt hW h2 h4 hb v hne1
  obtain ⟨e,he,heBC,he7⟩ := hBC
  have hBCc : {7} ∈ ((slice D b v).filter (fun d => InB D b v d ∨ InC D b v d)).image
      (fun d => (red 3 (half d)).primeFactors) := by
    refine mem_image.mpr ⟨e,mem_filter.mpr ⟨he,heBC⟩,?_⟩
    rw [he7,Nat.prime_seven.primeFactors]
  have hstar : ∀ d ∈ slice D b v, (InA D d ∨ InB D b v d ∨ InC D b v d) →
      7 ∈ (red 3 (half d)).primeFactors := by
    intro d hd hx
    rcases hx with h | h
    · exact (hA d hd h).elim
    · exact singleton_star hSBC hBCc (mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,h⟩,rfl⟩)
  have hfree : ∀ m, ¬7∣m → (residualIndices D b v m).card ≤ 1 := by
    intro m hm
    exact centre_free_count_one D b v m 7 (fun hp => hm (Nat.mem_primeFactors.mp hp).2.1)
      (fun _ _ _ _ hne hh => half_two_copies hne hh) hstar
  exact single_slice_three_noncover D b v br hgt hsq hne1 hcop
    (residual_count_le_three_of_noA D b v hA) hfree hcov'

end NDCSGeneral
