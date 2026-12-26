import NDCSGeneral.Centre5ThreeArithmetic
namespace NDCSGeneral
open NDCS Finset
theorem double3_centre5_weak_case_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ)
    (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D) (h6 : 6∈D)
    (hb : ∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2, half d=3 → ¬ b d ≡ v [ZMOD 3])
    (hBC : ∃ d∈slice D b v, (InB D b v d ∨ InC D b v d) ∧ red 3 (half d)=5) :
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
  obtain ⟨br,_,hbr,hc⟩ := fibre_geometry (D.erase 2) half b hpar 3 Nat.prime_three v
  have hcov' : CoversFam (slice D b v) (fun d => red 3 (half d)) br := by simpa [slice] using hc
  have hne1 := slice_one_lt D b v h4 hgt havail
  have hcop := slice_coprime_six D b v h4 h9 hgt
  have hA : ∀ d∈slice D b v, ¬ InA D d := fun d hd => weak_A_empty_of_six hgt hW h2 h4 h6 hd
  obtain ⟨hSA,hSBC⟩ := weak_slice_support_geometry hgt hW h2 h4 hb v hne1
  obtain ⟨e,he,heBC,he5⟩ := hBC
  have hBCc : {5} ∈ ((slice D b v).filter (fun d => InB D b v d ∨ InC D b v d)).image
      (fun d => (red 3 (half d)).primeFactors) := by
    refine mem_image.mpr ⟨e,mem_filter.mpr ⟨he,heBC⟩,?_⟩
    rw [he5,Nat.prime_five.primeFactors]
  have hstar : ∀ d ∈ slice D b v, (InA D d ∨ InB D b v d ∨ InC D b v d) →
      5 ∈ (red 3 (half d)).primeFactors := by
    intro d hd hx
    rcases hx with h | h
    · exact (hA d hd h).elim
    · exact singleton_star hSBC hBCc (mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,h⟩,rfl⟩)
  have hfree : ∀ m, ¬5∣m → (residualIndices D b v m).card ≤ 1 := by
    intro m hm
    exact centre_free_count_one D b v m 5 (fun hp => hm (Nat.mem_primeFactors.mp hp).2.1)
      (fun _ _ _ _ hne hh => half_two_copies hne hh) hstar
  have hbr' : ∀ d∈slice D b v, ∀ t : ℤ, InClass (br d) (red 3 (half d)) t ↔ InClass (b d) (half d) (v+3*t) := by
    simpa [slice] using hbr
  apply centre5_three_scheduled_noncover (slice D b v) (fun d => red 3 (half d)) br hne1
    (fun d hd => residual_squarefree (hsq d (mem_erase.mp (mem_filter.mp hd).1).2)) hcop
  · intro z
    split_ifs with h
    · exact residual_count_le_three_of_noA D b v hA z
    · exact hfree z h
  · intro l hl e he p q hp hq hpq hml hme
    exact bare5_geometry D a b br v hgt hW hb hbr' hl he hp hq hpq hml hme
  · exact hcov'

end NDCSGeneral
