/- Three large-centre ternary routes. The actual finite-cover theorem uses
   a new scalar bound instead of the paper's delayed-centre comparison. -/
import NDCSGeneral.LargeCentreArithmetic
import NDCSGeneral.Double5Double7Routing

namespace NDCSGeneral
open NDCS Finset

theorem large_centre_ternary_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ) (p : ℕ) (hp : p.Prime) (hp11 : 11≤p)
    (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d) (hW : WeakLocal D a)
    (h2 : 2∈D)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2, half d=3 → ¬b d≡v [ZMOD 3])
    (hstar : ∀ d∈slice D b v, (InA D d ∨ InB D b v d ∨ InC D b v d) → p∣red 3 (half d)) :
    ¬ Covers D a := by
  classical
  intro hcov
  have h4 : ∀ d∈D, ¬4∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  have h9 : ∀ d∈D, ¬9∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_three (hsq d hd)
  have hpar : CoversFam (D.erase 2) half b := by
    intro t
    obtain ⟨d,hd,hx⟩ := hcov (a 2+1+2*t)
    have hne : d≠2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := (Int.modEq_iff_dvd).1 hx
      omega
    exact ⟨d,mem_erase.mpr ⟨hne,hd⟩,(hb d (mem_erase.mpr ⟨hne,hd⟩) t).2 hx⟩
  obtain ⟨br,_,_,hc⟩ := fibre_geometry (D.erase 2) half b hpar 3 Nat.prime_three v
  have hcov' : CoversFam (slice D b v) (fun d => red 3 (half d)) br := by simpa [slice] using hc
  have hne1 := slice_one_lt D b v h4 hgt havail
  have hcop := slice_coprime_six D b v h4 h9 hgt
  have hdmem (d : ℕ) (hd : d∈slice D b v) : d∈D := by
    simp only [slice,mem_filter,mem_erase] at hd
    exact hd.1.2
  have hcount (m : ℕ) : (residualIndices D b v m).card≤(if p∣m then 4 else 1) := by
    split_ifs with h
    · exact residual_count_le_four D b v m
    · exact centre_free_count_one D b v m p (fun hm => h (Nat.mem_primeFactors.mp hm).2.1)
        (fun _ _ _ _ hn hh => half_two_copies hn hh)
        (fun d hd he => Nat.mem_primeFactors.mpr ⟨hp,hstar d hd he,by have := hne1 d hd; omega⟩)
  exact large_centre_scheduled_noncover (slice D b v) (fun d => red 3 (half d)) br p hp hp11 hne1
    (fun d hd => residual_squarefree (hsq d (hdmem d hd))) hcop hcount hcov'

theorem weak_BC_star_of_singleton {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ} {p : ℕ}
    (hp : p.Prime) (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2, half d=3 → ¬b d≡v [ZMOD 3])
    (hBC : ∃ d∈slice D b v, (InB D b v d ∨ InC D b v d) ∧ red 3 (half d)=p) :
    ∀ d∈slice D b v, (InB D b v d ∨ InC D b v d) → p∣red 3 (half d) := by
  classical
  have h4 : ∀ d∈D, ¬4∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  have hne1 := slice_one_lt D b v h4 hgt havail
  obtain ⟨hSA,hSBC⟩ := weak_slice_support_geometry hgt hW h2 h4 hb v hne1
  obtain ⟨e,he,heBC,hep⟩ := hBC
  have hBCc : {p} ∈ ((slice D b v).filter (fun d => InB D b v d ∨ InC D b v d)).image
      (fun d => (red 3 (half d)).primeFactors) :=
    mem_image.mpr ⟨e,mem_filter.mpr ⟨he,heBC⟩,by rw [hep,hp.primeFactors]⟩
  intro d hd h
  exact (Nat.mem_primeFactors.mp (singleton_star hSBC hBCc (mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,h⟩,rfl⟩))).2.1

theorem large_centre_double3_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ) (p : ℕ) (hp : p.Prime) (hp11 : 11≤p)
    (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d) (hW : WeakLocal D a)
    (h2 : 2∈D) (h6 : 6∈D)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2, half d=3 → ¬b d≡v [ZMOD 3])
    (hBC : ∃ d∈slice D b v, (InB D b v d ∨ InC D b v d) ∧ red 3 (half d)=p) :
    ¬ Covers D a := by
  have h4 : ∀ d∈D, ¬4∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  have hthrough := weak_BC_star_of_singleton hp hgt hsq hW h2 hb havail hBC
  apply large_centre_ternary_noncover D a b v p hp hp11 hgt hsq hW h2 hb havail
  intro d hd h
  rcases h with h | h
  · exact (weak_A_empty_of_six hgt hW h2 h4 h6 hd h).elim
  · exact hthrough d hd h

theorem large_centre_same_singletons_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ) (p : ℕ) (hp : p.Prime) (hp11 : 11≤p)
    (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d) (hW : WeakLocal D a)
    (h2 : 2∈D)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2, half d=3 → ¬b d≡v [ZMOD 3])
    (hA : ∃ d∈slice D b v, InA D d ∧ red 3 (half d)=p)
    (hBC : ∃ d∈slice D b v, (InB D b v d ∨ InC D b v d) ∧ red 3 (half d)=p) :
    ¬ Covers D a := by
  classical
  have h4 : ∀ d∈D, ¬4∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  have hne1 := slice_one_lt D b v h4 hgt havail
  obtain ⟨hSA,hSBC⟩ := weak_slice_support_geometry hgt hW h2 h4 hb v hne1
  obtain ⟨e,he,heA,hep⟩ := hA
  have hAc : {p} ∈ ((slice D b v).filter (InA D)).image (fun d => (red 3 (half d)).primeFactors) :=
    mem_image.mpr ⟨e,mem_filter.mpr ⟨he,heA⟩,by rw [hep,hp.primeFactors]⟩
  have hthrough := weak_BC_star_of_singleton hp hgt hsq hW h2 hb havail hBC
  apply large_centre_ternary_noncover D a b v p hp hp11 hgt hsq hW h2 hb havail
  intro d hd h
  rcases h with h | h
  · exact (Nat.mem_primeFactors.mp (singleton_star hSA hAc (mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,h⟩,rfl⟩))).2.1
  · exact hthrough d hd h

theorem two_ternary_centres_force_even (D : Finset ℕ) (b : ℕ → ℤ) (v w : ℤ) (p : ℕ)
    (hvw : ¬v≡w [ZMOD 3]) (hv : (ternaryIndices D b v p).Nonempty)
    (hw : (ternaryIndices D b w p).Nonempty) : 6*p∈D := by
  obtain ⟨d,hd⟩ := hv
  obtain ⟨e,he⟩ := hw
  have hne : d≠e := by
    rintro rfl
    exact (disjoint_left.mp (ternary_indices_disjoint hvw) hd he)
  have hd' := ternary_sources_two hd
  have he' := ternary_sources_two he
  have hD (x : ℕ) (u : ℤ) (hx : x∈ternaryIndices D b u p) : x∈D := by
    have hs := (mem_filter.mp (mem_filter.mp hx).1).1
    simp only [slice,mem_filter,mem_erase] at hs
    exact hs.1.2
  simp only [mem_insert,mem_singleton] at hd' he'
  rcases hd' with hd' | hd' <;> rcases he' with he' | he'
  · exact (hne (hd'.trans he'.symm)).elim
  · rw [← he']; exact hD e w he
  · rw [← hd']; exact hD d v hd
  · rw [← hd']; exact hD d v hd

theorem large_centre_two_ternary_singletons_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v w : ℤ) (p : ℕ) (hp : p.Prime) (hp11 : 11≤p)
    (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d) (hW : WeakLocal D a)
    (h2 : 2∈D)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2, half d=3 → ¬b d≡v [ZMOD 3])
    (hvw : ¬v≡w [ZMOD 3])
    (hv : ∃ d∈slice D b v, (InB D b v d ∨ InC D b v d) ∧ red 3 (half d)=p)
    (hw : ∃ d∈slice D b w, (InB D b w d ∨ InC D b w d) ∧ red 3 (half d)=p) :
    ¬ Covers D a := by
  have ht (u : ℤ) (h : ∃ d∈slice D b u, (InB D b u d ∨ InC D b u d) ∧ red 3 (half d)=p) :
      (ternaryIndices D b u p).Nonempty := by
    obtain ⟨d,hd,he,hm⟩ := h
    refine ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hm⟩,?_⟩⟩
    rcases he with h | h <;> exact h.1
  have he := two_ternary_centres_force_even D b v w p hvw (ht v hv) (ht w hw)
  have he2 : 2∣6*p := ⟨3*p,by ring⟩
  have hhalf : half (6*p)=3*p := by
    unfold half
    rw [if_pos he2,show 6*p=2*(3*p) by ring,Nat.mul_div_cancel_left _ two_pos]
  have he3 : 3∣half (6*p) := by rw [hhalf]; exact dvd_mul_right _ _
  have her : red 3 (half (6*p))=p := by rw [hhalf]; simp [red,Nat.mul_div_cancel_left]
  have hshort : rankAboveFive (half (6*p))≤3 := by
    rw [hhalf]
    unfold rankAboveFive
    rw [Nat.primeFactors_mul (by decide : (3:ℕ)≠0) hp.ne_zero,Nat.prime_three.primeFactors,hp.primeFactors]
    exact (card_le_card (filter_subset _ _)).trans ((card_union_le _ _).trans (by simp))
  have h4 : ∀ d∈D, ¬4∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  have hA := weak_A_through_doubled_core (b:=b) (v:=v) hgt hW h2 h4 p (6*p) hp
    (mem_erase.mpr ⟨by omega,he⟩) he2 he3 her hshort
  have hthrough := weak_BC_star_of_singleton hp hgt hsq hW h2 hb havail hv
  apply large_centre_ternary_noncover D a b v p hp hp11 hgt hsq hW h2 hb havail
  intro d hd h
  rcases h with h | h
  · exact hA d hd h
  · exact hthrough d hd h

end NDCSGeneral
