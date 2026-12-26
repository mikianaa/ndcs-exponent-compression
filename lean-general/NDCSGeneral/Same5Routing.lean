import NDCSGeneral.Centre5FourArithmetic
namespace NDCSGeneral
open NDCS Finset
theorem noA_singleton5_nonternary_one (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ)
    (hA : ∀ d∈slice D b v, red 3 (half d)=5 → ¬ InA D d) :
    ((residualIndices D b v 5).filter (fun d => ¬3∣half d)).card≤1 := by
  apply card_le_one.mpr
  intro d hd e he
  obtain ⟨hdres,hd3⟩ := mem_filter.mp hd
  obtain ⟨heres,he3⟩ := mem_filter.mp he
  obtain ⟨hdsl,hdm⟩ := mem_filter.mp hdres
  obtain ⟨hesl,hem⟩ := mem_filter.mp heres
  have hb (l : ℕ) (hl : l∈slice D b v) (h3 : ¬3∣half l) (hm : red 3 (half l)=5) : InBase D l := by
    rcases slice_lists D b v l hl with h | h | h | h
    · exact h
    · exact (hA l hl hm h).elim
    · exact (h3 h.1).elim
    · exact (h3 h.1).elim
  by_contra hne
  exact weak_list_injective D b v (fun _ _ _ _ hn hh => half_two_copies hn hh)
    d hdsl e hesl hne (Or.inl ⟨hb d hdsl hd3 hdm,hb e hesl he3 hem⟩) (hdm.trans hem.symm)

/-- No singleton 5 in A, but singleton 5 in B/C in both available slices:
    three core digits survive in a chosen slice and all extras contain 5.
    The bare-core G(3,4) certificate rules it out. -/
theorem same5_noA_singleton_weak_case_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v w : ℤ)
    (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (hvw : ¬v ≡ w [ZMOD 3])
    (havail : ∀ d∈D.erase 2, half d=3 → ¬ b d ≡ v [ZMOD 3])
    (hA : ∀ d∈slice D b v, red 3 (half d)=5 → ¬InA D d)
    (hv : ∃ d∈slice D b v, (InB D b v d ∨ InC D b v d) ∧ red 3 (half d)=5)
    (hw : ∃ d∈slice D b w, (InB D b w d ∨ InC D b w d) ∧ red 3 (half d)=5) :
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
  obtain ⟨br,_,hbr,hc⟩ := fibre_geometry (D.erase 2) half b hpar 3 Nat.prime_three v
  have hcov' : CoversFam (slice D b v) (fun d => red 3 (half d)) br := by simpa [slice] using hc
  have ht (u : ℤ) (h : ∃ d∈slice D b u, (InB D b u d ∨ InC D b u d) ∧ red 3 (half d)=5) :
      (ternaryIndices D b u 5).Nonempty := by
    obtain ⟨d,hd,he,hm⟩ := h
    refine ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hm⟩,?_⟩⟩
    rcases he with h | h <;> exact h.1
  have htv := ht v hv
  have htw := ht w hw
  have h30 := two_ternary_centres_force_even D b v w 5 hvw htv htw
  have h30E : 30∈D.erase 2 := mem_erase.mpr ⟨by decide,h30⟩
  have hne1 := slice_one_lt D b v h4 hgt havail
  have hcop := slice_coprime_six D b v h4 h9 hgt
  have hdmem (d : ℕ) (hd : d∈slice D b v) : d∈D.erase 2 := by
    simp only [slice,mem_filter] at hd
    exact hd.1
  have hthroughA : ∀ d∈slice D b v, InA D d → 5∣red 3 (half d) := by
    intro d hd ha
    have hr : rankAboveFive (half 30)≤3 := by
      have hh : half 30=15 := by decide
      rw [hh]
      unfold rankAboveFive
      rw [show (15:ℕ)=3*5 by decide, Nat.primeFactors_mul (by decide : (3:ℕ)≠0) (by decide : (5:ℕ)≠0), Nat.prime_three.primeFactors,Nat.prime_five.primeFactors]
      decide
    have hg := weak_cross_doubled hgt hW h2 h4 h30E (hdmem d hd)
      (by decide) ha.2.1 (by decide) ha.1 ((min_le_left _ _).trans hr)
    have hh : red 3 (half 30)=5 := by decide
    rw [hh] at hg
    rcases Nat.coprime_or_dvd_of_prime Nat.prime_five (red 3 (half d)) with h | h
    · rw [Nat.Coprime] at h; omega
    · exact h
  obtain ⟨hSA,hSBC⟩ := weak_slice_support_geometry hgt hW h2 h4 hb v hne1
  obtain ⟨e,he,heBC,he7⟩ := hv
  have hBCc : {5} ∈ ((slice D b v).filter (fun d => InB D b v d ∨ InC D b v d)).image
      (fun d => (red 3 (half d)).primeFactors) := by
    refine mem_image.mpr ⟨e,mem_filter.mpr ⟨he,heBC⟩,?_⟩
    rw [he7,Nat.prime_five.primeFactors]
  have hstar : ∀ d∈slice D b v, (InA D d ∨ InB D b v d ∨ InC D b v d) →
      5∈(red 3 (half d)).primeFactors := by
    intro d hd hx
    rcases hx with h | h
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_five,hthroughA d hd h,by have := hne1 d hd; omega⟩
    · exact singleton_star hSBC hBCc (mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,h⟩,rfl⟩)
  have hfree : ∀ m, ¬5∣m → (residualIndices D b v m).card≤1 := by
    intro m hm
    exact centre_free_count_one D b v m 5 (fun hp => hm (Nat.mem_primeFactors.mp hp).2.1)
      (fun _ _ _ _ hne hh => half_two_copies hne hh) hstar
  have hsing : (residualIndices D b v 5).card≤2 := by
    have hn := noA_singleton5_nonternary_one D b v hA
    have hter := (ternary_indices_single_each D b v w 5 hvw htv htw).1
    have hsum := card_filter_add_card_filter_not (s:=residualIndices D b v 5) (fun d => 3∣half d)
    change ((residualIndices D b v 5).filter (fun d => 3∣half d)).card=1 at hter
    omega
  have hcount (z : ℕ) : (residualIndices D b v z).card ≤ (if 5∣z then 4 else 1) := by
    split_ifs with h
    · exact residual_count_le_four D b v z
    · exact hfree z h
  have hbr' : ∀ d∈slice D b v, ∀ t : ℤ, InClass (br d) (red 3 (half d)) t ↔ InClass (b d) (half d) (v+3*t) := by
    simpa [slice] using hbr
  exact centre5_four_scheduled_noncover (slice D b v) (fun d => red 3 (half d)) br hne1
    (fun d hd => residual_squarefree (hsq d (mem_erase.mp (hdmem d hd)).2)) hcop hcount hsing
    (fun l hl e he p q hp hq hpq hml hme => bare5_geometry D a b br v hgt hW hb hbr' hl he hp hq hpq hml hme) hcov'

end NDCSGeneral
