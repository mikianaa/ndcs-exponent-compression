import NDCSGeneral.MixedBCDispatch
namespace NDCSGeneral
open NDCS Finset

def MixedStarMode (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (p : ℕ) (isA : Bool) : Prop :=
  (∀ d∈slice D b v, (if isA then InA D d else InB D b v d) → p∣red 3 (half d)) ∧
  (∀ d∈slice D b v, InC D b v d → p∣red 3 (half d)) ∧
  (∀ d∈slice D b v, (if isA then InB D b v d else InA D d) → ¬(red 3 (half d)).Prime)

def MixedCross (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (isA : Bool) : Prop :=
  ∀ d∈slice D b v, InC D b v d → (red 3 (half d)).primeFactors.card≤3 →
  ∀ e∈slice D b v, (if isA then InB D b v e else InA D e) →
    1<Nat.gcd (red 3 (half d)) (red 3 (half e))

def MixedLargeSliceBranch : Prop :=
  ∀ (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ) (p : ℕ) (isA : Bool),
  p.Prime → 11≤p → (∀ d∈D,1<d) → (∀ d∈D,Squarefree d) →
  WeakLocal D a → 2∈D → ParityKeys D a b → Available3 D b v →
  MixedStarMode D b v p isA → ¬ Covers D a

def MixedSevenSliceBranch : Prop :=
  ∀ (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ) (isA : Bool),
  (∀ d∈D,1<d) → (∀ d∈D,Squarefree d) →
  WeakLocal D a → 2∈D → ParityKeys D a b → Available3 D b v →
  MixedStarMode D b v 7 isA → MixedCross D b v isA →
  (∀ d∈slice D b v, InC D b v d → ¬(red 3 (half d)).Prime) → ¬ Covers D a

theorem APrime_star {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ} {p : ℕ}
    (hp : p.Prime) (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D) (hb : ParityKeys D a b)
    (hv : Available3 D b v) (ha : APrime D b v p) :
    ∀ d∈slice D b v, InA D d → p∣red 3 (half d) := by
  classical
  have h4 : ∀ d∈D,¬4∣d := fun d hd=>not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  obtain ⟨hSA,_⟩ := weak_slice_support_geometry hgt hW h2 h4 hb v (slice_one_lt D b v h4 hgt hv)
  obtain ⟨e,he,heA,hep⟩ := ha
  have hAc : {p} ∈ ((slice D b v).filter (InA D)).image (fun d => (red 3 (half d)).primeFactors) :=
    mem_image.mpr ⟨e,mem_filter.mpr ⟨he,heA⟩,by rw [hep,hp.primeFactors]⟩
  intro d hd hdA
  exact (Nat.mem_primeFactors.mp (singleton_star hSA hAc (mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,hdA⟩,rfl⟩))).2.1

theorem APrime_C_star {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ} {p : ℕ}
    (hp : p.Prime) (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D) (ha : APrime D b v p) :
    ∀ d∈slice D b v, InC D b v d → p∣red 3 (half d) := by
  classical
  have h4 : ∀ d∈D,¬4∣d := fun d hd=>not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  obtain ⟨e,he,heA,hep⟩ := ha
  have hhalf : half e=p := by simpa [red,heA.1] using hep
  have hshort : rankAboveFive (half e)≤3 := by
    rw [hhalf]
    unfold rankAboveFive
    rw [hp.primeFactors]
    exact (card_le_card (filter_subset _ _)).trans (by simp)
  intro d hd hdC
  have hg := weak_cross_doubled hgt hW h2 h4 (mem_filter.mp hd).1 (mem_filter.mp he).1
      hdC.2.1 heA.2.1 hdC.1 heA.1 ((min_le_right _ _).trans hshort)
  rw [hep,Nat.gcd_comm] at hg
  rcases Nat.coprime_or_dvd_of_prime hp (red 3 (half d)) with h|h
  · rw [Nat.Coprime] at h; omega
  · exact h

theorem mixed_cross_geometry
    (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ) (isA : Bool)
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D) (hb : ParityKeys D a b) :
    MixedCross D b v isA := by
  have h4 : ∀ d∈D,¬4∣d := fun d hd=>not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  intro d hd hdC hr e he hK
  have hdE := (mem_filter.mp hd).1
  have heE := (mem_filter.mp he).1
  have hpos := (half_odd_gt d (hgt d (mem_erase.mp hdE).2) (mem_erase.mp hdE).1 (h4 d (mem_erase.mp hdE).2)).2
  have hshort := (rank_le_residual_card _ (by omega : 0<half d)).trans hr
  cases isA
  · exact weak_cross_doubled hgt hW h2 h4 hdE heE hdC.2.1 hK.2.1 hdC.1 hK.1
      ((min_le_left _ _).trans hshort)
  · have hne : d≠e := by
      rintro rfl
      rcases hK.2.2 with h|h
      · exact h hdC.2.1
      · exact h ⟨hdC.2.2.2.1,hdC.2.2.2.2⟩
    exact ternary_short_gcd hgt hW h4 hb hdE heE hne hdC.1 hK.1 hdC.2.2.1 hK.2.1
      ((min_le_left _ _).trans hshort)

theorem mixed_A_dispatch (hlarge : MixedLargeSliceBranch) (hseven : MixedSevenSliceBranch) :
    MixedABranch := by
  intro D a b v p hp hp7 hgt hsq hW h2 h6 hb hv ha hno
  have hm : MixedStarMode D b v p true :=
    ⟨APrime_star hp hgt hsq hW h2 hb hv ha, APrime_C_star hp hgt hsq hW h2 ha,
      fun d hd hB hprime=>hno _ hprime ⟨d,hd,Or.inl hB,rfl⟩⟩
  rcases prime_ge5_cases hp (by omega) with h|h|h
  · omega
  · subst p
    exact hseven D a b v true hgt hsq hW h2 hb hv hm (mixed_cross_geometry D a b v true hgt hsq hW h2 hb)
      (fun d hd hC hprime=>hno _ hprime ⟨d,hd,Or.inr hC,rfl⟩)
  · exact hlarge D a b v p true hp h hgt hsq hW h2 hb hv hm

theorem mixed_large_BC_dispatch (hlarge : MixedLargeSliceBranch) : MixedLargeBC := by
  intro D a b v w p r hp hr hp5 hpr hr11 hgt hsq hW h2 h6 hb hv hw hvw ha hBv hBw
  have hstar := weak_BC_star_of_singleton hr hgt hsq hW h2 hb hw hBw
  have haw : NoAPrime D b w := noAPrime_transfer ha
  exact hlarge D a b w r false hr hr11 hgt hsq hW h2 hb hw
    ⟨fun d hd hB=>hstar d hd (Or.inl hB),fun d hd hC=>hstar d hd (Or.inr hC),
      fun d hd hA hprime=>haw _ hprime ⟨d,hd,hA,rfl⟩⟩

theorem mixed_seven_BC_dispatch (hseven : MixedSevenSliceBranch) : MixedSevenBC := by
  intro D a b v w hgt hsq hW h2 h6 h42 hb hv hw hvw ha hBv hBw
  have hstar := weak_BC_star_of_singleton Nat.prime_seven hgt hsq hW h2 hb hw hBw
  have haw : NoAPrime D b w := noAPrime_transfer ha
  apply hseven D a b w false hgt hsq hW h2 hb hw
    ⟨fun d hd hB=>hstar d hd (Or.inl hB),fun d hd hC=>hstar d hd (Or.inr hC),
      fun d hd hA hprime=>haw _ hprime ⟨d,hd,hA,rfl⟩⟩
    (mixed_cross_geometry D a b w false hgt hsq hW h2 hb)
  intro d hd hC hp
  have hdiv := hstar d hd (Or.inr hC)
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_seven hp).mp hdiv
  have hx : d∈ternaryIndices D b w 7 :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hd,he.symm⟩,hC.1⟩
  have hs := ternary_sources_two hx
  simp only [mem_insert,mem_singleton,show 3*7=21 by decide,show 6*7=42 by decide] at hs
  rcases hs with h|h
  · exact (by rw [h] at hC; exact (by decide : ¬2∣21) hC.2.1)
  · exact h42 (h ▸ (mem_erase.mp (mem_filter.mp hd).1).2)

end NDCSGeneral
