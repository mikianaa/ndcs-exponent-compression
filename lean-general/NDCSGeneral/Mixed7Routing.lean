import NDCSGeneral.Mixed7Arithmetic
import NDCSGeneral.MixedSevenPairs
import NDCSGeneral.RectangleSaturated
namespace NDCSGeneral
open NDCS Finset
set_option maxHeartbeats 0

def mixedTag (isA : Bool) (t : ℕ) : ℕ :=
  if isA then t else if t=1 then 2 else if t=2 then 1 else t

theorem mixedTag_invol (isA : Bool) (t : ℕ) : mixedTag isA (mixedTag isA t)=t := by
  cases isA
  · by_cases h1 : t=1 <;> by_cases h2 : t=2 <;> simp_all [mixedTag]
  · simp [mixedTag]

theorem mixedTag_le (isA : Bool) (t : ℕ) (ht : t≤3) : mixedTag isA t≤3 := by
  unfold mixedTag; split_ifs <;> omega

theorem mixedTag_eq (isA : Bool) (t c : ℕ) : mixedTag isA t=c ↔ t=mixedTag isA c := by
  constructor
  · intro h; rw [←h,mixedTag_invol]
  · intro h; rw [h,mixedTag_invol]

theorem mixed_seven_case_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ) (isA : Bool)
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d) (hW : WeakLocal D a) (h2 : 2∈D)
    (hb : ParityKeys D a b) (havail : Available3 D b v)
    (hm : MixedStarMode D b v 7 isA) (hcross : MixedCross D b v isA)
    (hCnon : ∀ d∈slice D b v,InC D b v d → ¬(red 3 (half d)).Prime) :
    ¬ Covers D a := by
  classical
  intro hcov
  have h4 : ∀ d∈D,¬4∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  have h9 : ∀ d∈D,¬9∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_three (hsq d hd)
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
  obtain ⟨hSA,hSBC⟩ := weak_slice_support_geometry hgt hW h2 h4 hb v hne1
  let tag := sliceTag D b v
  have htags : ∀ c,Set.InjOn (fun d => red 3 (half d)) ((slice D b v).filter fun d => tag d=c) := by
    intro c d hd e he hh
    have hd' := mem_filter.mp hd
    have he' := mem_filter.mp he
    have hdl : d∈slice D b v := hd'.1
    have hel : e∈slice D b v := he'.1
    have hdc : tag d=c := hd'.2
    have hec : tag e=c := he'.2
    by_contra hne
    apply weak_list_injective D b v (fun _ _ _ _ hne hh => half_two_copies hne hh)
      d hdl e hel hne _ hh
    have hc : c≤3 := hdc ▸ sliceTag_le D b v d
    rcases (show c=0 ∨ c=1 ∨ c=2 ∨ c=3 by omega) with rfl|rfl|rfl|rfl
    · exact Or.inl ⟨(sliceTag_cases hdl).1.mp hdc,(sliceTag_cases hel).1.mp hec⟩
    · exact Or.inr (Or.inl ⟨(sliceTag_cases hdl).2.1.mp hdc,(sliceTag_cases hel).2.1.mp hec⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(sliceTag_cases hdl).2.2.1.mp hdc,(sliceTag_cases hel).2.2.1.mp hec⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(sliceTag_cases hdl).2.2.2.mp hdc,(sliceTag_cases hel).2.2.2.mp hec⟩))
  have hH : ∀ c,1≤c  →  c≤3  →  ShortIntersecting
      (((slice D b v).filter fun d => tag d=c).image fun d => (red 3 (half d)).primeFactors) := by
    intro c hc1 hc3
    rcases (show c=1 ∨ c=2 ∨ c=3 by omega) with rfl|rfl|rfl
    · apply shortIntersecting_mono hSA
      intro S hS
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hS
      obtain ⟨hd,ht⟩ := mem_filter.mp hd
      exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,(sliceTag_cases hd).2.1.mp ht⟩,rfl⟩
    · apply shortIntersecting_mono hSBC
      intro S hS
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hS
      obtain ⟨hd,ht⟩ := mem_filter.mp hd
      exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,Or.inl ((sliceTag_cases hd).2.2.1.mp ht)⟩,rfl⟩
    · apply shortIntersecting_mono hSBC
      intro S hS
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hS
      obtain ⟨hd,ht⟩ := mem_filter.mp hd
      exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,Or.inr ((sliceTag_cases hd).2.2.2.mp ht)⟩,rfl⟩
  let mtag := fun d => mixedTag isA (tag d)
  have hmtag (c : ℕ) : (slice D b v).filter (fun d => mtag d=c) =
      (slice D b v).filter (fun d => tag d=mixedTag isA c) := by
    ext d
    simp only [mem_filter,mtag,mixedTag_eq]
  have hinj' : ∀ c,Set.InjOn (fun d => red 3 (half d)) ((slice D b v).filter fun d => mtag d=c) := by
    intro c; rw [hmtag]; exact htags _
  have hH' : ShortIntersecting (((slice D b v).filter fun d => mtag d=2).image fun d => (red 3 (half d)).primeFactors) := by
    rw [hmtag]
    apply hH
    · cases isA <;> decide
    · cases isA <;> decide
  have hmodeK (d : ℕ) (hd : d∈slice D b v) (ht : mtag d=2) :
      if isA then InB D b v d else InA D d := by
    change mixedTag isA (tag d)=2 at ht
    rw [mixedTag_eq] at ht
    cases isA
    · exact (sliceTag_cases hd).2.1.mp ht
    · exact (sliceTag_cases hd).2.2.1.mp ht
  have hmodeStar (d : ℕ) (hd : d∈slice D b v) (ht : mtag d=1) :
      if isA then InA D d else InB D b v d := by
    change mixedTag isA (tag d)=1 at ht
    rw [mixedTag_eq] at ht
    cases isA
    · exact (sliceTag_cases hd).2.2.1.mp ht
    · exact (sliceTag_cases hd).2.1.mp ht
  have hmodeC (d : ℕ) (hd : d∈slice D b v) (ht : mtag d=3) : InC D b v d := by
    change mixedTag isA (tag d)=3 at ht
    rw [mixedTag_eq] at ht
    apply (sliceTag_cases hd).2.2.2.mp
    cases isA <;> exact ht
  have hK' : ∀ d∈slice D b v,mtag d=2 → 2≤(red 3 (half d)).primeFactors.card := by
    intro d hd ht
    exact squarefree_nonprime_support_ge_two (residual_squarefree (hsq d (hdmem d hd))) (hne1 d hd) (hm.2.2 d hd (hmodeK d hd ht))
  have hC' : ∀ d∈slice D b v,mtag d=3 → 2≤(red 3 (half d)).primeFactors.card := by
    intro d hd ht
    exact squarefree_nonprime_support_ge_two (residual_squarefree (hsq d (hdmem d hd))) (hne1 d hd) (hCnon d hd (hmodeC d hd ht))
  have hstar' : ∀ d∈slice D b v,mtag d=1∨mtag d=3 → 7∣red 3 (half d) := by
    intro d hd ht
    rcases ht with h|h
    · exact hm.1 d hd (hmodeStar d hd h)
    · exact hm.2.1 d hd (hmodeC d hd h)
  have hpairs : ∀ p∈bareSeven D b v,p.Prime∧7<p∧p≤(slice D b v).sup (fun d => red 3 (half d)) := by
    intro p hp
    obtain ⟨hpp,hp7,d,hd,_,he⟩ := bareSeven_mem hp
    refine ⟨hpp,hp7,?_⟩
    have hle := le_sup (f:=fun d => red 3 (half d)) hd
    change red 3 (half d)≤_ at hle
    rw [he] at hle
    omega
  have hpair : ∀ d∈slice D b v,mtag d=3 → ∀ p,p.Prime → 7<p → red 3 (half d)=7*p → p∈bareSeven D b v := by
    intro d hd ht p hp hp7 he
    have hred : red 7 (red 3 (half d))=p := by
      rw [he,red,if_pos (dvd_mul_right 7 p),Nat.mul_div_cancel_left _ (by decide : 0<7)]
    apply mem_image.mpr
    refine ⟨d,mem_filter.mpr ⟨hd,hmodeC d hd ht,?_,?_,?_⟩,hred⟩
    · rw [he]; exact dvd_mul_right _ _
    · rw [hred]; exact hp
    · rw [hred]; exact hp7
  have hcross' : ∀ d∈slice D b v,mtag d=2 → ¬7∣red 3 (half d) → ∀ p∈bareSeven D b v,p∣red 3 (half d) := by
    intro d hd ht h7
    exact mixed_seven_exception_contains_pair_primes hcross hd (hmodeK d hd ht) h7
  exact mixed7_arithmetic_noncover (slice D b v) (fun d => red 3 (half d)) br mtag
    (fun d _ => mixedTag_le isA _ (sliceTag_le D b v d)) hne1 (fun d hd => residual_squarefree (hsq d (hdmem d hd)))
    hcop hinj' hH' hK' hC' hstar' (bareSeven D b v) hpairs hpair hcross' hcov'

theorem mixed_seven_verified : MixedSevenSliceBranch := by
  intro D a b v isA hgt hsq hW h2 hb hv hm hcross hC
  exact mixed_seven_case_noncover D a b v isA hgt hsq hW h2 hb hv hm hcross hC

theorem weak_squarefree_verified : WeakSquarefreeNoncoverage :=
  weak_squarefree_of_mixed_seven mixed_seven_verified

end NDCSGeneral
