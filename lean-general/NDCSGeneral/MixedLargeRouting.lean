import NDCSGeneral.ExtraArithmetic
import NDCSGeneral.MixedGeometry
namespace NDCSGeneral
open NDCS Finset
theorem mixed_large_case_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ)
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d) (hW : WeakLocal D a) (h2 : 2∈D)
    (hb : ∀ d∈D.erase 2,∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2,half d=3 → ¬b d ≡ v [ZMOD 3])
    (p : ℕ) (hp : p.Prime) (hp11 : 11≤p) (isA : Bool)
    (hm : MixedStarMode D b v p isA) (hnum : RuleBound)
    (hmarked : ∀ hi : ℕ, 33554432 ≤ hi → ∀ idx : ℕ, 2 ≤ idx → idx < (ruleSchedule hi).length →
      (∑ k∈range (ruleSchedule hi).length,extraCharge (ruleSchedule hi) (.marked idx) k)<1) :
    ¬ Covers D a := by
  classical
  intro hcov
  have h4 : ∀ d∈D,¬4∣d := fun d hd=>not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  have h9 : ∀ d∈D,¬9∣d := fun d hd=>not_sq_dvd_of_squarefree Nat.prime_three (hsq d hd)
  have hpar : CoversFam (D.erase 2) half b := by
    intro t
    obtain ⟨d,hd,hx⟩ := hcov (a 2+1+2*t)
    have hne : d≠2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := (Int.modEq_iff_dvd).1 hx
      omega
    exact ⟨d,mem_erase.mpr ⟨hne,hd⟩,(hb d (mem_erase.mpr ⟨hne,hd⟩) t).2 hx⟩
  obtain ⟨br,_,_,hc⟩ := fibre_geometry (D.erase 2) half b hpar 3 Nat.prime_three v
  have hcov' : CoversFam (slice D b v) (fun d=>red 3 (half d)) br := by simpa [slice] using hc
  have hne1 := slice_one_lt D b v h4 hgt havail
  have hcop := slice_coprime_six D b v h4 h9 hgt
  have hdmem (d : ℕ) (hd : d∈slice D b v) : d∈D := by
    simp only [slice,mem_filter,mem_erase] at hd
    exact hd.1.2
  obtain ⟨hSA,hSBC⟩ := weak_slice_support_geometry hgt hW h2 h4 hb v hne1
  let tag := sliceTag D b v
  have htags : ∀ c,Set.InjOn (fun d=>red 3 (half d)) ((slice D b v).filter fun d=>tag d=c) := by
    intro c d hd e he hh
    have hd' := mem_filter.mp hd
    have he' := mem_filter.mp he
    have hdl : d∈slice D b v := hd'.1
    have hel : e∈slice D b v := he'.1
    have hdc : tag d=c := hd'.2
    have hec : tag e=c := he'.2
    by_contra hne
    apply weak_list_injective D b v (fun _ _ _ _ hne hh=>half_two_copies hne hh)
      d hdl e hel hne _ hh
    have hc : c≤3 := hdc ▸ sliceTag_le D b v d
    rcases (show c=0 ∨ c=1 ∨ c=2 ∨ c=3 by omega) with rfl|rfl|rfl|rfl
    · exact Or.inl ⟨(sliceTag_cases hdl).1.mp hdc,(sliceTag_cases hel).1.mp hec⟩
    · exact Or.inr (Or.inl ⟨(sliceTag_cases hdl).2.1.mp hdc,(sliceTag_cases hel).2.1.mp hec⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(sliceTag_cases hdl).2.2.1.mp hdc,(sliceTag_cases hel).2.2.1.mp hec⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(sliceTag_cases hdl).2.2.2.mp hdc,(sliceTag_cases hel).2.2.2.mp hec⟩))
  have hH : ∀ c,1≤c → c≤3 → ShortIntersecting
      (((slice D b v).filter fun d=>tag d=c).image fun d=>(red 3 (half d)).primeFactors) := by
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
  let other : ℕ := if isA then 2 else 1
  have hother1 : 1≤other := by cases isA <;> decide
  have hother3 : other≤3 := by cases isA <;> decide
  have h2' : ∀ d∈slice D b v,tag d=other → 2≤(red 3 (half d)).primeFactors.card := by
    intro d hd ht
    apply squarefree_nonprime_support_ge_two (residual_squarefree (hsq d (hdmem d hd))) (hne1 d hd)
    apply hm.2.2 d hd
    cases isA
    · exact (sliceTag_cases hd).2.1.mp ht
    · exact (sliceTag_cases hd).2.2.1.mp ht
  have hstar : ∀ d∈slice D b v,tag d≠0 → tag d≠other → p∣red 3 (half d) := by
    intro d hd h0 ho
    rcases slice_lists D b v d hd with h|h|h|h
    · exact (h0 ((sliceTag_cases hd).1.mpr h)).elim
    · cases isA
      · exact (ho ((sliceTag_cases hd).2.1.mpr h)).elim
      · exact hm.1 d hd h
    · cases isA
      · exact hm.1 d hd h
      · exact (ho ((sliceTag_cases hd).2.2.1.mpr h)).elim
    · exact hm.2.1 d hd h
  exact extra_arithmetic_noncover (slice D b v) (fun d=>red 3 (half d)) br tag
    (fun d _=>sliceTag_le D b v d) hne1 (fun d hd=>residual_squarefree (hsq d (hdmem d hd)))
    hcop htags p hp hp11 other (hH other hother1 hother3) h2' hstar hnum hmarked hcov'

theorem mixed_large_of_numeric (hnum : RuleBound)
    (hmarked : ∀ hi : ℕ, 33554432 ≤ hi → ∀ idx : ℕ, 2 ≤ idx → idx < (ruleSchedule hi).length →
      (∑ k∈range (ruleSchedule hi).length,extraCharge (ruleSchedule hi) (.marked idx) k)<1) :
    MixedLargeSliceBranch := by
  intro D a b v p isA hp hp11 hgt hsq hW h2 hb hv hm
  exact mixed_large_case_noncover D a b v hgt hsq hW h2 hb hv p hp hp11 isA hm hnum hmarked

end NDCSGeneral
