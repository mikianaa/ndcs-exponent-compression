import NDCSGeneral.RuleArithmetic
import NDCSGeneral.Average7Routing
namespace NDCSGeneral
open NDCS Finset

noncomputable def sliceTag (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (d : ℕ) : ℕ :=
  open Classical in if InBase D d then 0 else if InA D d then 1 else if InB D b v d then 2 else 3

theorem sliceTag_le (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (d : ℕ) :
    sliceTag D b v d≤3 := by unfold sliceTag; split_ifs <;> decide

theorem sliceTag_cases {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ} {d : ℕ}
    (hd : d∈slice D b v) :
    (sliceTag D b v d=0 ↔ InBase D d) ∧
    (sliceTag D b v d=1 ↔ InA D d) ∧
    (sliceTag D b v d=2 ↔ InB D b v d) ∧
    (sliceTag D b v d=3 ↔ InC D b v d) := by
  classical
  have h := slice_lists D b v d hd
  unfold sliceTag
  unfold InBase InA InB InC at *
  by_cases h3 : 3∣half d <;> by_cases h2 : 2∣d <;>
    by_cases hD : half d∈D <;> by_cases hb0 : b d ≡ v [ZMOD 3] <;>
    by_cases hb1 : b (half d) ≡ v [ZMOD 3] <;> simp_all

theorem shortIntersecting_mono {F G : Finset (Finset ℕ)} (h : ShortIntersecting G) (hs : F⊆G) :
    ShortIntersecting F := by
  intro S hS T hT hc
  exact h S (hs hS) T (hs hT) hc

theorem squarefree_nonprime_support_ge_two {n : ℕ} (hsq : Squarefree n) (hgt : 1<n) (hn : ¬n.Prime) :
    2≤n.primeFactors.card := by
  by_contra! h
  have hnon : n.primeFactors.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro h0
    have h' := Nat.primeFactors_eq_empty.mp h0
    omega
  have hcard := hnon.card_pos
  obtain ⟨p,hp⟩ := card_eq_one.mp (by omega : n.primeFactors.card=1)
  have hP : p.Prime := (Nat.mem_primeFactors.mp (by rw [hp]; exact mem_singleton_self p)).1
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rw [hp,prod_singleton] at hprod
  exact hn (hprod ▸ hP)

theorem weak_no_extra_singleton_case_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ)
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d) (hW : WeakLocal D a) (h2 : 2∈D)
    (hb : ∀ d∈D.erase 2,∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2,half d=3 → ¬b d ≡ v [ZMOD 3])
    (hno : ∀ d∈slice D b v,InA D d ∨ InB D b v d ∨ InC D b v d → ¬(red 3 (half d)).Prime)
    (hnum : ∀ hi,33554432≤hi → ∀ r : Rule ℕ,r.Distinct →
      (∑ k∈range (ruleSchedule hi).length,ruleCharge (ruleSchedule hi) r k)<1) :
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
  have h2' : ∀ d∈slice D b v,tag d≠0 → 2≤(red 3 (half d)).primeFactors.card := by
    intro d hd ht
    apply squarefree_nonprime_support_ge_two (residual_squarefree (hsq d (hdmem d hd))) (hne1 d hd)
    apply hno d hd
    rcases slice_lists D b v d hd with h|h|h|h
    · exact (ht ((sliceTag_cases hd).1.mpr h)).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  exact rule_arithmetic_noncover (slice D b v) (fun d=>red 3 (half d)) br tag
    (fun d _=>sliceTag_le D b v d) hne1 (fun d hd=>residual_squarefree (hsq d (hdmem d hd)))
    hcop htags hH h2' hnum hcov'

end NDCSGeneral
