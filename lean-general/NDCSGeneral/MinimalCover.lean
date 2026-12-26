import NDCSGeneral.LocalCondition

namespace NDCSGeneral
open NDCS Finset

/-- Comparable intersecting classes: the finer class is contained in the coarser class. -/
theorem class_subset_of_meet_of_dvd {a b : ℤ} {d e : ℕ} (hde : d ∣ e)
    {x : ℤ} (hx : InClass a d x) (hy : InClass b e x) :
    ∀ y : ℤ, InClass b e y → InClass a d y := by
  intro y h
  unfold InClass at hx hy h ⊢
  exact (Int.ModEq.of_dvd (by exact_mod_cast hde) (h.trans hy.symm)).trans hx

/-- Erasing a class contained in another present class preserves coverage. -/
theorem covers_erase_of_contained {D : Finset ℕ} {a : ℕ → ℤ} {d e : ℕ}
    (hd : d ∈ D) (hne : d ≠ e) (hcov : Covers D a)
    (hsub : ∀ y : ℤ, InClass (a e) e y → InClass (a d) d y) : Covers (D.erase e) a := by
  intro y
  obtain ⟨m, hm, hy⟩ := hcov y
  by_cases hme : m = e
  · exact ⟨d, mem_erase.mpr ⟨hne, hd⟩, hsub y (hme ▸ hy)⟩
  · exact ⟨m, mem_erase.mpr ⟨hme, hm⟩, hy⟩

/-- Inclusion-minimal covers have no comparable intersecting pair. -/
theorem incomparable_of_meet_of_minimal {D : Finset ℕ} {a : ℕ → ℤ}
    (hcov : Covers D a) (hmin : ∀ d ∈ D, ¬ Covers (D.erase d) a)
    {d e : ℕ} (hd : d ∈ D) (he : e ∈ D) (hne : d ≠ e)
    (hmeet : ∃ x : ℤ, InClass (a d) d x ∧ InClass (a e) e x) :
    ¬ d ∣ e ∧ ¬ e ∣ d := by
  obtain ⟨x, hx, hy⟩ := hmeet
  constructor
  · intro hde
    exact hmin e he (covers_erase_of_contained hd hne hcov (class_subset_of_meet_of_dvd hde hx hy))
  · intro hed
    exact hmin d hd (covers_erase_of_contained he hne.symm hcov (class_subset_of_meet_of_dvd hed hy hx))

/-- Every finite cover has a subcover minimal under deletion of one member. -/
theorem exists_minimal_subcover (D : Finset ℕ) (a : ℕ → ℤ) (hcov : Covers D a) :
    ∃ E : Finset ℕ, E ⊆ D ∧ Covers E a ∧ ∀ d ∈ E, ¬ Covers (E.erase d) a := by
  classical
  induction hn : D.card using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases hmin : ∀ d ∈ D, ¬ Covers (D.erase d) a
    · exact ⟨D, Subset.rfl, hcov, hmin⟩
    · push Not at hmin
      obtain ⟨d, hd, hc⟩ := hmin
      have hlt : (D.erase d).card < n := by rw [← hn]; exact card_lt_card (erase_ssubset hd)
      obtain ⟨E, hE, hcE, hmE⟩ := ih _ hlt (D.erase d) hc rfl
      exact ⟨E, hE.trans (erase_subset _ _), hcE, hmE⟩

/-- The incomparable-pair version of the announced result is a consequence of
    the exact (as yet unproved) weak squarefree noncoverage target. -/
theorem incomparable_local_intersection_of_target (H : WeakSquarefreeNoncoverage)
    (D : Finset ℕ) (a : ℕ → ℤ) (hgt : ∀ d ∈ D, 1 < d)
    (hsq : ∀ d ∈ D, Squarefree d) (hcov : Covers D a) :
    ∃ d ∈ D, ∃ e ∈ D, d ≠ e ∧ LocalPair d e ∧
      (¬ d ∣ e) ∧ (¬ e ∣ d) ∧ a d ≡ a e [ZMOD (Nat.gcd d e : ℤ)] := by
  obtain ⟨E, hsub, hc, hmin⟩ := exists_minimal_subcover D a hcov
  obtain ⟨d, hd, e, he, hne, hp, hcong⟩ := local_intersection_of_target H E a
    (fun d hd => hgt d (hsub hd)) (fun d hd => hsq d (hsub hd)) hc
  have hi := incomparable_of_meet_of_minimal hc hmin hd he hne ((classes_meet_iff _ _ _ _).2 hcong)
  exact ⟨d, hsub hd, e, hsub he, hne, hp, hi.1, hi.2, hcong⟩

end NDCSGeneral
