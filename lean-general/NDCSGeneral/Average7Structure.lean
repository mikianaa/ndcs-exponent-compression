/- Local combinatorial estimates for the average7 two-slice case.
   They separate the incidence/multiplicity requirements from the already
   certified binary grid evaluation. -/
import NDCSGeneral.SliceMultiplicity
import NDCSGeneral.Averaging

namespace NDCSGeneral
open Finset NDCS

/-- For a finite collection of ordinary successful primes, each outside
    support occurs once in the base, up to four times with centre 7 per
    slice, and at most six times across both slices. This proves the
    pointwise count envelope fed to the two-endpoint convex inequality. -/
theorem average7_aligned_counts {α : Type*} [DecidableEq α]
    (T : Finset α) (I : Bool)
    (b₁ b₂ c₁ c₂ : Finset α → ℕ)
    (hb₁ : ∀ S ∈ T.powerset, b₁ S ≤ 1)
    (hb₂ : ∀ S ∈ T.powerset, b₂ S ≤ 1)
    (hc₁ : ∀ S ∈ T.powerset, c₁ S ≤ 4)
    (hc₂ : ∀ S ∈ T.powerset, c₂ S ≤ 4)
    (hc : ∀ S ∈ T.powerset, c₁ S+c₂ S ≤ 6) :
    let f₁ := (∑ S ∈ T.powerset, b₁ S) + if I then ∑ S ∈ T.powerset, c₁ S else 0
    let f₂ := (∑ S ∈ T.powerset, b₂ S) + if I then ∑ S ∈ T.powerset, c₂ S else 0
    let F₂ := (if I then 3 else 1) * 2^T.card
    let F₄ := (if I then 5 else 1) * 2^T.card
    f₁ ≤ F₄ ∧ f₂ ≤ F₄ ∧ f₁+f₂ ≤ F₂+F₄ := by
  have hb₁' : (∑ S ∈ T.powerset, b₁ S) ≤ 2^T.card := by
    calc _ ≤ ∑ _S ∈ T.powerset, (1:ℕ) := sum_le_sum hb₁
      _ = _ := by simp [card_powerset]
  have hb₂' : (∑ S ∈ T.powerset, b₂ S) ≤ 2^T.card := by
    calc _ ≤ ∑ _S ∈ T.powerset, (1:ℕ) := sum_le_sum hb₂
      _ = _ := by simp [card_powerset]
  have hc₁' : (∑ S ∈ T.powerset, c₁ S) ≤ 4*2^T.card := by
    calc _ ≤ ∑ _S ∈ T.powerset, (4:ℕ) := sum_le_sum hc₁
      _ = _ := by simp [card_powerset,Nat.mul_comm]
  have hc₂' : (∑ S ∈ T.powerset, c₂ S) ≤ 4*2^T.card := by
    calc _ ≤ ∑ _S ∈ T.powerset, (4:ℕ) := sum_le_sum hc₂
      _ = _ := by simp [card_powerset,Nat.mul_comm]
  have hc' : (∑ S ∈ T.powerset, c₁ S) + (∑ S ∈ T.powerset, c₂ S) ≤ 6*2^T.card := by
    rw [← sum_add_distrib]
    calc _ ≤ ∑ _S ∈ T.powerset, (6:ℕ) := sum_le_sum hc
      _ = _ := by simp [card_powerset,Nat.mul_comm]
  cases I <;> simp only [Bool.false_eq_true, if_false, Bool.true_eq, if_true, add_zero, one_mul] <;>
    omega

/-- Enough digits survive if at most three classes are deleted from
    the seven possible digits. This does not presume their digits distinct. -/
theorem seven_residual_four (S : Finset (Fin 7)) (h : S.card ≤ 3) :
    ∃ T : Finset (Fin 7), T ⊆ Sᶜ ∧ T.card = 4 := by
  have hc : 4 ≤ Sᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    omega
  exact exists_subset_card_eq hc

/-- A general support-count upper bound for a single ternary slice,
    expressed using actual source moduli of the squarefree system. -/
theorem residual_support_count_four (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ)
    (m : ℕ) (hsq : ∀ d ∈ D, Squarefree d) (hm : Squarefree m) :
    ((slice D b v).filter (fun d => (red 3 (half d)).primeFactors = m.primeFactors)).card ≤ 4 := by
  classical
  have heq : (slice D b v).filter (fun d => (red 3 (half d)).primeFactors = m.primeFactors) =
      residualIndices D b v m := by
    ext d
    simp only [mem_filter,residualIndices]
    constructor
    · rintro ⟨hd,h⟩
      have hdD : d ∈ D := by simp only [slice,mem_filter,mem_erase] at hd; exact hd.1.2
      exact ⟨hd,squarefree_eq_of_support (residual_squarefree (hsq d hdD)) hm h⟩
    · rintro ⟨hd,rflh⟩
      exact ⟨hd,congrArg Nat.primeFactors rflh⟩
  rw [heq]
  exact residual_count_le_four D b v m

/-- Across two different ternary digits the same support occurs at most
    six times. The proof counts real source moduli, including copies. -/
theorem residual_support_count_six (D : Finset ℕ) (b : ℕ → ℤ) (v w : ℤ)
    (m : ℕ) (hsq : ∀ d ∈ D, Squarefree d) (hm : Squarefree m)
    (hvw : ¬ v ≡ w [ZMOD 3]) :
    ((slice D b v).filter (fun d => (red 3 (half d)).primeFactors = m.primeFactors)).card +
    ((slice D b w).filter (fun d => (red 3 (half d)).primeFactors = m.primeFactors)).card ≤ 6 := by
  classical
  have heq (x : ℤ) : (slice D b x).filter (fun d => (red 3 (half d)).primeFactors = m.primeFactors) =
      residualIndices D b x m := by
    ext d
    simp only [mem_filter,residualIndices]
    constructor
    · rintro ⟨hd,h⟩
      have hdD : d ∈ D := by simp only [slice,mem_filter,mem_erase] at hd; exact hd.1.2
      exact ⟨hd,squarefree_eq_of_support (residual_squarefree (hsq d hdD)) hm h⟩
    · rintro ⟨hd,h⟩
      exact ⟨hd,congrArg Nat.primeFactors h⟩
  rw [heq,heq]
  exact residual_two_slices_le_six D b v w m hvw

/-- If every extra index has the centre in its residual support, a
    centre-free residual modulus can come only from the base list, so
    it occurs at most once. This is the centre-free component of average7. -/
theorem centre_free_count_one (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ)
    (m c : ℕ) (hc : c ∉ m.primeFactors)
    (hmult : ∀ d ∈ D.erase 2, ∀ e ∈ D.erase 2, d ≠ e →
      half d = half e → (2 ∣ d ↔ ¬ 2 ∣ e))
    (hextra : ∀ d ∈ slice D b v,
      (InA D d ∨ InB D b v d ∨ InC D b v d) → c ∈ (red 3 (half d)).primeFactors) :
    (residualIndices D b v m).card ≤ 1 := by
  apply card_le_one.mpr
  intro d hd e he
  have hd' := mem_filter.mp hd
  have he' := mem_filter.mp he
  have hbase : ∀ z ∈ residualIndices D b v m, InBase D z := by
    intro z hz
    obtain ⟨hzsl,hmz⟩ := mem_filter.mp hz
    rcases slice_lists D b v z hzsl with h | h
    · exact h
    · have hh := hextra z hzsl h
      rw [hmz] at hh
      exact False.elim (hc hh)
  by_contra hne
  exact weak_list_injective D b v hmult d hd'.1 e he'.1 hne
    (Or.inl ⟨hbase d hd,hbase e he⟩) (hd'.2.trans he'.2.symm)

/-- Having singleton centre in both support families forces all extras
    through the centre. Applies to A and B∪C on each selected slice. -/
theorem all_extras_through_c (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (c : ℕ)
    [DecidablePred (InA D)] [DecidablePred (fun d => InB D b v d ∨ InC D b v d)]
    (hA : ShortIntersecting ((slice D b v).filter (InA D) |>.image (fun d => (red 3 (half d)).primeFactors)))
    (hBC : ShortIntersecting ((slice D b v).filter (fun d => InB D b v d ∨ InC D b v d) |>.image
      (fun d => (red 3 (half d)).primeFactors)))
    (hAc : {c} ∈ ((slice D b v).filter (InA D)).image (fun d => (red 3 (half d)).primeFactors))
    (hBCc : {c} ∈ ((slice D b v).filter (fun d => InB D b v d ∨ InC D b v d)).image
      (fun d => (red 3 (half d)).primeFactors)) :
    ∀ d ∈ slice D b v, (InA D d ∨ InB D b v d ∨ InC D b v d) →
      c ∈ (red 3 (half d)).primeFactors := by
  intro d hd h
  rcases h with h | h
  · exact singleton_star hA hAc (mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,h⟩,rfl⟩)
  · exact singleton_star hBC hBCc (mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,h⟩,rfl⟩)

/-- At a residual modulus m, source indices that fix a ternary digit. -/
noncomputable def ternaryIndices (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (m : ℕ) : Finset ℕ :=
  (residualIndices D b v m).filter (fun d => 3 ∣ half d)

theorem ternary_sources_two {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ} {m : ℕ} :
    ternaryIndices D b v m ⊆ {3*m,6*m} := by
  intro d hd
  obtain ⟨hdres,h3⟩ := mem_filter.mp hd
  obtain ⟨k,hk⟩ := h3
  have hr := (mem_filter.mp hdres).2
  have hh : half d = 3*m := by
    have hm : k = m := by
      simpa [red,hk,Nat.mul_div_cancel_left k (by decide : 0 < 3)] using hr
    exact hk.trans (congrArg (3*·) hm)
  by_cases h2 : 2 ∣ d
  · obtain ⟨l,rfl⟩ := h2
    have hl : l = 3*m := by simpa [half,Nat.mul_div_cancel_left l two_pos] using hh
    simp only [hl,mem_insert,mem_singleton]; right; omega
  · have he : d = 3*m := by simpa [half,h2] using hh
    simp [he]

theorem ternary_indices_disjoint {D : Finset ℕ} {b : ℕ → ℤ} {v w : ℤ} {m : ℕ}
    (hvw : ¬ v ≡ w [ZMOD 3]) :
    Disjoint (ternaryIndices D b v m) (ternaryIndices D b w m) := by
  apply disjoint_left.mpr
  intro d hd he
  have h3 := (mem_filter.mp hd).2
  have hdsl := (mem_filter.mp (mem_filter.mp hd).1).1
  have hesl := (mem_filter.mp (mem_filter.mp he).1).1
  classical
  simp only [slice,mem_filter] at hdsl hesl
  exact hvw ((hdsl.2.resolve_left (not_not.mpr h3)).symm.trans
    (hesl.2.resolve_left (not_not.mpr h3)))

/-- If a 3-source survives in each of two different slices, then only
    one survives in each. This controls the singleton deletion at 7. -/
theorem ternary_indices_single_each (D : Finset ℕ) (b : ℕ → ℤ) (v w : ℤ) (m : ℕ)
    (hvw : ¬ v ≡ w [ZMOD 3]) (hv : (ternaryIndices D b v m).Nonempty)
    (hw : (ternaryIndices D b w m).Nonempty) :
    (ternaryIndices D b v m).card = 1 ∧ (ternaryIndices D b w m).card = 1 := by
  have hsub : ternaryIndices D b v m ∪ ternaryIndices D b w m ⊆ {3*m,6*m} := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact ternary_sources_two h
    · exact ternary_sources_two h
  have hu := card_le_card hsub
  have hc : ({3*m,6*m} : Finset ℕ).card ≤ 2 := by
    simpa only [card_singleton] using card_insert_le (3*m) ({6*m} : Finset ℕ)
  rw [card_union_of_disjoint (ternary_indices_disjoint hvw)] at hu
  have hp := card_pos.mpr hv
  have hq := card_pos.mpr hw
  omega

/-- The 3-free indices can only be m or 2m. -/
theorem nonternary_sources_two {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ} {m : ℕ} :
    (residualIndices D b v m).filter (fun d => ¬ 3 ∣ half d) ⊆ {m,2*m} := by
  intro d hd
  obtain ⟨hdres,h3⟩ := mem_filter.mp hd
  have hr := (mem_filter.mp hdres).2
  have hh : half d = m := by simpa [red,h3] using hr
  by_cases h2 : 2 ∣ d
  · obtain ⟨k,rfl⟩ := h2
    have hk : k = m := by simpa [half,Nat.mul_div_cancel_left k two_pos] using hh
    simp [hk]
  · have hd' : d = m := by simpa [half,h2] using hh
    simp [hd']

/-- In the same-centre two-slice case, at most three singleton classes
    occur in each slice. In particular four of seven digits remain. -/
theorem singleton_three_each (D : Finset ℕ) (b : ℕ → ℤ) (v w : ℤ) (m : ℕ)
    (hvw : ¬ v ≡ w [ZMOD 3]) (hv : (ternaryIndices D b v m).Nonempty)
    (hw : (ternaryIndices D b w m).Nonempty) :
    (residualIndices D b v m).card ≤ 3 ∧ (residualIndices D b w m).card ≤ 3 := by
  obtain ⟨hv',hw'⟩ := ternary_indices_single_each D b v w m hvw hv hw
  have aux (x : ℤ) (hx : (ternaryIndices D b x m).card = 1) :
      (residualIndices D b x m).card ≤ 3 := by
    have h := card_le_card (nonternary_sources_two (D:=D) (b:=b) (v:=x) (m:=m))
    have hpair : ({m,2*m} : Finset ℕ).card ≤ 2 := by
      simpa only [card_singleton] using card_insert_le m ({2*m} : Finset ℕ)
    have hsum := card_filter_add_card_filter_not (s := residualIndices D b x m) (fun d => 3 ∣ half d)
    change ((residualIndices D b x m).filter (fun d => 3 ∣ half d)).card = 1 at hx
    omega
  exact ⟨aux v hv',aux w hw'⟩

end NDCSGeneral
