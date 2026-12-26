/- Support injectivity and two-slice multiplicity from the weak-structure note. -/
import NDCSGeneral.Ternary
import Mathlib.Data.Nat.Squarefree

namespace NDCSGeneral
open NDCS Finset

/-- Squarefree moduli are determined by their finite prime supports. -/
theorem squarefree_eq_of_support {m n : ℕ} (hm : Squarefree m) (hn : Squarefree n)
    (h : m.primeFactors = n.primeFactors) : m = n := by
  rw [← Nat.prod_primeFactors_of_squarefree hm, ← Nat.prod_primeFactors_of_squarefree hn, h]

theorem residual_squarefree {d : ℕ} (hd : Squarefree d) :
    Squarefree (red 3 (half d)) :=
  hd.squarefree_of_dvd ((red_dvd 3 (half d)).trans (half_dvd d))

/-- The four lists are individually injective on supports, not merely moduli. -/
theorem weak_support_injective {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ}
    (hsq : ∀ d ∈ D, Squarefree d)
    (hmult : ∀ d ∈ D.erase 2, ∀ e ∈ D.erase 2, d ≠ e →
        half d = half e → (2 ∣ d ↔ ¬ 2 ∣ e))
    {d e : ℕ} (hd : d ∈ slice D b v) (he : e ∈ slice D b v) (hne : d ≠ e)
    (hlist : (InBase D d ∧ InBase D e) ∨ (InA D d ∧ InA D e) ∨
        (InB D b v d ∧ InB D b v e) ∨ (InC D b v d ∧ InC D b v e)) :
    (red 3 (half d)).primeFactors ≠ (red 3 (half e)).primeFactors := by
  classical
  have hdD : d ∈ D := by simp only [slice, mem_filter, mem_erase] at hd; exact hd.1.2
  have heD : e ∈ D := by simp only [slice, mem_filter, mem_erase] at he; exact he.1.2
  intro h
  exact weak_list_injective D b v hmult d hd e he hne hlist
    (squarefree_eq_of_support (residual_squarefree (hsq d hdD)) (residual_squarefree (hsq e heD)) h)

/-- Removing 2 and 3 gives at most four possible source moduli for each
    residual modulus. No squarefree hypothesis is required for this statement. -/
theorem residual_sources {d m : ℕ} (h : red 3 (half d) = m) :
    d ∈ ({m, 2*m, 3*m, 6*m} : Finset ℕ) := by
  have h3 : half d = m ∨ half d = 3*m := by
    unfold red at h
    split_ifs at h with hdiv
    · obtain ⟨k,hk⟩ := hdiv
      rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 3)] at h
      exact Or.inr (hk.trans (congrArg (3*·) h))
    · exact Or.inl h
  have h2 : d = half d ∨ d = 2 * half d := by
    unfold half
    split_ifs with hdiv
    · obtain ⟨k,rfl⟩ := hdiv
      right
      rw [Nat.mul_div_cancel_left k two_pos]
    · exact Or.inl rfl
  rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · rw [h2.trans h3]; simp
  · have hd : d = 3*m := h2.trans h3
    rw [hd]; simp
  · have hd : d = 2*m := h2.trans (congrArg (2*·) h3)
    rw [hd]; simp
  · have hd : d = 6*m := by calc
        d = 2 * half d := h2
        _ = 2 * (3*m) := congrArg (2*·) h3
        _ = 6*m := by omega
    rw [hd]; simp

/-- The set of source indices at a specified residual modulus in one slice. -/
noncomputable def residualIndices (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (m : ℕ) : Finset ℕ :=
  (slice D b v).filter (fun d => red 3 (half d) = m)

/-- Each residual modulus has at most four occurrences in any one slice. -/
theorem residual_count_le_four (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (m : ℕ) :
    (residualIndices D b v m).card ≤ 4 := by
  have hsub : residualIndices D b v m ⊆ {m,2*m,3*m,6*m} := by
    intro d hd
    exact residual_sources (mem_filter.mp hd).2
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by
    have h1 := card_insert_le (2*m) ({3*m,6*m} : Finset ℕ)
    have h2 := card_insert_le (3*m) ({6*m} : Finset ℕ)
    simp only [card_singleton] at h2
    omega))

/-- On distinct ternary digits, 3-divisible projected sources can be present
    in at most one slice. The common indices therefore lie in {m,2m}. -/
theorem residual_common_two {D : Finset ℕ} {b : ℕ → ℤ} {v w : ℤ} {m : ℕ}
    (hvw : ¬ v ≡ w [ZMOD 3]) :
    residualIndices D b v m ∩ residualIndices D b w m ⊆ {m,2*m} := by
  intro d hd
  obtain ⟨hv, hw⟩ := mem_inter.mp hd
  have hres := (mem_filter.mp hv).2
  have hvs := (mem_filter.mp hv).1
  have hws := (mem_filter.mp hw).1
  classical
  simp only [slice, mem_filter] at hvs hws
  have h3 : ¬ 3 ∣ half d := by
    intro h
    have hv' := hvs.2.resolve_left (not_not.mpr h)
    have hw' := hws.2.resolve_left (not_not.mpr h)
    exact hvw (hv'.symm.trans hw')
  have hh : half d = m := by simpa [red,h3] using hres
  by_cases h2 : 2 ∣ d
  · obtain ⟨k,rfl⟩ := h2
    have hk : k = m := by simpa [half,Nat.mul_div_cancel_left k two_pos] using hh
    simp [hk]
  · have hd' : d = m := by simpa [half,h2] using hh
    simp [hd']

/-- Across two distinct ternary digits there are at most six occurrences.
    The union contributes at most four distinct source moduli and the
    intersection at most two. This is the structural input to average7. -/
theorem residual_two_slices_le_six (D : Finset ℕ) (b : ℕ → ℤ)
    (v w : ℤ) (m : ℕ) (hvw : ¬ v ≡ w [ZMOD 3]) :
    (residualIndices D b v m).card + (residualIndices D b w m).card ≤ 6 := by
  have hu : residualIndices D b v m ∪ residualIndices D b w m ⊆ {m,2*m,3*m,6*m} := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact residual_sources (mem_filter.mp h).2
    · exact residual_sources (mem_filter.mp h).2
  have huc : (residualIndices D b v m ∪ residualIndices D b w m).card ≤ 4 := by
    have h1 := card_le_card hu
    have h2 := card_insert_le m ({2*m,3*m,6*m} : Finset ℕ)
    have h3 := card_insert_le (2*m) ({3*m,6*m} : Finset ℕ)
    have h4 := card_insert_le (3*m) ({6*m} : Finset ℕ)
    simp only [card_singleton] at h4
    omega
  have hic : (residualIndices D b v m ∩ residualIndices D b w m).card ≤ 2 := by
    exact (card_le_card (residual_common_two hvw)).trans (by
      have h := card_insert_le m ({2*m} : Finset ℕ)
      simpa only [card_singleton] using h)
  have hsum := card_union_add_card_inter (residualIndices D b v m) (residualIndices D b w m)
  omega

end NDCSGeneral
