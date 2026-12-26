/- The two-star arithmetic case A centred at 7, B at 5.
   Routed singletons supply the stars; C is forced through both. -/
import NDCSGeneral.TwoCore57Schedule
import NDCSGeneral.TwoStarCounts

namespace NDCSGeneral
open NDCS Finset

theorem centres57_weak_case_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ)
    (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2, half d=3 → ¬ b d≡v [ZMOD 3])
    (hA : ∃ d∈slice D b v, InA D d ∧ red 3 (half d)=7)
    (hB : ∃ d∈slice D b v, InB D b v d ∧ red 3 (half d)=5) :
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
  have hdmem (d : ℕ) (hd : d∈slice D b v) : d∈D.erase 2 := by
    simp only [slice,mem_filter] at hd
    exact hd.1
  obtain ⟨e,he,heA,he7⟩ := hA
  obtain ⟨f,hf,hfB,hf5⟩ := hB
  obtain ⟨hSA,hSBC⟩ := weak_slice_support_geometry hgt hW h2 h4 hb v hne1
  have hAc : {7} ∈ ((slice D b v).filter (InA D)).image (fun d => (red 3 (half d)).primeFactors) :=
    mem_image.mpr ⟨e,mem_filter.mpr ⟨he,heA⟩,by rw [he7,Nat.prime_seven.primeFactors]⟩
  have hBCc : {5} ∈ ((slice D b v).filter (fun d => InB D b v d ∨ InC D b v d)).image
      (fun d => (red 3 (half d)).primeFactors) :=
    mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,Or.inl hfB⟩,by rw [hf5,Nat.prime_five.primeFactors]⟩
  have hthroughA : ∀ d∈slice D b v, InA D d → 7∣red 3 (half d) := by
    intro d hd ha
    exact (Nat.mem_primeFactors.mp (singleton_star hSA hAc (mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,ha⟩,rfl⟩))).2.1
  have hthroughBC : ∀ d∈slice D b v, (InB D b v d ∨ InC D b v d) → 5∣red 3 (half d) := by
    intro d hd ha
    exact (Nat.mem_primeFactors.mp (singleton_star hSBC hBCc (mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,ha⟩,rfl⟩))).2.1
  have hehalf : half e=7 := by simpa [red,heA.1] using he7
  have hshort : rankAboveFive (half e)≤3 := by
    rw [hehalf]
    unfold rankAboveFive
    rw [Nat.prime_seven.primeFactors]
    decide
  have hthroughC : ∀ d∈slice D b v, InC D b v d → 5∣red 3 (half d) ∧ 7∣red 3 (half d) := by
    intro d hd hdC
    refine ⟨hthroughBC d hd (Or.inr hdC),?_⟩
    have hg := weak_cross_doubled hgt hW h2 h4 (hdmem d hd) (hdmem e he)
      hdC.2.1 heA.2.1 hdC.1 heA.1 ((min_le_right _ _).trans hshort)
    rw [he7,Nat.gcd_comm] at hg
    rcases Nat.coprime_or_dvd_of_prime Nat.prime_seven (red 3 (half d)) with h | h
    · rw [Nat.Coprime] at h; omega
    · exact h
  have hcount := two_stars_count D b v 5 7 hthroughA (fun d hd h => hthroughBC d hd (Or.inl h)) hthroughC
  have hs5 : (residualIndices D b v 5).card≤2 := by simpa [typeWeight] using hcount 5
  have hs7 : (residualIndices D b v 7).card≤2 := by simpa [typeWeight] using hcount 7
  exact centres57_scheduled_noncover (slice D b v) (fun d => red 3 (half d)) br hne1
    (fun d hd => residual_squarefree (hsq d (mem_erase.mp (hdmem d hd)).2))
    hcop hs5 hs7 (residual_count_le_four D b v 35) hcount hcov'

end NDCSGeneral
