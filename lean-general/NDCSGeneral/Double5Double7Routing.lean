/- Doubled odd 15 and 21 force all A moduli through 5 and 7.
   In a 7-centred ternary slice the two-core (4,4) grid applies. -/
import NDCSGeneral.Centres57Routing

namespace NDCSGeneral
open NDCS Finset

theorem both_stars_count (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (p r : ℕ)
    (hA : ∀ d∈slice D b v, InA D d → p∣red 3 (half d) ∧ r∣red 3 (half d))
    (hB : ∀ d∈slice D b v, InB D b v d → r∣red 3 (half d))
    (hC : ∀ d∈slice D b v, InC D b v d → r∣red 3 (half d))
    (m : ℕ) :
    (residualIndices D b v m).card≤typeWeight 1 3 4 (decide (p∣m),decide (r∣m)) := by
  have h := residual_four_lists_count D b v m
    (if p∣m ∧ r∣m then 1 else 0) (if r∣m then 1 else 0) (if r∣m then 1 else 0)
    (fun d hd hm ha => by rw [if_pos (hm ▸ hA d hd ha)])
    (fun d hd hm hb => by rw [if_pos (hm ▸ hB d hd hb)])
    (fun d hd hm hc => by rw [if_pos (hm ▸ hC d hd hc)])
  by_cases hp : p∣m <;> by_cases hr : r∣m <;> simpa [typeWeight,hp,hr] using h

theorem weak_A_through_doubled_core {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (hgt : ∀ d∈D, 1<d) (hW : WeakLocal D a) (h2 : 2∈D)
    (h4 : ∀ d∈D, ¬4∣d)
    (p e : ℕ) (hp : p.Prime) (he : e∈D.erase 2) (he2 : 2∣e) (he3 : 3∣half e)
    (her : red 3 (half e)=p) (hshort : rankAboveFive (half e)≤3) :
    ∀ d∈slice D b v, InA D d → p∣red 3 (half d) := by
  intro d hd ha
  have hdE : d∈D.erase 2 := by simp only [slice,mem_filter] at hd; exact hd.1
  have hg := weak_cross_doubled hgt hW h2 h4 he hdE he2 ha.2.1 he3 ha.1 ((min_le_left _ _).trans hshort)
  rw [her] at hg
  rcases Nat.coprime_or_dvd_of_prime hp (red 3 (half d)) with h | h
  · rw [Nat.Coprime] at h; omega
  · exact h

/-- It is enough that the two even sources 30 and 42 belong to D and
    the chosen available slice has a ternary extra singleton at 7. -/
theorem double5_double7_weak_case_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ)
    (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D) (h30 : 30∈D) (h42 : 42∈D)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2, half d=3 → ¬ b d≡v [ZMOD 3])
    (hBC : ∃ d∈slice D b v, (InB D b v d ∨ InC D b v d) ∧ red 3 (half d)=7) :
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
  have hr30 : rankAboveFive (half 30)≤3 := by
    rw [show half 30=15 by decide]
    unfold rankAboveFive
    rw [show (15:ℕ)=3*5 by decide,Nat.primeFactors_mul (by decide : (3:ℕ)≠0) (by decide : (5:ℕ)≠0),
      Nat.prime_three.primeFactors,Nat.prime_five.primeFactors]
    decide
  have hr42 : rankAboveFive (half 42)≤3 := by
    rw [show half 42=21 by decide]
    unfold rankAboveFive
    rw [show (21:ℕ)=3*7 by decide,Nat.primeFactors_mul (by decide : (3:ℕ)≠0) (by decide : (7:ℕ)≠0),
      Nat.prime_three.primeFactors,Nat.prime_seven.primeFactors]
    decide
  have hA5 := weak_A_through_doubled_core (b:=b) (v:=v) hgt hW h2 h4 5 30 Nat.prime_five
    (mem_erase.mpr ⟨by decide,h30⟩) (by decide) (by decide) (by decide) hr30
  have hA7 := weak_A_through_doubled_core (b:=b) (v:=v) hgt hW h2 h4 7 42 Nat.prime_seven
    (mem_erase.mpr ⟨by decide,h42⟩) (by decide) (by decide) (by decide) hr42
  obtain ⟨hSA,hSBC⟩ := weak_slice_support_geometry hgt hW h2 h4 hb v hne1
  obtain ⟨e,he,heBC,he7⟩ := hBC
  have hBCc : {7} ∈ ((slice D b v).filter (fun d => InB D b v d ∨ InC D b v d)).image
      (fun d => (red 3 (half d)).primeFactors) :=
    mem_image.mpr ⟨e,mem_filter.mpr ⟨he,heBC⟩,by rw [he7,Nat.prime_seven.primeFactors]⟩
  have hthroughBC : ∀ d∈slice D b v, (InB D b v d ∨ InC D b v d) → 7∣red 3 (half d) := by
    intro d hd ha
    exact (Nat.mem_primeFactors.mp (singleton_star hSBC hBCc (mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,ha⟩,rfl⟩))).2.1
  have hcount := both_stars_count D b v 5 7 (fun d hd h => ⟨hA5 d hd h,hA7 d hd h⟩)
    (fun d hd h => hthroughBC d hd (Or.inl h)) (fun d hd h => hthroughBC d hd (Or.inr h))
  have hs5 : (residualIndices D b v 5).card≤1 := by simpa [typeWeight] using hcount 5
  have hs7 : (residualIndices D b v 7).card≤3 := by simpa [typeWeight] using hcount 7
  exact double5_double7_scheduled_noncover (slice D b v) (fun d => red 3 (half d)) br hne1
    (fun d hd => residual_squarefree (hsq d (mem_erase.mp (hdmem d hd)).2))
    hcop hs5 hs7 (residual_count_le_four D b v 35) hcount hcov'

end NDCSGeneral
