/- The average7 branch of the weak-local squarefree theorem, on the
   original arithmetic residue classes rather than abstract count data. -/
import NDCSGeneral.Average7PrimeSchedule

namespace NDCSGeneral
open NDCS Finset

theorem half_two_copies {d e : ℕ} (hne : d ≠ e) (hh : half d=half e) :
    (2∣d ↔ ¬ 2∣e) := by
  by_cases h2d : 2 ∣ d <;> by_cases h2e : 2 ∣ e
  · exfalso; apply hne
    simp only [half,h2d,h2e,if_true] at hh
    obtain ⟨m,rfl⟩ := h2d
    obtain ⟨m',rfl⟩ := h2e
    omega
  · exact ⟨fun _ => h2e,fun _ => h2d⟩
  · exact ⟨fun h => absurd h h2d,fun h => absurd h2e h⟩
  · exfalso; apply hne
    simpa [half,h2d,h2e] using hh

theorem weak_slice_support_geometry {D : Finset ℕ} {a b : ℕ → ℤ}
    (hgt : ∀ d∈D, 1<d) (hW : WeakLocal D a) (h2 : 2∈D)
    (h4 : ∀ d∈D, ¬ 4∣d)
    (hb : ∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (v : ℤ) (hne1 : ∀ d∈slice D b v, 1<red 3 (half d))
    [DecidablePred (InA D)] [DecidablePred (fun d => InB D b v d ∨ InC D b v d)] :
    ShortIntersecting ((slice D b v).filter (InA D) |>.image (fun d => (red 3 (half d)).primeFactors)) ∧
    ShortIntersecting ((slice D b v).filter (fun d => InB D b v d ∨ InC D b v d) |>.image
      (fun d => (red 3 (half d)).primeFactors)) := by
  have hsl : ∀ d∈slice D b v, d∈D.erase 2 := by
    intro d hd
    simp only [slice,mem_filter] at hd
    exact hd.1
  have hpos : ∀ d∈slice D b v, 0<half d := by
    intro d hd
    obtain ⟨hne,hdD⟩ := mem_erase.mp (hsl d hd)
    have := (half_odd_gt d (hgt d hdD) hne (h4 d hdD)).2
    omega
  refine slice_short_supports D b v hpos hne1 ?_ ?_
  · intro d hd e he hne hAd hAe hr
    simp only [red,hAd.1,hAe.1,if_false]
    exact short_even_sources_gcd_half hgt hW h2 h4 (hsl d hd) (hsl e he) hne hAd.2.1 hAe.2.1 hr
  · intro d hd e he hne hBd hBe hr
    have h3d : 3∣half d ∧ b d ≡ v [ZMOD 3] := by
      rcases hBd with h | h
      · exact ⟨h.1,h.2.1⟩
      · exact ⟨h.1,h.2.2.1⟩
    have h3e : 3∣half e ∧ b e ≡ v [ZMOD 3] := by
      rcases hBe with h | h
      · exact ⟨h.1,h.2.1⟩
      · exact ⟨h.1,h.2.2.1⟩
    exact ternary_short_gcd hgt hW h4 hb (hsl d hd) (hsl e he) hne h3d.1 h3e.1 h3d.2 h3e.2 hr

/-- If the two available ternary slices have singleton 7 in their A and
    B/C extra lists, the original covering is impossible. This verifies
    exactly the average7 routing case, not the global routing exhaustion. -/
theorem average7_weak_case_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v w : ℤ)
    (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D)
    (hb : ∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (hvw : ¬ v ≡ w [ZMOD 3])
    (havail : ∀ (side : Bool), ∀ d ∈ D.erase 2, half d=3 → ¬ b d ≡ (if side then w else v) [ZMOD 3])
    (hA : ∀ side : Bool, ∃ d ∈ slice D b (if side then w else v),
      InA D d ∧ red 3 (half d)=7)
    (hBC : ∀ side : Bool, ∃ d ∈ slice D b (if side then w else v),
      (InB D b (if side then w else v) d ∨ InC D b (if side then w else v) d) ∧ red 3 (half d)=7) :
    ¬ Covers D a := by
  classical
  intro hcov
  have h4 : ∀ d∈D, ¬ 4∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  have h9 : ∀ d∈D, ¬ 9∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_three (hsq d hd)
  have hpar : CoversFam (D.erase 2) half b := by
    intro t
    obtain ⟨d,hd,hx⟩ := hcov (a 2+1+2*t)
    have hne : d ≠ 2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := (Int.modEq_iff_dvd).1 hx
      omega
    exact ⟨d,mem_erase.mpr ⟨hne,hd⟩,(hb d (mem_erase.mpr ⟨hne,hd⟩) t).2 hx⟩
  have hcases (side : Bool) : ∃ br : ℕ → ℤ,
      CoversFam (slice D b (if side then w else v)) (fun d => red 3 (half d)) br := by
    obtain ⟨br,_,_,hc⟩ := fibre_geometry (D.erase 2) half b hpar 3 Nat.prime_three (if side then w else v)
    exact ⟨br,by simpa [slice] using hc⟩
  choose br hcover using hcases
  have hne1 : ∀ (side : Bool) d, d ∈ slice D b (if side then w else v) → 1<red 3 (half d) :=
    fun side => slice_one_lt D b (if side then w else v) h4 hgt (havail side)
  have hcop : ∀ (side : Bool) d, d ∈ slice D b (if side then w else v) →
      ¬ 2∣red 3 (half d) ∧ ¬ 3∣red 3 (half d) :=
    fun side => slice_coprime_six D b (if side then w else v) h4 h9 hgt
  have htern (side : Bool) : (ternaryIndices D b (if side then w else v) 7).Nonempty := by
    obtain ⟨d,hd,he,hm⟩ := hBC side
    refine ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hm⟩,?_⟩⟩
    rcases he with h | h <;> exact h.1
  have hfree (side : Bool) (m : ℕ) (hm : ¬7∣m) :
      (residualIndices D b (if side then w else v) m).card ≤ 1 := by
    let x := if side then w else v
    obtain ⟨hSA,hSBC⟩ := weak_slice_support_geometry hgt hW h2 h4 hb x (hne1 side)
    obtain ⟨d,hd,hdA,hd7⟩ := hA side
    obtain ⟨e,he,heBC,he7⟩ := hBC side
    have hAc : {7} ∈ ((slice D b x).filter (InA D)).image (fun d => (red 3 (half d)).primeFactors) := by
      refine mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,hdA⟩,?_⟩
      rw [hd7,Nat.prime_seven.primeFactors]
    have hBCc : {7} ∈ ((slice D b x).filter (fun d => InB D b x d ∨ InC D b x d)).image
        (fun d => (red 3 (half d)).primeFactors) := by
      refine mem_image.mpr ⟨e,mem_filter.mpr ⟨he,heBC⟩,?_⟩
      rw [he7,Nat.prime_seven.primeFactors]
    have hstar := all_extras_through_c D b x 7 hSA hSBC hAc hBCc
    exact centre_free_count_one D b x m 7 (fun hp => hm (Nat.mem_primeFactors.mp hp).2.1)
      (fun _ _ _ _ hne hh => half_two_copies hne hh) hstar
  exact average7_scheduled_noncover D b v w hvw br
    (by simpa using htern false) (by simpa using htern true)
    hgt hsq hne1 hcop hfree hcover

end NDCSGeneral
