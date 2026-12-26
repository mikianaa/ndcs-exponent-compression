import NDCSGeneral.SingleFive57Tail
import NDCSGeneral.LargeCentreRouting
import NDCSGeneral.Double5Double7Routing
import NDCSGeneral.Same5Routing
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid

theorem opposite_single5_count (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ)
    (hA : ∀ d∈slice D b v, InA D d → 7∣red 3 (half d))
    (hBC : ∀ d∈slice D b v, (InB D b v d ∨ InC D b v d) → 5∣red 3 (half d))
    (m : ℕ) :
    (residualIndices D b v m).card≤typeWeight 3 2 4 (decide (5∣m),decide (7∣m)) := by
  have h := residual_four_lists_count D b v m
    (if 7∣m then 1 else 0) (if 5∣m then 1 else 0) (if 5∣m then 1 else 0)
    (fun d hd hm ha=>by rw [if_pos (hm ▸ hA d hd ha)])
    (fun d hd hm hb=>by rw [if_pos (hm ▸ hBC d hd (Or.inl hb))])
    (fun d hd hm hc=>by rw [if_pos (hm ▸ hBC d hd (Or.inr hc))])
  by_cases h5 : 5∣m <;> by_cases h7 : 7∣m <;> simpa [typeWeight,h5,h7] using h

theorem single5_double7_weak_case_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ)
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D) (h30 : 30∉D) (h42 : 42∈D)
    (hb : ∀ d∈D.erase 2,∀ t : ℤ,InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2,half d=3 → ¬b d≡v [ZMOD 3])
    (hBC : ∃ d∈slice D b v,(InB D b v d ∨ InC D b v d) ∧ red 3 (half d)=5)
    (hnoA7 : ∀ d∈slice D b v,red 3 (half d)=7 → ¬InA D d) :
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
  have hD (d : ℕ) (hd : d∈slice D b v) : d∈D := (mem_erase.mp (mem_filter.mp hd).1).2
  have hr42 : rankAboveFive (half 42)≤3 := by
    rw [show half 42=21 by decide]
    unfold rankAboveFive
    rw [show (21:ℕ)=3*7 by decide,Nat.primeFactors_mul (by decide : (3:ℕ)≠0) (by decide : (7:ℕ)≠0),
      Nat.prime_three.primeFactors,Nat.prime_seven.primeFactors]
    decide
  have hA7 := weak_A_through_doubled_core (b:=b) (v:=v) hgt hW h2 h4 7 42 Nat.prime_seven
    (mem_erase.mpr ⟨by decide,h42⟩) (by decide) (by decide) (by decide) hr42
  have hBC5 := weak_BC_star_of_singleton Nat.prime_five hgt hsq hW h2 hb havail hBC
  have hcount := opposite_single5_count D b v hA7 hBC5
  have hnoA5 : ∀ d∈slice D b v,red 3 (half d)=5→¬InA D d := by
    intro d hd h ha
    have hh := hA7 d hd ha
    rw [h] at hh
    exact (by decide : ¬7∣5) hh
  have hsing5 : (residualIndices D b v 5).card≤2 := by
    have hbase := noA_singleton5_nonternary_one D b v hnoA5
    have hsub : ternaryIndices D b v 5⊆({15}:Finset ℕ) := by
      intro d hd
      have hh := ternary_sources_two hd
      simp only [mem_insert,mem_singleton,show 3*5=15 by decide,show 6*5=30 by decide] at hh
      rcases hh with h | h
      · exact mem_singleton.mpr h
      · exact (h30 (h ▸ hD d (mem_filter.mp (mem_filter.mp hd).1).1)).elim
    have hter := card_le_card hsub
    change ((residualIndices D b v 5).filter (fun d=>3∣half d)).card≤1 at hter
    have hsum := card_filter_add_card_filter_not (s:=residualIndices D b v 5) (fun d=>3∣half d)
    omega
  have hsing7 : (residualIndices D b v 7).card≤1 := by
    have h := residual_four_lists_count D b v 7 0 0 0
      (fun d hd hm ha=>(hnoA7 d hd hm ha).elim)
      (fun d hd hm hb=>by have hh := hBC5 d hd (Or.inl hb); rw [hm] at hh; exact ((by decide : ¬5∣7) hh).elim)
      (fun d hd hm hc=>by have hh := hBC5 d hd (Or.inr hc); rw [hm] at hh; exact ((by decide : ¬5∣7) hh).elim)
    omega
  refine two_core_57_scheduled_noncover (slice D b v) (fun d=>red 3 (half d)) br 3 6 3 2 4
    (by decide) (by decide) (by decide) (by decide) hne1
    (fun d hd=>residual_squarefree (hsq d (hD d hd))) hcop hsing5 hsing7 (residual_count_le_four D b v 35) hcount ?_ hcov'
  intro M hi hM hhi qs hqs hmem
  have h := SingleFiveOppositeDoubleSeven.gridNumerical M hi hM hhi qs hqs hmem
  norm_num [twoCoreRows,SingleFiveOppositeDoubleSeven.gridRows] at h ⊢
  exact h

end NDCSGeneral
