/- The actual one-15-digit, centre-7 branch of the doubled-5 case. -/
import NDCSGeneral.Weak35Geometry
import NDCSGeneral.Centre7No5

namespace NDCSGeneral
open NDCS Finset

theorem half_form (d : ℕ) : d=(if 2∣d then 2 else 1)*half d := by
  unfold half
  split_ifs with h
  · exact (Nat.mul_div_cancel' h).symm
  · simp

theorem weak35_source_shape (d : ℕ)
    (hno5 : 5∣half d → 3∣half d) (heven : 2∣d → 5∣half d) :
    d=proj35R d ∨ d=3*proj35R d ∨ d=15*proj35R d ∨ d=30*proj35R d := by
  have hf := half_proj35R_form d
  have hd := half_form d
  by_cases h2 : 2∣d <;> by_cases h3 : 3∣half d <;> by_cases h5 : 5∣half d
  all_goals simp only [h2,h3,h5,if_true,if_false,mul_one,one_mul] at hd hf
  all_goals first | exact (h3 (hno5 h5)).elim | exact (h5 (heven h2)).elim | omega

theorem weak35_count_four (I : Finset ℕ)
    (hno5 : ∀ d∈I, 5∣half d → 3∣half d)
    (heven : ∀ d∈I, 2∣d → 5∣half d) (m : ℕ) :
    (I.filter (fun d => proj35R d=m)).card≤4 := by
  have hsub : I.filter (fun d => proj35R d=m) ⊆ {m,3*m,15*m,30*m} := by
    intro d hd
    obtain ⟨hdI,hm⟩ := mem_filter.mp hd
    have h := weak35_source_shape d (hno5 d hdI) (heven d hdI)
    rw [hm] at h
    simpa only [mem_insert,mem_singleton] using h
  have h4 : ({m,3*m,15*m,30*m}:Finset ℕ).card≤4 := by
    calc _ ≤ ({3*m,15*m,30*m}:Finset ℕ).card+1 := card_insert_le _ _
      _ ≤ (({15*m,30*m}:Finset ℕ).card+1)+1 := Nat.add_le_add_right (card_insert_le _ _) _
      _ ≤ ((({30*m}:Finset ℕ).card+1)+1)+1 := by
        exact Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) _) _
      _ = 4 := by simp
  exact (card_le_card hsub).trans h4

theorem weak35_count_centre_free (I : Finset ℕ)
    (hno5 : ∀ d∈I, 5∣half d → 3∣half d)
    (heven : ∀ d∈I, 2∣d → 5∣half d)
    (hstar : ∀ d∈I, 3∣half d → 7∣proj35R d)
    (m : ℕ) (hm : ¬7∣m) :
    (I.filter (fun d => proj35R d=m)).card≤1 := by
  apply card_le_one.mpr
  intro d hd e he
  have heq (l : ℕ) (hl : l∈I.filter (fun d => proj35R d=m)) : l=m := by
    obtain ⟨hlI,hml⟩ := mem_filter.mp hl
    have h3 : ¬3∣half l := fun h => hm (hml ▸ hstar l hlI h)
    have h5 : ¬5∣half l := fun h => h3 (hno5 l hlI h)
    have h2 : ¬2∣l := fun h => h5 (heven l hlI h)
    have hf := half_proj35R_form l
    have hd := half_form l
    simp [h3,h5] at hf
    simp [h2] at hd
    exact hd.trans (hf.trans hml)
  exact (heq d hd).trans (heq e he).symm

theorem weak35_centre_star {D : Finset ℕ} {a b : ℕ → ℤ} {w u : ℤ}
    (hgt : ∀ d∈D, 1<d) (hW : WeakLocal D a)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    {e d : ℕ} (he : e∈D.erase 2) (hd : d∈D.erase 2)
    (he3 : 3∣half e) (hd3 : 3∣half d) (he7 : proj35R e=7)
    (hew : b e≡w [ZMOD 3]) (hdw : b d≡w [ZMOD 3])
    (heu : 5∣half e → b e≡u [ZMOD 5]) (hdu : 5∣half d → b d≡u [ZMOD 5]) :
    7∣proj35R d := by
  by_contra hn
  have hne : e≠d := by
    intro h
    subst d
    exact hn (he7 ▸ dvd_rfl)
  have h7d : ¬7∣half d := by
    intro h
    apply hn
    unfold proj35R
    exact (red_other_prime_dvd_iff Nat.prime_five Nat.prime_seven (by decide)).mpr
      ((red_other_prime_dvd_iff Nat.prime_three Nat.prime_seven (by decide)).mpr h)
  have hc7 : Nat.Coprime 7 (half d) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).2 h7d
  have hf := half_proj35R_form e
  rw [he7,if_pos he3] at hf
  have heRank : rankAboveFive (half e)≤3 := by
    by_cases h5 : 5∣half e
    · rw [if_pos h5] at hf
      have heq : half e=15*7 := by omega
      rw [heq]
      unfold rankAboveFive
      rw [Nat.primeFactors_mul (by decide : (15:ℕ)≠0) (by decide : (7:ℕ)≠0),
        show (15:ℕ)=3*5 by decide,Nat.primeFactors_mul (by decide : (3:ℕ)≠0) (by decide : (5:ℕ)≠0),
        Nat.prime_three.primeFactors,Nat.prime_five.primeFactors,Nat.prime_seven.primeFactors]
      decide
    · rw [if_neg h5] at hf
      have heq : half e=3*7 := by omega
      rw [heq]
      unfold rankAboveFive
      rw [Nat.primeFactors_mul (by decide : (3:ℕ)≠0) (by decide : (7:ℕ)≠0),
        Nat.prime_three.primeFactors,Nat.prime_seven.primeFactors]
      decide
  have hg : Nat.gcd (half e) (half d)=3 ∨ Nat.gcd (half e) (half d)=15 := by
    by_cases he5 : 5∣half e
    · rw [if_pos he5] at hf
      have hh : half e=7*15 := by omega
      rw [hh,Nat.Coprime.gcd_mul_left_cancel 15 hc7]
      by_cases hd5 : 5∣half d
      · right
        exact Nat.gcd_eq_left ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd hd3 hd5)
      · left
        have hcop5 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hd5
        rw [show (15:ℕ)=5*3 by decide,Nat.Coprime.gcd_mul_left_cancel 3 hcop5,Nat.gcd_eq_left hd3]
    · rw [if_neg he5] at hf
      have hh : half e=7*3 := by omega
      rw [hh,Nat.Coprime.gcd_mul_left_cancel 3 hc7,Nat.gcd_eq_left hd3]
      exact Or.inl rfl
  have hmod : b e ≡ b d [ZMOD (Nat.gcd (half e) (half d):ℤ)] := by
    rcases hg with h | h
    · rw [h]; exact_mod_cast hew.trans hdw.symm
    · have he5 := (by decide : 5∣15).trans (h ▸ Nat.gcd_dvd_left (half e) (half d))
      have hd5 := (by decide : 5∣15).trans (h ▸ Nat.gcd_dvd_right (half e) (half d))
      have h3 := hew.trans hdw.symm
      have h5 := (heu he5).trans (hdu hd5).symm
      rw [h,show ((15:ℕ):ℤ)=3*5 by norm_num,← Int.modEq_and_modEq_iff_modEq_mul]
      · exact ⟨h3,h5⟩
      · decide
  obtain ⟨t,ht⟩ := (classes_meet_iff (b e) (b d) (half e) (half d)).2 hmod
  exact odd_projected_separated hgt hW hb he hd hne
    (by rcases hg with h | h <;> rw [h] <;> decide)
    (by rcases hg with h | h <;> rw [h] <;> decide)
    ((min_le_left _ _).trans heRank) t ht

/-- If the fixed 5 digit is used by a 15-class and the chosen 3 digit
    avoids all such 15-classes, the centre-7 subcase is impossible.
    The routed singleton is expressed in original odd coordinates. -/
theorem weak35_centre7_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (w u : ℤ)
    (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D) (h10 : 10∈D)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2, half d=3 → ¬ b d ≡ w [ZMOD 3])
    (h15 : ∃ d∈D.erase 2, half d=15 ∧ b d≡u [ZMOD 5])
    (havo15 : ∀ d∈D.erase 2, half d=15 → b d≡u [ZMOD 5] → ¬b d≡w [ZMOD 3])
    (hseven : ∃ d∈D.erase 2, 3∣half d ∧ proj35R d=7 ∧ b d≡w [ZMOD 3] ∧
      (5∣half d → b d≡u [ZMOD 5])) :
    ¬ Covers D a := by
  classical
  intro hcov
  have h4 : ∀ d∈D, ¬4∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  have hpar : CoversFam (D.erase 2) half b := by
    intro t
    obtain ⟨d,hd,hx⟩ := hcov (a 2+1+2*t)
    have hne : d≠2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := (Int.modEq_iff_dvd).1 hx
      omega
    exact ⟨d,mem_erase.mpr ⟨hne,hd⟩,(hb d (mem_erase.mpr ⟨hne,hd⟩) t).2 hx⟩
  obtain ⟨I,c,hI,hcov',h3,h5,hcomplete⟩ := weak35_fibre_geometry D b w u hpar
  obtain ⟨e,he,he15,heu⟩ := h15
  have hno5 : ∀ d∈I, 5∣half d → 3∣half d := by
    intro d hd hd5
    by_contra hd3
    exact weak35_no_five_without_three hgt hW hb he (hI hd) he15 hd5 hd3 (heu.trans (h5 d hd hd5).symm)
  have heven : ∀ d∈I, 2∣d → 5∣half d := fun d hd => weak_even_contains_five hgt hW h2 h4 h10 (hI hd)
  have hsq' : ∀ d∈I, Squarefree (proj35R d) := fun d hd =>
    (hsq d (mem_erase.mp (hI hd)).2).squarefree_of_dvd (proj35R_dvd d)
  have hhalf (d : ℕ) (hd : d∈I) : ¬2∣half d ∧ 1<half d := by
    obtain ⟨hne,hdD⟩ := mem_erase.mp (hI hd)
    exact half_odd_gt d (hgt d hdD) hne (h4 d hdD)
  have hcop : ∀ d∈I, ¬2∣proj35R d ∧ ¬3∣proj35R d ∧ ¬5∣proj35R d :=
    fun d hd => proj35R_shape (hsq d (mem_erase.mp (hI hd)).2) (hhalf d hd).1
  have hgt' : ∀ d∈I, 1<proj35R d := by
    intro d hd
    have hn : proj35R d≠0 := (hsq' d hd).ne_zero
    by_contra! hh
    have heq : proj35R d=1 := by omega
    have hf := half_proj35R_form d
    rw [heq,mul_one] at hf
    by_cases hd3 : 3∣half d <;> by_cases hd5 : 5∣half d
    · simp only [hd3,hd5,if_true] at hf
      have hm : half d=15 := by omega
      exact havo15 d (hI hd) hm (h5 d hd hd5) (h3 d hd hd3)
    · simp only [hd3,hd5,if_true,if_false,mul_one] at hf
      exact havail d (hI hd) hf (h3 d hd hd3)
    · exact hd3 (hno5 d hd hd5)
    · have h := (hhalf d hd).2
      simp [hd3,hd5] at hf
      omega
  obtain ⟨l,hl,hl3,hl7,hlw,hlu⟩ := hseven
  have hlI := hcomplete l hl (fun _ => hlw) hlu
  have hstar : ∀ d∈I, 3∣half d → 7∣proj35R d := by
    intro d hd hd3
    exact weak35_centre_star hgt hW hb hl (hI hd) hl3 hd3 hl7 hlw (h3 d hd hd3) hlu (h5 d hd)
  have hfour := weak35_count_four I hno5 heven
  have hcount (m : ℕ) : (I.filter (fun d => proj35R d=m)).card≤(if 7∣m then 4 else 1) := by
    split_ifs with h
    · exact hfour m
    · exact weak35_count_centre_free I hno5 heven hstar m h
  exact centre7_no5_scheduled_noncover I proj35R c hgt' hsq' hcop (hfour 7) hcount hcov'

end NDCSGeneral
