/- Doubly restricted 3/5 arithmetic slice for arbitrary large centre. -/
import NDCSGeneral.Weak35Centre7
import NDCSGeneral.LargeCentreArithmetic
namespace NDCSGeneral
open NDCS Finset
theorem weak35_count_centre_free_general (I : Finset ℕ) (p : ℕ)
    (hno5 : ∀ d∈I, 5∣half d → 3∣half d)
    (heven : ∀ d∈I, 2∣d → 5∣half d)
    (hstar : ∀ d∈I, 3∣half d → p∣proj35R d)
    (m : ℕ) (hm : ¬p∣m) :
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

theorem weak35_centre_star_general {D : Finset ℕ} {a b : ℕ → ℤ} {w u : ℤ} {p : ℕ} (hp : p.Prime) (hp11 : 11≤p)
    (hgt : ∀ d∈D, 1<d) (hW : WeakLocal D a)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    {e d : ℕ} (he : e∈D.erase 2) (hd : d∈D.erase 2)
    (he3 : 3∣half e) (hd3 : 3∣half d) (he7 : proj35R e=p)
    (hew : b e≡w [ZMOD 3]) (hdw : b d≡w [ZMOD 3])
    (heu : 5∣half e → b e≡u [ZMOD 5]) (hdu : 5∣half d → b d≡u [ZMOD 5]) :
    p∣proj35R d := by
  by_contra hn
  have hne : e≠d := by
    intro h
    subst d
    exact hn (he7 ▸ dvd_rfl)
  have h7d : ¬p∣half d := by
    intro h
    apply hn
    unfold proj35R
    exact (red_other_prime_dvd_iff Nat.prime_five hp (by omega)).mpr
      ((red_other_prime_dvd_iff Nat.prime_three hp (by omega)).mpr h)
  have hc7 : Nat.Coprime p (half d) := (Nat.Prime.coprime_iff_not_dvd hp).2 h7d
  have hf := half_proj35R_form e
  rw [he7,if_pos he3] at hf
  have heRank : rankAboveFive (half e)≤3 := by
    by_cases h5 : 5∣half e
    · rw [if_pos h5] at hf
      have heq : half e=15*p := by omega
      rw [heq]
      unfold rankAboveFive
      rw [Nat.primeFactors_mul (by decide : (15:ℕ)≠0) (hp.ne_zero),
        show (15:ℕ)=3*5 by decide,Nat.primeFactors_mul (by decide : (3:ℕ)≠0) (by decide : (5:ℕ)≠0),
        Nat.prime_three.primeFactors,Nat.prime_five.primeFactors,hp.primeFactors]
      exact (card_le_card (filter_subset _ _)).trans ((card_union_le _ _).trans (by
        have hh : ({3} ∪ {5}:Finset ℕ).card≤2 := (card_union_le _ _).trans (by simp)
        simp only [card_singleton]; omega))
    · rw [if_neg h5] at hf
      have heq : half e=3*p := by omega
      rw [heq]
      unfold rankAboveFive
      rw [Nat.primeFactors_mul (by decide : (3:ℕ)≠0) (hp.ne_zero),
        Nat.prime_three.primeFactors,hp.primeFactors]
      exact (card_le_card (filter_subset _ _)).trans ((card_union_le _ _).trans (by simp))
  have hg : Nat.gcd (half e) (half d)=3 ∨ Nat.gcd (half e) (half d)=15 := by
    by_cases he5 : 5∣half e
    · rw [if_pos he5] at hf
      have hh : half e=p*15 := by omega
      rw [hh,Nat.Coprime.gcd_mul_left_cancel 15 hc7]
      by_cases hd5 : 5∣half d
      · right
        exact Nat.gcd_eq_left ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd hd3 hd5)
      · left
        have hcop5 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hd5
        rw [show (15:ℕ)=5*3 by decide,Nat.Coprime.gcd_mul_left_cancel 3 hcop5,Nat.gcd_eq_left hd3]
    · rw [if_neg he5] at hf
      have hh : half e=p*3 := by omega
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

theorem weak35_large_centre_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (w u : ℤ) (p : ℕ) (hp : p.Prime) (hp11 : 11≤p)
    (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D) (h10 : 10∈D)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2, half d=3 → ¬ b d ≡ w [ZMOD 3])
    (h15 : ∃ d∈D.erase 2, half d=15 ∧ b d≡u [ZMOD 5])
    (havo15 : ∀ d∈D.erase 2, half d=15 → b d≡u [ZMOD 5] → ¬b d≡w [ZMOD 3])
    (hseven : ∃ d∈D.erase 2, 3∣half d ∧ proj35R d=p ∧ b d≡w [ZMOD 3] ∧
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
  have hstar : ∀ d∈I, 3∣half d → p∣proj35R d := by
    intro d hd hd3
    exact weak35_centre_star_general hp hp11 hgt hW hb hl (hI hd) hl3 hd3 hl7 hlw (h3 d hd hd3) hlu (h5 d hd)
  have hfour := weak35_count_four I hno5 heven
  have hcount (m : ℕ) : (I.filter (fun d => proj35R d=m)).card≤(if p∣m then 4 else 1) := by
    split_ifs with h
    · exact hfour m
    · exact weak35_count_centre_free_general I p hno5 heven hstar m h
  exact large_centre_scheduled_noncover I proj35R c p hp hp11 hgt' hsq'
    (fun d hd => ⟨(hcop d hd).1,(hcop d hd).2.1⟩) hcount hcov'


end NDCSGeneral
