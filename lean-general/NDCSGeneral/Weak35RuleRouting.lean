import NDCSGeneral.Weak35LargeCentre
import NDCSGeneral.WeakRuleRouting
namespace NDCSGeneral
open NDCS Finset

theorem rank_red_five (m : ℕ) (hm : 0<m) : rankAboveFive (red 5 m)=rankAboveFive m := by
  by_cases h : 5∣m
  · obtain ⟨k,hk⟩ := h
    have hk0 : k≠0 := by intro h; simp [h] at hk; omega
    have hr : red 5 m=k := by simp [red,hk,Nat.mul_div_cancel_left k (by norm_num : 0<5)]
    rw [hr,hk]
    unfold rankAboveFive
    rw [Nat.primeFactors_mul (by decide : (5:ℕ)≠0) hk0,Nat.prime_five.primeFactors,filter_union]
    norm_num [Finset.filter_singleton]
  · simp [red,h]

theorem rank_le_proj35 (d : ℕ) (h : 0<half d) (hsq : Squarefree d) :
    rankAboveFive (half d)≤(proj35R d).primeFactors.card := by
  have hn : 0<red 3 (half d) := Nat.pos_of_ne_zero
    ((hsq.squarefree_of_dvd ((red_dvd 3 _).trans (half_dvd d))).ne_zero)
  rw [←rank_red_three (half d) h,←rank_red_five _ hn]
  exact card_le_card (filter_subset _ _)

theorem weak35_short_gcd {D : Finset ℕ} {a b : ℕ → ℤ} {w u : ℤ}
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d) (hW : WeakLocal D a)
    (hb : ∀ d∈D.erase 2,∀ t : ℤ,InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    {d e : ℕ} (hd : d∈D.erase 2) (he : e∈D.erase 2) (hne : d≠e)
    (hd3 : 3∣half d) (he3 : 3∣half e) (hdw : b d≡w [ZMOD 3]) (hew : b e≡w [ZMOD 3])
    (hdu : 5∣half d → b d≡u [ZMOD 5]) (heu : 5∣half e → b e≡u [ZMOD 5])
    (hshort : (proj35R d).primeFactors.card≤3) :
    1<Nat.gcd (proj35R d) (proj35R e) := by
  by_contra! hn
  have hdD := (mem_erase.mp hd).2
  have heD := (mem_erase.mp he).2
  have hds := (hsq d hdD).squarefree_of_dvd (half_dvd d)
  have hes := (hsq e heD).squarefree_of_dvd (half_dvd e)
  have hdp := (hsq d hdD).squarefree_of_dvd (proj35R_dvd d)
  have hep := (hsq e heD).squarefree_of_dvd (proj35R_dvd e)
  let g := Nat.gcd (half d) (half e)
  have hg3 : 3∣g := Nat.dvd_gcd hd3 he3
  have hg0 : g≠0 := by
    intro h
    have hh := Nat.gcd_dvd_left (half d) (half e)
    change g∣half d at hh
    rw [h] at hh
    exact hds.ne_zero (by simpa using hh)
  have hgs : Squarefree g := hds.squarefree_of_dvd (Nat.gcd_dvd_left (half d) (half e))
  have hpf : g.primeFactors⊆(15:ℕ).primeFactors := by
    intro p hp
    obtain ⟨hP,hpg,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases h3 : p=3
    · subst p; exact Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩
    by_cases h5 : p=5
    · subst p; exact Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩
    have hpd : p∣half d := hpg.trans (Nat.gcd_dvd_left (half d) (half e))
    have hpe : p∣half e := hpg.trans (Nat.gcd_dvd_right (half d) (half e))
    have hpd' : p∣proj35R d := (red_other_prime_dvd_iff Nat.prime_five hP (Ne.symm h5)).mpr
      ((red_other_prime_dvd_iff Nat.prime_three hP (Ne.symm h3)).mpr hpd)
    have hpe' : p∣proj35R e := (red_other_prime_dvd_iff Nat.prime_five hP (Ne.symm h5)).mpr
      ((red_other_prime_dvd_iff Nat.prime_three hP (Ne.symm h3)).mpr hpe)
    have hdiv := Nat.dvd_gcd hpd' hpe'
    have hgpos : 0<Nat.gcd (proj35R d) (proj35R e) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hdp.ne_zero)
    have hlarge := Nat.le_of_dvd hgpos hdiv
    have hp2 := hP.two_le
    omega
  have hgd : g∣15 := by
    rw [←Nat.prod_primeFactors_of_squarefree hgs,←Nat.prod_primeFactors_of_squarefree (by decide +kernel : Squarefree 15)]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hpf
  have hgle := Nat.le_of_dvd (by decide : 0<15) hgd
  have hgpos := Nat.pos_of_ne_zero hg0
  have hg : g=3 ∨ g=15 := by
    have hh : ∀ n : Fin 16, 0<n.val → n.val∣15 → 3∣n.val → n.val=3 ∨ n.val=15 := by decide
    exact hh ⟨g,by omega⟩ hgpos hgd hg3
  have hmod : b d ≡ b e [ZMOD (g:ℤ)] := by
    rcases hg with h|h
    · rw [h]; exact_mod_cast hdw.trans hew.symm
    · have hd5 : 5∣half d := (by decide : 5∣15).trans (h ▸ Nat.gcd_dvd_left (half d) (half e))
      have he5 : 5∣half e := (by decide : 5∣15).trans (h ▸ Nat.gcd_dvd_right (half d) (half e))
      rw [h,show ((15:ℕ):ℤ)=3*5 by norm_num,←Int.modEq_and_modEq_iff_modEq_mul]
      · exact ⟨hdw.trans hew.symm,(hdu hd5).trans (heu he5).symm⟩
      · decide
  obtain ⟨x,hx⟩ := (classes_meet_iff (b d) (b e) (half d) (half e)).2 hmod
  have hr := (rank_le_proj35 d (Nat.pos_of_ne_zero hds.ne_zero) (hsq d hdD)).trans hshort
  exact odd_projected_separated hgt hW hb hd he hne
    (by change 1<g; rcases hg with h|h <;> rw [h] <;> decide)
    (by change g∣15; exact hgd)
    ((min_le_left _ _).trans hr) x hx

def tag35 (d : ℕ) : ℕ :=
  if ¬3∣half d then 0 else if ¬5∣half d then 1 else if ¬2∣d then 2 else 3

theorem tag35_le (d : ℕ) : tag35 d≤3 := by unfold tag35; split_ifs <;> decide

theorem tag35_ne0 (d : ℕ) : tag35 d≠0 ↔ 3∣half d := by
  unfold tag35
  split_ifs <;> simp_all

theorem tag35_form (d : ℕ) (hno5 : 5∣half d→3∣half d) (heven : 2∣d→5∣half d) :
    d=(if tag35 d=0 then 1 else if tag35 d=1 then 3 else if tag35 d=2 then 15 else 30)*proj35R d := by
  have hf := half_proj35R_form d
  have hd := half_form d
  by_cases h3 : 3∣half d
  · by_cases h5 : 5∣half d
    · by_cases h2 : 2∣d <;> simp [tag35,h3,h5,h2] at hf hd ⊢ <;> omega
    · have h2 : ¬2∣d := fun h=>h5 (heven h)
      simp [tag35,h3,h5,h2] at hf hd ⊢
      omega
  · have h5 : ¬5∣half d := fun h=>h3 (hno5 h)
    have h2 : ¬2∣d := fun h=>h5 (heven h)
    simp [tag35,h3,h5,h2] at hf hd ⊢
    omega

theorem tag35_inj (I : Finset ℕ) (hno5 : ∀ d∈I,5∣half d→3∣half d)
    (heven : ∀ d∈I,2∣d→5∣half d) (c : ℕ) :
    Set.InjOn proj35R (I.filter fun d=>tag35 d=c) := by
  intro d hd e he hh
  have hd' := mem_filter.mp hd
  have he' := mem_filter.mp he
  have hf := tag35_form d (hno5 d hd'.1) (heven d hd'.1)
  have hg := tag35_form e (hno5 e he'.1) (heven e he'.1)
  rw [hd'.2,hh] at hf
  rw [he'.2] at hg
  exact hf.trans hg.symm

theorem weak35_no_extra_singleton_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (w u : ℤ)
    (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D) (h10 : 10∈D)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2, half d=3 → ¬ b d ≡ w [ZMOD 3])
    (h15 : ∃ d∈D.erase 2, half d=15 ∧ b d≡u [ZMOD 5])
    (havo15 : ∀ d∈D.erase 2, half d=15 → b d≡u [ZMOD 5] → ¬b d≡w [ZMOD 3])
    (hno : ∀ d∈D.erase 2, 3∣half d → b d≡w [ZMOD 3] →
      (5∣half d → b d≡u [ZMOD 5]) → ¬(proj35R d).Prime)
    (hnum : ∀ hi,33554432≤hi → ∀ r : Rule ℕ,r.Distinct →
      (∑ k∈range (ruleSchedule hi).length,ruleCharge (ruleSchedule hi) r k)<1) :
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
  have heq : ∀ d∈I,tag35 d≠0 → 3∣half d := fun d _ h=> (tag35_ne0 d).mp h
  have hH : ∀ c,1≤c → c≤3 → ShortIntersecting
      ((I.filter fun d=>tag35 d=c).image fun d=>(proj35R d).primeFactors) := by
    intro c hc1 hc3
    apply shortIntersecting_of_short_gcd _ _ (fun d hd=>hgt' d (mem_filter.mp hd).1)
    intro d hd e he hne hshort
    obtain ⟨hdI,hdt⟩ := mem_filter.mp hd
    obtain ⟨heI,het⟩ := mem_filter.mp he
    have hd3 : 3∣half d := heq d hdI (by omega)
    have he3 : 3∣half e := heq e heI (by omega)
    exact weak35_short_gcd hgt hsq hW hb (hI hdI) (hI heI) hne hd3 he3
      (h3 d hdI hd3) (h3 e heI he3) (h5 d hdI) (h5 e heI) hshort
  have h2' : ∀ d∈I,tag35 d≠0 → 2≤(proj35R d).primeFactors.card := by
    intro d hd ht
    have hd3 := heq d hd ht
    exact squarefree_nonprime_support_ge_two (hsq' d hd) (hgt' d hd)
      (hno d (hI hd) hd3 (h3 d hd hd3) (h5 d hd))
  exact rule_arithmetic_noncover I proj35R c tag35 (fun d _=>tag35_le d)
    hgt' hsq' (fun d hd=>⟨(hcop d hd).1,(hcop d hd).2.1⟩)
    (tag35_inj I hno5 heven) hH h2' hnum hcov'

end NDCSGeneral
