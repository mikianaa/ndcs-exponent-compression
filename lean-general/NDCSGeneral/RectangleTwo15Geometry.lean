import NDCSGeneral.RectangleCapsNo15
namespace NDCSGeneral
open NDCS Finset

theorem core3_separates {D : Finset ℕ} {a b : ℕ→ℤ}
    (hgt : ∀ d∈D,1<d) (hW : WeakLocal D a) (hb : ParityKeys D a b)
    {d e : ℕ} (hd : d∈D.erase 2) (he : e∈D.erase 2)
    (hne : d≠e) (h3 : half d=3) (hdiv : 3∣half e) :
    ¬ b d≡b e [ZMOD 3] := by
  have hg : Nat.gcd (half d) (half e)=3 := by rw [h3,Nat.gcd_eq_left hdiv]
  exact fun h=>small_core_separated hgt hW hb hd he hne (Or.inl h3)
    (by rw [hg] <;> decide) (by rw [hg] <;> decide) (by simpa [hg] using h)

theorem core5_separates {D : Finset ℕ} {a b : ℕ→ℤ}
    (hgt : ∀ d∈D,1<d) (hW : WeakLocal D a) (hb : ParityKeys D a b)
    {d e : ℕ} (hd : d∈D.erase 2) (he : e∈D.erase 2)
    (hne : d≠e) (h5 : half d=5) (hdiv : 5∣half e) :
    ¬ b d≡b e [ZMOD 5] := by
  have hg : Nat.gcd (half d) (half e)=5 := by rw [h5,Nat.gcd_eq_left hdiv]
  exact fun h=>small_core_separated hgt hW hb hd he hne (Or.inr (Or.inl h5))
    (by rw [hg] <;> decide) (by rw [hg] <;> decide) (by simpa [hg] using h)

theorem core15_separates {D : Finset ℕ} {a b : ℕ→ℤ}
    (hgt : ∀ d∈D,1<d) (hW : WeakLocal D a) (hb : ParityKeys D a b)
    {d e : ℕ} (hd : d∈D.erase 2) (he : e∈D.erase 2)
    (hne : d≠e) (h15 : half d=15) (hdiv : 15∣half e) :
    ¬ b d≡b e [ZMOD 15] := by
  have hg : Nat.gcd (half d) (half e)=15 := by rw [h15,Nat.gcd_eq_left hdiv]
  exact fun h=>small_core_separated hgt hW hb hd he hne (Or.inr (Or.inr h15))
    (by rw [hg] <;> decide) (by rw [hg] <;> decide) (by simpa [hg] using h)

theorem modEq3_5 {x y : ℤ} (h3 : x≡y [ZMOD 3]) (h5 : x≡y [ZMOD 5]) :
    x≡y [ZMOD 15] := by
  rw [show (15:ℤ)=3*5 by decide,←Int.modEq_and_modEq_iff_modEq_mul (by decide : (Int.natAbs (3:ℤ)).Coprime (Int.natAbs (5:ℤ)))]
  try exact ⟨h3,h5⟩

theorem two15_ternary_distinct {D : Finset ℕ} {a b : ℕ→ℤ}
    (hgt : ∀ d∈D,1<d) (hW : WeakLocal D a) (hb : ParityKeys D a b)
    (h15 : 15∈D) (h30 : 30∈D) (hsame : b 15≡b 30 [ZMOD 5]) :
    ¬ b 15≡b 30 [ZMOD 3] := by
  intro hc
  exact core15_separates hgt hW hb (mem_erase.mpr ⟨by decide,h15⟩)
    (mem_erase.mpr ⟨by decide,h30⟩) (by decide) (by decide) (by decide) (modEq3_5 hc hsame)

theorem three_digits_exhaust (x y z w : Fin 3) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    w=x ∨ w=y ∨ w=z := by
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  rcases z with ⟨z,hz⟩
  rcases w with ⟨w,hw⟩
  simp only [Fin.mk.injEq,ne_eq] at *
  omega

theorem two15_ternary_exhaust {D : Finset ℕ} {a b : ℕ→ℤ}
    (hgt : ∀ d∈D,1<d) (hW : WeakLocal D a) (hb : ParityKeys D a b)
    (h3 : 3∈D) (h15 : 15∈D) (h30 : 30∈D) (hsame : b 15≡b 30 [ZMOD 5])
    (x : ℤ) : x≡b 3 [ZMOD 3] ∨ x≡b 15 [ZMOD 3] ∨ x≡b 30 [ZMOD 3] := by
  have ht := two15_ternary_distinct hgt hW hb h15 h30 hsame
  have h315 := core3_separates hgt hW hb (mem_erase.mpr ⟨by decide,h3⟩)
    (mem_erase.mpr ⟨by decide,h15⟩) (by decide) (by decide) (by decide)
  have h330 := core3_separates hgt hW hb (mem_erase.mpr ⟨by decide,h3⟩)
    (mem_erase.mpr ⟨by decide,h30⟩) (by decide) (by decide) (by decide)
  have he := three_digits_exhaust (residue 3 (by decide) (b 3)) (residue 3 (by decide) (b 15))
    (residue 3 (by decide) (b 30)) (residue 3 (by decide) x)
    (fun h=>h315 (residue_eq_modEq (by decide) _ _ h))
    (fun h=>h330 (residue_eq_modEq (by decide) _ _ h))
    (fun h=>ht (residue_eq_modEq (by decide) _ _ h))
  rcases he with h|h|h
  · exact Or.inl (residue_eq_modEq (by decide) _ _ h)
  · exact Or.inr (Or.inl (residue_eq_modEq (by decide) _ _ h))
  · exact Or.inr (Or.inr (residue_eq_modEq (by decide) _ _ h))

theorem core15_no_three_without_five {D : Finset ℕ} {a b : ℕ→ℤ}
    (hgt : ∀ d∈D,1<d) (hW : WeakLocal D a) (hb : ParityKeys D a b)
    {d e : ℕ} (hd : d∈D.erase 2) (he : e∈D.erase 2) (h15 : half d=15)
    (h3 : 3∣half e) (h5 : ¬5∣half e) : ¬ b d≡b e [ZMOD 3] := by
  have hne : d≠e := fun h=>h5 (h ▸ h15 ▸ (by decide : 5∣15))
  have hcop : Nat.Coprime 5 (half e) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5
  have hg : Nat.gcd (half d) (half e)=3 := by
    rw [h15,show (15:ℕ)=5*3 by decide,Nat.Coprime.gcd_mul_left_cancel 3 hcop,Nat.gcd_eq_left h3]
  exact fun h=>small_core_separated hgt hW hb hd he hne (Or.inr (Or.inr h15))
    (by rw [hg] <;> decide) (by rw [hg] <;> decide) (by simpa [hg] using h)

theorem two15_three_only_absent {D : Finset ℕ} {a b : ℕ→ℤ}
    (hgt : ∀ d∈D,1<d) (hW : WeakLocal D a) (hb : ParityKeys D a b)
    (h3 : 3∈D) (h15 : 15∈D) (h30 : 30∈D) (hsame : b 15≡b 30 [ZMOD 5])
    {e : ℕ} (he : e∈D.erase 2) (hne : half e≠3)
    (he3 : 3∣half e) (he5 : ¬5∣half e) : False := by
  have hex := two15_ternary_exhaust hgt hW hb h3 h15 h30 hsame (b e)
  rcases hex with h|h|h
  · exact core3_separates hgt hW hb (mem_erase.mpr ⟨by decide,h3⟩) he
      (fun h=>hne (h ▸ (by decide : half 3=3))) (by decide) he3 h.symm
  · exact core15_no_three_without_five hgt hW hb (mem_erase.mpr ⟨by decide,h15⟩) he (by decide) he3 he5 h.symm
  · exact core15_no_three_without_five hgt hW hb (mem_erase.mpr ⟨by decide,h30⟩) he (by decide) he3 he5 h.symm

theorem residue_eq_of_congruence {p : ℕ} (hp : 0<p) {x y : ℤ} (h : x≡y [ZMOD (p:ℤ)]) :
    residue p hp x=residue p hp y :=
  residue_eq_of_modEq hp (residue p hp x) y ((residue_modEq p hp x).trans h)

theorem two15_five_digit_available {D : Finset ℕ} {a b : ℕ→ℤ}
    (hgt : ∀ d∈D,1<d) (hW : WeakLocal D a) (hb : ParityKeys D a b)
    (h5 : 5∈D) (h10 : 10∈D) (h15 : 15∈D)
    (a₂ : Fin 3→Fin 5) (hi₂ : Function.Injective a₂)
    (havoid₂ : ∀ l∈D.erase 2,half l=5 → residue 5 (by decide) (b l)∉Set.range a₂) :
    residue 5 (by decide) (b 15)∈Set.range a₂ := by
  classical
  let B := (univ : Finset (Fin 3)).image a₂
  let x := residue 5 (by decide) (b 5)
  let y := residue 5 (by decide) (b 10)
  let z := residue 5 (by decide) (b 15)
  have hxy : x≠y := fun h=>core5_separates hgt hW hb (mem_erase.mpr ⟨by decide,h5⟩)
    (mem_erase.mpr ⟨by decide,h10⟩) (by decide) (by decide) (by decide) (residue_eq_modEq _ _ _ h)
  have hxz : x≠z := fun h=>core5_separates hgt hW hb (mem_erase.mpr ⟨by decide,h5⟩)
    (mem_erase.mpr ⟨by decide,h15⟩) (by decide) (by decide) (by decide) (residue_eq_modEq _ _ _ h)
  have hyz : y≠z := fun h=>core5_separates hgt hW hb (mem_erase.mpr ⟨by decide,h10⟩)
    (mem_erase.mpr ⟨by decide,h15⟩) (by decide) (by decide) (by decide) (residue_eq_modEq _ _ _ h)
  have hx : x∉B := fun h=>havoid₂ 5 (mem_erase.mpr ⟨by decide,h5⟩) (by decide) ((range_image_univ a₂ x).mp h)
  have hy : y∉B := fun h=>havoid₂ 10 (mem_erase.mpr ⟨by decide,h10⟩) (by decide) ((range_image_univ a₂ y).mp h)
  by_contra hn
  have hz : z∉B := fun h=>hn ((range_image_univ a₂ z).mp h)
  have hB : B.card=3 := by simp [B,card_image_of_injective _ hi₂]
  have hc := card_le_univ (insert x (insert y (insert z B)))
  rw [card_insert_of_notMem (by simp [hxy,hxz,hx]),card_insert_of_notMem (by simp [hyz,hy]),
    card_insert_of_notMem hz,hB] at hc
  norm_num at hc

end NDCSGeneral
