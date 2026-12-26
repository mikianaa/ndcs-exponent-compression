import NDCSGeneral.RectangleTwo15Geometry
namespace NDCSGeneral
open NDCS Finset

theorem two15_caps {D : Finset ℕ} {a b : ℕ→ℤ}
    (hgt : ∀ d∈D,1<d) (hW : WeakLocal D a) (hb : ParityKeys D a b)
    (h3 : 3∈D) (h5 : 5∈D) (h10 : 10∈D) (h15 : 15∈D) (h30 : 30∈D)
    (hsame : b 15≡b 30 [ZMOD 5])
    (q : ℕ→ℕ) (P : ℕ) (hq : ∀ k<P,(q (k+2)).Prime ∧ 7≤q (k+2))
    (hinj : Set.InjOn (fun k=>q (k+2)) (Set.Iio P))
    (a₁ : Fin 2→Fin 3) (a₂ : Fin 3→Fin 5) (hi₁ : Function.Injective a₁) (hi₂ : Function.Injective a₂)
    (havoid₁ : ∀ l∈D.erase 2,half l=3 → residue 3 (by decide) (b l)∉Set.range a₁)
    (havoid₂ : ∀ l∈D.erase 2,half l=5 → residue 5 (by decide) (b l)∉Set.range a₂) :
    let J := surviving2 (D.erase 2) half b a₁ a₂
    RectangleCaps true (prefixBareSet J half q P 3) (prefixBareSet J half q P 5) (prefixBareSet J half q P 15) := by
  classical
  let J := surviving2 (D.erase 2) half b a₁ a₂
  let T₁ := prefixBareSet J half q P 3
  let T₂ := prefixBareSet J half q P 5
  let T₃ := prefixBareSet J half q P 15
  let A := (univ : Finset (Fin 2)).image a₁
  let B := (univ : Finset (Fin 3)).image a₂
  let z := residue 5 (by decide) (b 15)
  have hA : A.card=2 := by simp [A,card_image_of_injective _ hi₁]
  have hB : B.card=3 := by simp [B,card_image_of_injective _ hi₂]
  have hz : z∈B := (range_image_univ a₂ z).mpr (two15_five_digit_available hgt hW hb h5 h10 h15 a₂ hi₂ havoid₂)
  have hB' : (B.erase z).card=2 := by rw [card_erase_of_mem hz,hB]
  have hJ : J⊆D.erase 2 := filter_subset _ _
  have he3 : T₁=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hk',l,hl,he⟩ := (bare_mem_iff J q P 3 k).mp hk
    have hqk := hq k hk'
    have hn5 : ¬5∣half l := by
      rw [he]
      intro h
      rcases Nat.prime_five.dvd_mul.mp h with h|h
      · norm_num at h
      · have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hqk.1).mp h
        omega
    have hn3 : half l≠3 := by rw [he]; have := hqk.2; omega
    exact two15_three_only_absent hgt hW hb h3 h15 h30 hsame (hJ hl) hn3
      (by rw [he]; exact dvd_mul_right _ _) hn5
  obtain ⟨f₂,hf₂⟩ := bare_choose J q P 5
  obtain ⟨f₃,hf₃⟩ := bare_choose J q P 15
  let d₂ := fun k=>residue 5 (by decide) (b (f₂ k))
  let d₃ := fun k=>(residue 3 (by decide) (b (f₃ k)),residue 5 (by decide) (b (f₃ k)))
  have hd₂ : Set.InjOn d₂ ↑T₂ := bare_digit5_inj hgt hW hb q P hq hinj J hJ f₂ hf₂
  have hd₃ : Set.InjOn d₃ ↑T₃ := bare_digit15_inj hgt hW hb q P hq hinj J hJ f₃ hf₃
  have e₂ : T₂.image d₂⊆B.erase z := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨hk',_⟩ := (bare_mem_iff J q P 5 k).mp hk
    have he := (hf₂ k hk).2
    have h5' : 5∣half (f₂ k) := by rw [he]; exact dvd_mul_right _ _
    have h3' : ¬3∣half (f₂ k) := by
      rw [he]
      intro h
      rcases Nat.prime_three.dvd_mul.mp h with h|h
      · norm_num at h
      · have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hq k hk').1).mp h
        have := (hq k hk').2; omega
    apply mem_erase.mpr
    refine ⟨?_,?_⟩
    · intro h
      have hh : b 15≡b (f₂ k) [ZMOD 5] := (residue_eq_modEq (by decide : 0<5) _ _ h).symm
      exact weak35_no_five_without_three hgt hW hb (mem_erase.mpr ⟨by decide,h15⟩) (hJ (hf₂ k hk).1) (by decide) h5' h3' hh
    · exact (range_image_univ a₂ _).mpr (residue_range_of_survive5 (hf₂ k hk).1 h5')
  have e₃ : T₃.image d₃⊆A×ˢ(B.erase z) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    have he := (hf₃ k hk).2
    have h3' : 3∣half (f₃ k) := by rw [he]; exact (by decide : 3∣15).trans (dvd_mul_right _ _)
    have h5' : 5∣half (f₃ k) := by rw [he]; exact (by decide : 5∣15).trans (dvd_mul_right _ _)
    have hdiv : 15∣half (f₃ k) := by rw [he]; exact dvd_mul_right _ _
    have hJ' := (hf₃ k hk).1
    have hno3 : ¬ b (f₃ k)≡b 3 [ZMOD 3] := by
      intro h
      have heq := residue_eq_of_congruence (by decide : 0<3) h
      have hrange := residue_range_of_survive3 hJ' h3'
      rw [heq] at hrange
      exact havoid₁ 3 (mem_erase.mpr ⟨by decide,h3⟩) (by decide) hrange
    rw [mem_product]
    refine ⟨(range_image_univ a₁ _).mpr (residue_range_of_survive3 hJ' h3'),mem_erase.mpr ⟨?_,?_⟩⟩
    · intro h
      have hc5 : b (f₃ k)≡b 15 [ZMOD 5] := residue_eq_modEq (by decide : 0<5) _ _ h
      have hk' := (bare_mem_iff J q P 15 k).mp hk
      have hne15 : f₃ k≠15 := by
        intro hp
        rw [hp,show half 15=15 by decide] at he
        have := (hq k hk'.1).2
        omega
      have hne30 : f₃ k≠30 := by
        intro hp
        rw [hp,show half 30=15 by decide] at he
        have := (hq k hk'.1).2
        omega
      rcases (two15_ternary_exhaust hgt hW hb h3 h15 h30 hsame (b (f₃ k))).resolve_left hno3 with h3m|h3m
      · exact core15_separates hgt hW hb (mem_erase.mpr ⟨by decide,h15⟩) (hJ hJ') hne15.symm (by decide) hdiv
          (modEq3_5 h3m hc5).symm
      · exact core15_separates hgt hW hb (mem_erase.mpr ⟨by decide,h30⟩) (hJ hJ') hne30.symm (by decide) hdiv
          (modEq3_5 h3m (hc5.trans hsame)).symm
    · exact (range_image_univ a₂ _).mpr (residue_range_of_survive5 hJ' h5')
  have c₂ := card_le_card e₂
  have c₃ := card_le_card e₃
  rw [card_image_of_injOn hd₂,hB'] at c₂
  rw [card_image_of_injOn hd₃,card_product,hA,hB'] at c₃
  change RectangleCaps true T₁ T₂ T₃
  simp [RectangleCaps,he3,c₂,c₃]

end NDCSGeneral
