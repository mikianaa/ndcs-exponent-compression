import NDCSGeneral.RectangleCapsGeometry
namespace NDCSGeneral
open NDCS Finset

theorem range_image_univ {α β : Type*} [Fintype α] [DecidableEq β] (f : α→β) (x : β) :
    x∈(univ : Finset α).image f ↔ x∈Set.range f := by simp

theorem no15_caps {D : Finset ℕ} {a b : ℕ→ℤ}
    (hgt : ∀ d∈D,1<d) (hW : WeakLocal D a) (hb : ParityKeys D a b)
    (q : ℕ→ℕ) (P : ℕ) (hq : ∀ k<P,(q (k+2)).Prime ∧ 7≤q (k+2))
    (hinj : Set.InjOn (fun k=>q (k+2)) (Set.Iio P))
    (a₁ : Fin 2→Fin 3) (a₂ : Fin 3→Fin 5) (hi₁ : Function.Injective a₁) (hi₂ : Function.Injective a₂) :
    let J := surviving2 (D.erase 2) half b a₁ a₂
    RectangleCaps false (prefixBareSet J half q P 3) (prefixBareSet J half q P 5) (prefixBareSet J half q P 15) := by
  classical
  let J := surviving2 (D.erase 2) half b a₁ a₂
  let T₁ := prefixBareSet J half q P 3
  let T₂ := prefixBareSet J half q P 5
  let T₃ := prefixBareSet J half q P 15
  let A := (univ : Finset (Fin 2)).image a₁
  let B := (univ : Finset (Fin 3)).image a₂
  have hA : A.card=2 := by simp [A,card_image_of_injective _ hi₁]
  have hB : B.card=3 := by simp [B,card_image_of_injective _ hi₂]
  have hJ : J⊆D.erase 2 := filter_subset _ _
  obtain ⟨f₁,hf₁⟩ := bare_choose J q P 3
  obtain ⟨f₂,hf₂⟩ := bare_choose J q P 5
  obtain ⟨f₃,hf₃⟩ := bare_choose J q P 15
  let d₁ := fun k=>residue 3 (by decide) (b (f₁ k))
  let d₂ := fun k=>residue 5 (by decide) (b (f₂ k))
  let d₃ := fun k=>(residue 3 (by decide) (b (f₃ k)),residue 5 (by decide) (b (f₃ k)))
  have hd₁ : Set.InjOn d₁ ↑T₁ := bare_digit3_inj hgt hW hb q P hq hinj J hJ f₁ hf₁
  have hd₂ : Set.InjOn d₂ ↑T₂ := bare_digit5_inj hgt hW hb q P hq hinj J hJ f₂ hf₂
  have hd₃ : Set.InjOn d₃ ↑T₃ := bare_digit15_inj hgt hW hb q P hq hinj J hJ f₃ hf₃
  have e₁ : T₁.image d₁⊆A := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    change residue 3 (by decide) (b (f₁ k))∈A
    rw [range_image_univ]
    exact residue_range_of_survive3 (hf₁ k hk).1 (by rw [(hf₁ k hk).2]; exact dvd_mul_right _ _)
  have e₂ : T₂.image d₂⊆B := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    change residue 5 (by decide) (b (f₂ k))∈B
    rw [range_image_univ]
    exact residue_range_of_survive5 (hf₂ k hk).1 (by rw [(hf₂ k hk).2]; exact dvd_mul_right _ _)
  have e₃ : T₃.image d₃⊆A×ˢB := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    rw [mem_product]
    constructor
    · change residue 3 (by decide) (b (f₃ k))∈A
      rw [range_image_univ]
      exact residue_range_of_survive3 (hf₃ k hk).1 (by rw [(hf₃ k hk).2]; exact (by decide : 3∣15).trans (dvd_mul_right _ _))
    · change residue 5 (by decide) (b (f₃ k))∈B
      rw [range_image_univ]
      exact residue_range_of_survive5 (hf₃ k hk).1 (by rw [(hf₃ k hk).2]; exact (by decide : 5∣15).trans (dvd_mul_right _ _))
  have c₁ := card_le_card e₁
  have c₂ := card_le_card e₂
  have c₃ := card_le_card e₃
  rw [card_image_of_injOn hd₁,hA] at c₁
  rw [card_image_of_injOn hd₂,hB] at c₂
  rw [card_image_of_injOn hd₃,card_product,hA,hB] at c₃
  change RectangleCaps false T₁ T₂ T₃
  unfold RectangleCaps
  simp only [Bool.false_eq_true,if_false]
  refine ⟨c₁,?_⟩
  by_cases h2 : T₂.card≤2
  · exact Or.inl ⟨h2,by omega⟩
  · have hcover : T₂.image d₂=B := by
      apply eq_of_subset_of_card_le e₂
      rw [card_image_of_injOn hd₂,hB]
      omega
    have hsub : T₃⊆T₂ := by
      intro k hk
      have h5 : (d₃ k).2∈B := (mem_product.mp (e₃ (mem_image_of_mem d₃ hk))).2
      rw [←hcover] at h5
      obtain ⟨j,hj,he⟩ := mem_image.mp h5
      by_cases hkj : k=j
      · simpa [hkj] using hj
      · have hk' := (bare_mem_iff J q P 15 k).mp hk
        have hj' := (bare_mem_iff J q P 5 j).mp hj
        have hdis := bare_rectangle_disjoint hgt hW hb (hJ (hf₂ j hj).1) (hJ (hf₃ k hk).1)
          (hq j hj'.1).1 (hq k hk'.1).1 (hq j hj'.1).2 (hq k hk'.1).2
          (fun h=>hkj (hinj hj'.1 hk'.1 h).symm) (by decide : 5∣15) (by decide : 15∣15)
          (by decide) (by decide) (hf₂ j hj).2 (hf₃ k hk).2 (by decide)
        exact (hdis (by simpa using residue_eq_modEq (by decide : 0<5) _ _ he)).elim
    exact Or.inr ⟨c₂,(card_le_card hsub).trans c₂⟩

end NDCSGeneral
