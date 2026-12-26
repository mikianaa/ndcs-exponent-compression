import NDCSGeneral.GlobalCaseReduction
import NDCSGeneral.Weak35Centre7
import NDCSGeneral.Weak35LargeCentre
import NDCSGeneral.Weak35RuleRouting
namespace NDCSGeneral
open NDCS Finset

def NoFifteenBranch : Prop :=
  ∀ (D : Finset ℕ) (a b : ℕ → ℤ),
  (∀ d∈D,1<d) → (∀ d∈D,Squarefree d) → WeakLocal D a →
  2∈D → 6∉D → 5∈D → 10∈D →
  ParityKeys D a b → 15∉D → 30∉D → ¬ Covers D a

def DoubleFifteenSameDigitBranch : Prop :=
  ∀ (D : Finset ℕ) (a b : ℕ → ℤ),
  (∀ d∈D,1<d) → (∀ d∈D,Squarefree d) → WeakLocal D a →
  2∈D → 6∉D → 5∈D → 10∈D →
  ParityKeys D a b → 15∈D → 30∈D →
  b 15≡b 30 [ZMOD 5] → ¬ Covers D a

theorem half_fifteen_cases {d : ℕ} (h : half d=15) : d=15 ∨ d=30 := by
  unfold half at h
  split_ifs at h with hd
  · obtain ⟨m,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left m two_pos] at h
    exact Or.inr (by omega)
  · exact Or.inl h

theorem proj35_prime_ge7 {D : Finset ℕ}
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    {d : ℕ} (hd : d∈D.erase 2) (hp : (proj35R d).Prime) : 7≤proj35R d := by
  obtain ⟨hne,hdD⟩ := mem_erase.mp hd
  have h4 := not_sq_dvd_of_squarefree Nat.prime_two (hsq d hdD)
  have hh := half_odd_gt d (hgt d hdD) hne h4
  have hcop := proj35R_shape (hsq d hdD) hh.1
  have h2 := hp.two_le
  by_contra! hn
  rcases (show proj35R d=2 ∨ proj35R d=3 ∨ proj35R d=4 ∨ proj35R d=5 ∨ proj35R d=6 by omega)
    with h|h|h|h|h
  · rw [h] at hcop; exact hcop.1 (by decide)
  · rw [h] at hcop; exact hcop.2.1 (by decide)
  · rw [h] at hcop; exact hcop.1 (by decide)
  · rw [h] at hcop; exact hcop.2.2 (by decide)
  · rw [h] at hcop; exact hcop.1 (by decide)

theorem single_fifteen_digit_noncover
    (hnum : RuleBound) (D : Finset ℕ) (a b : ℕ → ℤ) (w u : ℤ)
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D) (h10 : 10∈D)
    (hb : ParityKeys D a b) (hw : Available3 D b w)
    (h15 : ∃ d∈D.erase 2, half d=15 ∧ b d≡u [ZMOD 5])
    (havoid : ∀ d∈D.erase 2, half d=15 → b d≡u [ZMOD 5] → ¬ b d≡w [ZMOD 3]) :
    ¬ Covers D a := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ ∃ d∈D.erase 2, 3∣half d ∧ proj35R d=p ∧ b d≡w [ZMOD 3] ∧
      (5∣half d → b d≡u [ZMOD 5])
  · obtain ⟨p,hp,hex⟩ := h
    have hcopy := hex
    obtain ⟨d,hd,_,hm,_,_⟩ := hcopy
    have hp7 := hm ▸ proj35_prime_ge7 hgt hsq hd (hm.symm ▸ hp)
    rcases prime_ge5_cases hp (by omega) with h|h|h
    · omega
    · rw [h] at hex
      exact weak35_centre7_noncover D a b w u hgt hsq hW h2 h10 hb hw h15 havoid hex
    · exact weak35_large_centre_noncover D a b w u p hp h hgt hsq hW h2 h10 hb hw h15 havoid hex
  · apply weak35_no_extra_singleton_noncover D a b w u hgt hsq hW h2 h10 hb hw h15 havoid _ hnum
    intro d hd h3 hmod h5 hp
    exact h ⟨_,hp,d,hd,h3,rfl,hmod,h5⟩

theorem doubled_five_of_two_rectangles
    (hnum : RuleBound) (hno : NoFifteenBranch) (htwo : DoubleFifteenSameDigitBranch) :
    DoubledFiveBranch := by
  intro D a b hgt hsq hW h2 h6 h5 h10 hb
  classical
  by_cases h15 : 15∈D
  · by_cases h30 : 30∈D
    · by_cases hsame : b 15≡b 30 [ZMOD 5]
      · exact htwo D a b hgt hsq hW h2 h6 h5 h10 hb h15 h30 hsame
      · obtain ⟨v,w,hv,hw,hvw⟩ := available3_two D b h6
        have hChoose : ∀ z : ℤ, ∃ x : ℤ, Available3 D b x ∧ ¬z≡x [ZMOD 3] := by
          intro z
          by_cases hz : z≡v [ZMOD 3]
          · exact ⟨w,hw,fun h=>hvw (hz.symm.trans h)⟩
          · exact ⟨v,hv,hz⟩
        obtain ⟨x,hx,hx15⟩ := hChoose (b 15)
        apply single_fifteen_digit_noncover hnum D a b x (b 15) hgt hsq hW h2 h10 hb hx
          ⟨15,mem_erase.mpr ⟨by decide,h15⟩,by decide,Int.ModEq.refl _⟩
        intro d hd hm hmod
        rcases half_fifteen_cases hm with rfl|rfl
        · exact hx15
        · exact (hsame hmod.symm).elim
    · obtain ⟨v,w,hv,hw,hvw⟩ := available3_two D b h6
      have hChoose : ∃ x : ℤ, Available3 D b x ∧ ¬b 15≡x [ZMOD 3] := by
        by_cases hz : b 15≡v [ZMOD 3]
        · exact ⟨w,hw,fun h=>hvw (hz.symm.trans h)⟩
        · exact ⟨v,hv,hz⟩
      obtain ⟨x,hx,hx15⟩ := hChoose
      apply single_fifteen_digit_noncover hnum D a b x (b 15) hgt hsq hW h2 h10 hb hx
        ⟨15,mem_erase.mpr ⟨by decide,h15⟩,by decide,Int.ModEq.refl _⟩
      intro d hd hm hmod
      rcases half_fifteen_cases hm with rfl|rfl
      · exact hx15
      · exact (h30 (mem_erase.mp hd).2).elim
  · by_cases h30 : 30∈D
    · obtain ⟨v,w,hv,hw,hvw⟩ := available3_two D b h6
      have hChoose : ∃ x : ℤ, Available3 D b x ∧ ¬b 30≡x [ZMOD 3] := by
        by_cases hz : b 30≡v [ZMOD 3]
        · exact ⟨w,hw,fun h=>hvw (hz.symm.trans h)⟩
        · exact ⟨v,hv,hz⟩
      obtain ⟨x,hx,hx30⟩ := hChoose
      apply single_fifteen_digit_noncover hnum D a b x (b 30) hgt hsq hW h2 h10 hb hx
        ⟨30,mem_erase.mpr ⟨by decide,h30⟩,by decide,Int.ModEq.refl _⟩
      intro d hd hm hmod
      rcases half_fifteen_cases hm with rfl|rfl
      · exact (h15 (mem_erase.mp hd).2).elim
      · exact hx30
    · exact hno D a b hgt hsq hW h2 h6 h5 h10 hb h15 h30

end NDCSGeneral
