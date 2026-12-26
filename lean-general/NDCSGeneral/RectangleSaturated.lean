import NDCSGeneral.RectangleNumerical
import NDCSGeneral.RectangleRouting
import NDCSGeneral.LastThreeCases
namespace NDCSGeneral
open NDCS Finset
set_option maxHeartbeats 0
theorem doubled_five_saturated
    (hnum : RuleBound) (D : Finset ℕ) (a b : ℕ→ℤ)
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d) (hW : WeakLocal D a)
    (h2 : 2∈D) (h3 : 3∈D) (h6 : 6∉D) (h5 : 5∈D) (h10 : 10∈D)
    (hb : ParityKeys D a b) : ¬ Covers D a := by
  classical
  by_cases h15 : 15∈D
  · by_cases h30 : 30∈D
    · by_cases hsame : b 15≡b 30 [ZMOD 5]
      · exact rectangle_routed_noncover true (rectangle_numerical true) D a b hgt hsq hW h2 h3 h5 h10 hb ⟨h15,h30,hsame⟩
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
    · exact rectangle_routed_noncover false (rectangle_numerical false) D a b hgt hsq hW h2 h3 h5 h10 hb ⟨h15,h30⟩

theorem one3_saturated_exhaustion
    (hnum : RuleBound)
    (hmixA : MixedABranch) (hmixBC : MixedBCBranch)
    (D : Finset ℕ) (a b : ℕ → ℤ)
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D) (h3 : 3∈D) (h6 : 6∉D) (hb : ParityKeys D a b) :
    ¬ Covers D a := by
  classical
  obtain ⟨v,w,hv,hw,hvw⟩ := available3_two D b h6
  by_cases hA : ∃ p : ℕ,p.Prime ∧ APrime D b v p
  · obtain ⟨p,hp,hAv⟩ := hA
    have hAw : APrime D b w p := APrime_transfer hAv
    have hp5 := APrime_ge5 hgt hsq hp hAv
    by_cases hp5eq : p=5
    · subst p
      exact doubled_five_saturated hnum D a b hgt hsq hW h2 h3 h6 (APrime_five_mem hAv) (APrime_five_even hAv) hb
    have hp7 : 7≤p := by
      rcases prime_ge5_cases hp hp5 with h|h|h <;> omega
    by_cases hBv : ∃ r : ℕ,r.Prime ∧ BCPrime D b v r
    · obtain ⟨r,hr,hBr⟩ := hBv
      have hr5 := BCPrime_ge5 hgt hsq hr hBr
      by_cases hrp : r=p
      · subst r
        by_cases hBw : ∃ r : ℕ,r.Prime ∧ BCPrime D b w r
        · obtain ⟨r,hr,hBrw⟩ := hBw
          have hr5 := BCPrime_ge5 hgt hsq hr hBrw
          by_cases hrp : r=p
          · subst r
            rcases prime_ge5_cases hp hp5 with h|h|h
            · omega
            · subst p
              exact average7_weak_case_noncover D a b v w hgt hsq hW h2 hb hvw
                (by intro s; cases s <;> assumption)
                (by intro s; cases s <;> assumption)
                (by intro s; cases s <;> assumption)
            · exact large_centre_same_singletons_noncover D a b v p hp h hgt hsq hW h2 hb hv hAv hBr
          · exact general_two_stars_weak_case_noncover D a b w r p hr hp hr5 hp5 hrp hgt hsq hW h2 hb hw hAw
              (BCPrime_isB hgt hsq hBrw)
        · exact hmixA D a b w p hp hp7 hgt hsq hW h2 h6 hb hw hAw
            (fun r hr h => hBw ⟨r,hr,h⟩)
      · exact general_two_stars_weak_case_noncover D a b v r p hr hp hr5 hp5 hrp hgt hsq hW h2 hb hv hAv
          (BCPrime_isB hgt hsq hBr)
    · exact hmixA D a b v p hp hp7 hgt hsq hW h2 h6 hb hv hAv
        (fun r hr h => hBv ⟨r,hr,h⟩)
  · have hAv : NoAPrime D b v := fun p hp h=>hA ⟨p,hp,h⟩
    have hAw : NoAPrime D b w := noAPrime_transfer hAv
    have hno (u : ℤ) (hu : Available3 D b u) (ha : NoAPrime D b u) (hb' : NoBCPrime D b u) : ¬ Covers D a := by
      apply weak_no_extra_singleton_case_noncover D a b u hgt hsq hW h2 hb hu _ hnum
      intro d hd h hp
      rcases h with h|h
      · exact ha _ hp ⟨d,hd,h,rfl⟩
      · exact hb' _ hp ⟨d,hd,h,rfl⟩
    by_cases hBv : ∃ r : ℕ,r.Prime ∧ BCPrime D b v r
    · obtain ⟨p,hp,hBv⟩ := hBv
      by_cases hBw : ∃ r : ℕ,r.Prime ∧ BCPrime D b w r
      · obtain ⟨r,hr,hBw⟩ := hBw
        by_cases hpr : p=r
        · subst r
          exact same_BC_noA_cases_noncover D a b v w p hp hgt hsq hW h2 hb hv hvw hBv hBw (hAv p hp)
        · rcases lt_or_gt_of_ne hpr with hlt|hlt
          · exact hmixBC D a b v w p r hp hr (BCPrime_ge5 hgt hsq hp hBv) hlt hgt hsq hW h2 h6 hb hv hw hvw hAv hBv hBw
          · exact hmixBC D a b w v r p hr hp (BCPrime_ge5 hgt hsq hr hBw) hlt hgt hsq hW h2 h6 hb hw hv
              (fun h=>hvw h.symm) hAw hBw hBv
      · exact hno w hw hAw (fun r hr h=>hBw ⟨r,hr,h⟩)
    · exact hno v hv hAv (fun r hr h=>hBv ⟨r,hr,h⟩)

theorem weak_squarefree_of_mixed_seven
    (hs : MixedSevenSliceBranch) : WeakSquarefreeNoncoverage := by
  have hnum := all_six_rules_verified
  have hmixA := mixed_A_dispatch mixed_large_verified hs
  have hmixBC := mixed_BC_of_three_branches (mixed_large_BC_dispatch mixed_large_verified) (mixed_seven_BC_dispatch hs) single5_opposite_verified
  apply weak_noncoverage_of_saturated [2,3,5,7] (by decide)
  intro D a hgt hsq hW hsat hc
  have h2 := hsat 2 (by simp)
  have h4 : ∀ d∈D,¬4∣d := fun d hd=>not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  obtain ⟨b,hb,_,_,_⟩ := parity_weak_geometry D a hgt hW hc h2 h4
  by_cases h6 : 6∈D
  · exact doubled3_all_cases_noncover D a b hgt hsq hW h2 h6 hb hnum hc
  · exact one3_saturated_exhaustion hnum hmixA hmixBC D a b hgt hsq hW h2 (hsat 3 (by simp)) h6 hb hc

end NDCSGeneral
