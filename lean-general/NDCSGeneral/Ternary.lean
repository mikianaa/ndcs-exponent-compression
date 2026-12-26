/- Adapted from NDCS, Copyright (c) 2026 Yu Hashimoto; see LICENSE-upstream-NDCS.txt. -/
import NDCSGeneral.Parity
import NDCSGeneral.ShortRules
import NDCS.TernarySlice

namespace NDCSGeneral
open NDCS Finset

/-- Removing the prime 3 does not affect the large-prime rank. -/
theorem rank_red_three (m : ℕ) (hm : 0 < m) :
    rankAboveFive (red 3 m) = rankAboveFive m := by
  by_cases h : 3 ∣ m
  · obtain ⟨k, hk⟩ := h
    have hk0 : k ≠ 0 := by intro h; simp [h] at hk; omega
    have hr : red 3 m = k := by
      simp [red, hk, Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]
    rw [hr, hk]
    unfold rankAboveFive
    rw [Nat.primeFactors_mul (by decide : (3:ℕ) ≠ 0) hk0, Nat.prime_three.primeFactors, filter_union]
    norm_num [Finset.filter_singleton]
  · simp [red, h]

/-- The rank of an odd-side modulus is bounded by the size of the support
    remaining after stripping 3. -/
theorem rank_le_residual_card (m : ℕ) (hm : 0 < m) :
    rankAboveFive m ≤ (red 3 m).primeFactors.card := by
  rw [← rank_red_three m hm]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Nontrivial gcd gives a shared prime. -/
theorem supports_meet_of_gcd {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hg : 1 < Nat.gcd m n) :
    ((m.primeFactors) ∩ (n.primeFactors)).Nonempty := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd m n ≠ 1)
  refine ⟨p, mem_inter.mpr ⟨?_, ?_⟩⟩
  · exact Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left m n), by omega⟩
  · exact Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_right m n), by omega⟩

/-- If both projected odd moduli contain 3 and agree on the slice,
    their residual gcd is nontrivial whenever a residual support is short. -/
theorem ternary_short_gcd {D : Finset ℕ} {a b : ℕ → ℤ}
    (hgt : ∀ d ∈ D, 1 < d) (hW : WeakLocal D a)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d)
    (hb : ∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2 + 1 + 2*t))
    {d e : ℕ} (hd : d ∈ D.erase 2) (he : e ∈ D.erase 2) (hne : d ≠ e)
    (hd3 : 3 ∣ half d) (he3 : 3 ∣ half e)
    {v : ℤ} (hdv : b d ≡ v [ZMOD 3]) (hev : b e ≡ v [ZMOD 3])
    (hr : min (rankAboveFive (half d)) (rankAboveFive (half e)) ≤ 3) :
    1 < Nat.gcd (red 3 (half d)) (red 3 (half e)) := by
  have hdpos := (half_odd_gt d (hgt d (mem_erase.mp hd).2) (mem_erase.mp hd).1 (h4 d (mem_erase.mp hd).2)).2
  obtain ⟨m, hm⟩ := hd3
  obtain ⟨n, hn⟩ := he3
  have hmpos : 0 < m := by omega
  have hrd : red 3 (half d) = m := by simp [red, hm, Nat.mul_div_cancel_left m (by norm_num : 0 < 3)]
  have hre : red 3 (half e) = n := by simp [red, hn, Nat.mul_div_cancel_left n (by norm_num : 0 < 3)]
  rw [hrd, hre]
  by_contra h
  have hg : Nat.gcd m n = 1 := by
    have := Nat.gcd_pos_of_pos_left n hmpos
    omega
  have h3 : Nat.gcd (half d) (half e) = 3 := by rw [hm, hn, Nat.gcd_mul_left, hg]
  have hsep := odd_projected_separated hgt hW hb hd he hne (by rw [h3]; decide)
    (by rw [h3]; decide) hr
  obtain ⟨t, ht⟩ := (classes_meet_iff (b d) (b e) (half d) (half e)).2 (by
    rw [h3]
    exact_mod_cast (hdv.trans hev.symm))
  exact hsep t ht

/-- All even sources other than 6 must contain 3 in the projected
    modulus whenever the source 6 is present. -/
theorem weak_doubled_contain_three {D : Finset ℕ} {a : ℕ → ℤ}
    (hgt : ∀ d ∈ D, 1 < d) (hW : WeakLocal D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) (h6 : 6 ∈ D)
    {d : ℕ} (hd : d ∈ D.erase 2) (hne : d ≠ 6) (hd2 : 2 ∣ d) :
    3 ∣ half d := by
  have h6E : 6 ∈ D.erase 2 := mem_erase.mpr ⟨by decide, h6⟩
  have hr : rankAboveFive (half 6) = 0 := by
    have hh : half 6 = 3 := by decide
    rw [hh]
    unfold rankAboveFive
    rw [Nat.prime_three.primeFactors]
    norm_num [Finset.filter_singleton]
  have hg := short_even_sources_gcd_half hgt hW h2 h4 h6E hd hne.symm (by decide) hd2
    (by rw [hr]; simp)
  have hh : half 6 = 3 := by decide
  rw [hh] at hg
  rcases Nat.coprime_or_dvd_of_prime Nat.prime_three (half d) with h | h
  · rw [Nat.Coprime] at h
    omega
  · exact h


/-- Each of the four lists is injective on the residual moduli, under
    the parity multiplicity condition alone. -/
theorem weak_list_injective (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ)
    (hmult : ∀ d ∈ D.erase 2, ∀ e ∈ D.erase 2, d ≠ e →
        half d = half e → (2 ∣ d ↔ ¬ 2 ∣ e)) :
    ∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e →
      ((InBase D d ∧ InBase D e) ∨ (InA D d ∧ InA D e) ∨
        (InB D b v d ∧ InB D b v e) ∨ (InC D b v d ∧ InC D b v e)) →
      red 3 (half d) ≠ red 3 (half e) := by
  classical
  have hsl : ∀ d ∈ slice D b v, d ∈ D.erase 2 := fun d hd => by
    simp only [slice, mem_filter] at hd; exact hd.1
  have hred : ∀ d, ¬ 3 ∣ half d → red 3 (half d) = half d := fun d h => by simp [red, h]
  have hhalf_odd : ∀ d, ¬ 2 ∣ d → half d = d := fun d h => by simp [half, h]
  -- Two distinct members with the same projected modulus: one odd, one doubled, and the
  -- doubled one projects onto the odd one.
  have hpair : ∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e → half d = half e →
      (¬ 2 ∣ d ∧ 2 ∣ e ∧ half e = d) ∨ (2 ∣ d ∧ ¬ 2 ∣ e ∧ half d = e) := by
    intro d hd e he hde hh
    have hm := hmult d (hsl d hd) e (hsl e he) hde hh
    by_cases h2d : 2 ∣ d
    · have h2e : ¬ 2 ∣ e := hm.1 h2d
      exact Or.inr ⟨h2d, h2e, by rw [hh, hhalf_odd e h2e]⟩
    · have h2e : 2 ∣ e := by by_contra h; exact h2d (hm.2 h)
      exact Or.inl ⟨h2d, h2e, by rw [← hh, hhalf_odd d h2d]⟩
  have hD : ∀ d ∈ slice D b v, d ∈ D := fun d hd => (mem_erase.1 (hsl d hd)).2
  intro d hd e he hde hlist heq
  rcases hlist with ⟨hd', he'⟩ | ⟨hd', he'⟩ | ⟨hd', he'⟩ | ⟨hd', he'⟩
  · -- base list
    have hh : half d = half e := red3_inj (by simp [hd'.1, he'.1]) heq
    rcases hpair d hd e he hde hh with ⟨-, h2e, he2⟩ | ⟨h2d, -, hd2⟩
    · exact he'.2.elim (fun h => h h2e) (fun h => h (he2 ▸ hD d hd))
    · exact hd'.2.elim (fun h => h h2d) (fun h => h (hd2 ▸ hD e he))
  · -- list `A`: both doubled
    exact hde (same_list_inj (by simp [hd'.2.1, he'.2.1]) (by simp [hd'.1, he'.1]) heq)
  · -- list `B`
    have hh : half d = half e := red3_inj (by simp [hd'.1, he'.1]) heq
    rcases hpair d hd e he hde hh with ⟨-, h2e, he2⟩ | ⟨h2d, -, hd2⟩
    · exact he'.2.2.elim (fun h => h h2e) (fun h => h ⟨he2 ▸ hD d hd, he2 ▸ hd'.2.1⟩)
    · exact hd'.2.2.elim (fun h => h h2d) (fun h => h ⟨hd2 ▸ hD e he, hd2 ▸ he'.2.1⟩)
  · -- list `C`: both doubled
    exact hde (same_list_inj (by simp [hd'.2.1, he'.2.1]) (by simp [hd'.1, he'.1]) heq)

/-- Slicing preserves coverage and produces four individually injective
    lists. Their small-support intersection properties follow from the
    weaker pair restriction, not from an unjustified ND hypothesis. -/
theorem weak_ternary_lists (D : Finset ℕ) (a : ℕ → ℤ)
    (hgt : ∀ d ∈ D, 1 < d) (hW : WeakLocal D a) (hc : Covers D a)
    (h2 : 2 ∈ D) (h4 : ∀ d ∈ D, ¬ 4 ∣ d) :
    ∃ b : ℕ → ℤ,
      (∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2 + 1 + 2*t)) ∧
      ∀ v : ℤ, ∃ b' : ℕ → ℤ,
        (∀ d ∈ slice D b v, ∀ t : ℤ, InClass (b' d) (red 3 (half d)) t ↔
          InClass (b d) (half d) (v + 3*t)) ∧
        CoversFam (slice D b v) (fun d => red 3 (half d)) b' ∧
        (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e →
          ((InBase D d ∧ InBase D e) ∨ (InA D d ∧ InA D e) ∨
            (InB D b v d ∧ InB D b v e) ∨ (InC D b v d ∧ InC D b v e)) →
          red 3 (half d) ≠ red 3 (half e)) ∧
        (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e → InA D d → InA D e →
          min (rankAboveFive (half d)) (rankAboveFive (half e)) ≤ 3 →
          1 < Nat.gcd (red 3 (half d)) (red 3 (half e))) ∧
        (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e →
          (InB D b v d ∨ InC D b v d) → (InB D b v e ∨ InC D b v e) →
          min (rankAboveFive (half d)) (rankAboveFive (half e)) ≤ 3 →
          1 < Nat.gcd (red 3 (half d)) (red 3 (half e))) := by
  classical
  obtain ⟨b, hb, hcov, hodd, hmult⟩ := parity_weak_geometry D a hgt hW hc h2 h4
  refine ⟨b, hb, fun v => ?_⟩
  obtain ⟨b', -, hb', hcov'⟩ := fibre_geometry (D.erase 2) half b hcov 3 Nat.prime_three v
  have hsl : ∀ d ∈ slice D b v, d ∈ D.erase 2 := fun d hd => by
    simp only [slice, mem_filter] at hd
    exact hd.1
  refine ⟨b', ?_, ?_, weak_list_injective D b v hmult, ?_, ?_⟩
  · intro d hd t
    exact hb' d (by simpa [slice] using hd) t
  · simpa [slice] using hcov'
  · intro d hd e he hne hAd hAe hr
    simp only [red, hAd.1, hAe.1, if_false]
    exact short_even_sources_gcd_half hgt hW h2 h4 (hsl d hd) (hsl e he) hne hAd.2.1 hAe.2.1 hr
  · intro d hd e he hne hBd hBe hr
    have h3d : 3 ∣ half d ∧ b d ≡ v [ZMOD 3] := by
      rcases hBd with h | h
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨h.1, h.2.2.1⟩
    have h3e : 3 ∣ half e ∧ b e ≡ v [ZMOD 3] := by
      rcases hBe with h | h
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨h.1, h.2.2.1⟩
    exact ternary_short_gcd hgt hW h4 hb (hsl d hd) (hsl e he) hne h3d.1 h3e.1 h3d.2 h3e.2 hr

/-- A doubled 3-multiple meets every doubled 3-free modulus
    subject to the rank bound, even if its copies lie in different slices. -/
theorem weak_cross_doubled {D : Finset ℕ} {a : ℕ → ℤ}
    (hgt : ∀ d ∈ D, 1 < d) (hW : WeakLocal D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d)
    {d e : ℕ} (hd : d ∈ D.erase 2) (he : e ∈ D.erase 2)
    (hd2 : 2 ∣ d) (he2 : 2 ∣ e) (hd3 : 3 ∣ half d) (he3 : ¬ 3 ∣ half e)
    (hr : min (rankAboveFive (half d)) (rankAboveFive (half e)) ≤ 3) :
    1 < Nat.gcd (red 3 (half d)) (red 3 (half e)) := by
  have hne : d ≠ e := fun h => he3 (h ▸ hd3)
  have hg := short_even_sources_gcd_half hgt hW h2 h4 hd he hne hd2 he2 hr
  obtain ⟨k, hk⟩ := hd3
  have hrd : red 3 (half d) = k := by
    simp [red, hk, Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]
  rw [hrd, show red 3 (half e) = half e by simp [red, he3]]
  rw [hk] at hg
  have hcop : Nat.Coprime 3 (half e) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 he3
  rwa [Nat.Coprime.gcd_mul_left_cancel k hcop] at hg

/-- In each ternary slice every C-support also occurs in B. -/
theorem weak_C_support_in_B {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ}
    (hgt : ∀ d ∈ D, 1 < d) (h4 : ∀ d ∈ D, ¬ 4 ∣ d)
    {d : ℕ} (hd : d ∈ slice D b v) (hC : InC D b v d) :
    ∃ e ∈ slice D b v, InB D b v e ∧ red 3 (half e) = red 3 (half d) := by
  classical
  have hdE : d ∈ D.erase 2 := by
    simp only [slice, mem_filter] at hd
    exact hd.1
  have ho := half_odd_gt d (hgt d (mem_erase.mp hdE).2) (mem_erase.mp hdE).1 (h4 d (mem_erase.mp hdE).2)
  have he : half (half d) = half d := by unfold half; exact if_neg ho.1
  have hne : half d ≠ 2 := fun h => ho.1 (h ▸ dvd_rfl)
  have hdD : half d ∈ D := hC.2.2.2.1
  have hdv : b (half d) ≡ v [ZMOD 3] := hC.2.2.2.2
  refine ⟨half d, ?_, ?_, by rw [he]⟩
  · simp only [slice, mem_filter, mem_erase]
    exact ⟨⟨hne, hdD⟩, Or.inr hdv⟩
  · unfold InB
    rw [he]
    exact ⟨hC.1, hdv, Or.inl ho.1⟩

/-- An abstract bridge from short-gcd conditions on indexed moduli
    to property (H) on their finite family of supports.  Positivity and
    modulus > 1 handle repeated supports and self-comparison explicitly. -/
theorem shortIntersecting_of_short_gcd {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (n : ι → ℕ)
    (hgt : ∀ i ∈ I, 1 < n i)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (n i).primeFactors.card ≤ 3 →
      1 < Nat.gcd (n i) (n j)) :
    ShortIntersecting (I.image (fun i => (n i).primeFactors)) := by
  intro A hA B hB hshort
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hB
  have hni := hgt i hi
  have hnj := hgt j hj
  apply supports_meet_of_gcd (by omega : 0 < n i) (by omega : 0 < n j)
  by_cases hij : i = j
  · subst j
    simpa using hni
  · exact h i hi j hj hij hshort

/-- Convert the checked slice gcd conclusions into the precise property
    (H) used by the six-rule comparison, once the slice avoids modulus 1. -/
theorem slice_short_supports (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ)
    [DecidablePred (InA D)] [DecidablePred (fun d => InB D b v d ∨ InC D b v d)]
    (hpos : ∀ d ∈ slice D b v, 0 < half d)
    (hne1 : ∀ d ∈ slice D b v, 1 < red 3 (half d))
    (hA : ∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e →
      InA D d → InA D e → min (rankAboveFive (half d)) (rankAboveFive (half e)) ≤ 3 →
      1 < Nat.gcd (red 3 (half d)) (red 3 (half e)))
    (hBC : ∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e →
      (InB D b v d ∨ InC D b v d) → (InB D b v e ∨ InC D b v e) →
      min (rankAboveFive (half d)) (rankAboveFive (half e)) ≤ 3 →
      1 < Nat.gcd (red 3 (half d)) (red 3 (half e))) :
    ShortIntersecting ((slice D b v).filter (InA D) |>.image (fun d => (red 3 (half d)).primeFactors)) ∧
    ShortIntersecting ((slice D b v).filter (fun d => InB D b v d ∨ InC D b v d) |>.image
      (fun d => (red 3 (half d)).primeFactors)) := by
  constructor
  · intro A hA' B hB' hs
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hA'
    obtain ⟨e, he, rfl⟩ := mem_image.mp hB'
    have hd' := mem_filter.mp hd
    have he' := mem_filter.mp he
    have hp := hne1 d hd'.1
    have hq := hne1 e he'.1
    apply supports_meet_of_gcd (by omega : 0 < red 3 (half d)) (by omega : 0 < red 3 (half e))
    by_cases hde : d = e
    · subst e
      simpa using hp
    · exact hA d hd'.1 e he'.1 hde hd'.2 he'.2
        (le_trans (min_le_left _ _) (le_trans (rank_le_residual_card _ (hpos d hd'.1)) hs))
  · intro A hA' B hB' hs
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hA'
    obtain ⟨e, he, rfl⟩ := mem_image.mp hB'
    have hd' := mem_filter.mp hd
    have he' := mem_filter.mp he
    have hp := hne1 d hd'.1
    have hq := hne1 e he'.1
    apply supports_meet_of_gcd (by omega : 0 < red 3 (half d)) (by omega : 0 < red 3 (half e))
    by_cases hde : d = e
    · subst e
      simpa using hp
    · exact hBC d hd'.1 e he'.1 hde hd'.2 he'.2
        (le_trans (min_le_left _ _) (le_trans (rank_le_residual_card _ (hpos d hd'.1)) hs))

/-- When 6 is present, the second-copy list A is empty in every slice. -/
theorem weak_A_empty_of_six {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (hgt : ∀ d ∈ D, 1 < d) (hW : WeakLocal D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) (h6 : 6 ∈ D)
    {d : ℕ} (hd : d ∈ slice D b v) : ¬ InA D d := by
  intro hA
  have hdE : d ∈ D.erase 2 := by
    simp only [slice, mem_filter] at hd
    exact hd.1
  by_cases hd6 : d = 6
  · subst d
    exact hA.1 (by decide)
  · exact hA.1 (weak_doubled_contain_three hgt hW h2 h4 h6 hdE hd6 hA.2.1)

end NDCSGeneral
