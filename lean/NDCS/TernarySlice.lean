/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 3: the ternary slice and the lists `A`, `B`, `C`

After the parity restriction every class has an odd modulus `half d`, occurring at most twice: once
from an odd modulus `d` (a *first copy*) and once from a doubled modulus `2 d` (a *second copy*).
Now restrict further to a ternary digit `v`, i.e. `t = v + 3 s`. The surviving classes split into
four lists (paper, Section 3, "If 3 is single"):

* **base**: first copies of moduli prime to `3`;
* **A**: second copies of moduli prime to `3`;
* **B**: first copies of moduli `3 d` whose class lies in the slice;
* **C**: second copies of moduli `3 d` whose class lies in the slice.

We prove: the four lists cover the slice and form an ND indexed family; each list has distinct
moduli; the supports in `A` pairwise intersect, as do those in `B ∪ C`; every support in `C` meets
every support in `A`; and when the exponent of `3` is at most one, all moduli are prime to `6`.
If the slice avoids the classes of the moduli `3` and `6`, all moduli exceed one.
-/
import NDCS.NormalForm

namespace NDCS

open Finset

/-- The classes surviving on the ternary slice `v` (after the parity restriction). -/
noncomputable def slice (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) : Finset ℕ :=
  open Classical in (D.erase 2).filter (fun d => ¬ 3 ∣ half d ∨ b d ≡ v [ZMOD 3])

/-- Base list: one copy of each modulus prime to `3`, the first copy (from an odd `d`) when it
exists, otherwise the only (doubled) copy. -/
def InBase (D : Finset ℕ) (d : ℕ) : Prop := ¬ 3 ∣ half d ∧ (¬ 2 ∣ d ∨ half d ∉ D)
/-- List `A`: the second copy of a modulus prime to `3` that has two copies. -/
def InA (D : Finset ℕ) (d : ℕ) : Prop := ¬ 3 ∣ half d ∧ 2 ∣ d ∧ half d ∈ D
/-- List `B`: one copy on the slice of each modulus `3 d` that meets the slice, the first copy when
both copies lie on the slice. -/
def InB (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (d : ℕ) : Prop :=
  3 ∣ half d ∧ b d ≡ v [ZMOD 3] ∧ (¬ 2 ∣ d ∨ ¬ (half d ∈ D ∧ b (half d) ≡ v [ZMOD 3]))
/-- List `C`: the second copy of a modulus `3 d` both of whose copies lie on the slice. -/
def InC (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (d : ℕ) : Prop :=
  3 ∣ half d ∧ 2 ∣ d ∧ b d ≡ v [ZMOD 3] ∧ half d ∈ D ∧ b (half d) ≡ v [ZMOD 3]

/-- The slice is the union of the four lists. -/
theorem slice_lists (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) :
    ∀ d ∈ slice D b v, InBase D d ∨ InA D d ∨ InB D b v d ∨ InC D b v d := by
  intro d hd
  classical
  simp only [slice, mem_filter] at hd
  unfold InBase InA InB InC
  by_cases h3 : 3 ∣ half d <;> by_cases h2 : 2 ∣ d <;> by_cases hD : half d ∈ D <;>
    by_cases hb : b (half d) ≡ v [ZMOD 3] <;> simp_all

/-- Reduction by `3` is injective on moduli with the same divisibility by `3`. -/
theorem red3_inj {x y : ℕ} (h3 : 3 ∣ x ↔ 3 ∣ y) (h : red 3 x = red 3 y) : x = y := by
  unfold red at h
  by_cases hx : 3 ∣ x
  · have hy := h3.1 hx
    simp only [hx, hy, if_true] at h
    obtain ⟨k, rfl⟩ := hx; obtain ⟨k', rfl⟩ := hy; omega
  · have hy : ¬ 3 ∣ y := fun hy => hx (h3.2 hy)
    simpa [hx, hy] using h

/-- Two members of the same parity with the same reduced modulus coincide. -/
theorem same_list_inj {d e : ℕ} (h2 : 2 ∣ d ↔ 2 ∣ e) (h3 : 3 ∣ half d ↔ 3 ∣ half e)
    (h : red 3 (half d) = red 3 (half e)) : d = e := by
  have hh : half d = half e := red3_inj h3 h
  unfold half at hh
  by_cases hd : 2 ∣ d
  · have he := h2.1 hd
    simp only [hd, he, if_true] at hh
    obtain ⟨k, rfl⟩ := hd; obtain ⟨k', rfl⟩ := he; omega
  · have he : ¬ 2 ∣ e := fun he => hd (h2.2 he)
    simpa [hd, he] using hh

/-- **The ternary slice.** -/
theorem ternary_slice (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) :
    ∃ b : ℕ → ℤ,
      (∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2 + 1 + 2 * t)) ∧
      ∀ v : ℤ, ∃ b' : ℕ → ℤ,
        -- the slice family
        (∀ d ∈ slice D b v, ∀ s : ℤ,
          InClass (b' d) (red 3 (half d)) s ↔ InClass (b d) (half d) (v + 3 * s)) ∧
        IsNDFam (slice D b v) (fun d => red 3 (half d)) b' ∧
        CoversFam (slice D b v) (fun d => red 3 (half d)) b' ∧
        -- each list has distinct moduli
        (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e →
          ((InBase D d ∧ InBase D e) ∨ (InA D d ∧ InA D e) ∨ (InB D b v d ∧ InB D b v e) ∨
            (InC D b v d ∧ InC D b v e)) → red 3 (half d) ≠ red 3 (half e)) ∧
        -- supports in `A` pairwise intersect
        (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e → InA D d → InA D e →
          1 < Nat.gcd (red 3 (half d)) (red 3 (half e))) ∧
        -- supports in `B ∪ C` pairwise intersect
        (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e → (InB D b v d ∨ InC D b v d) →
          (InB D b v e ∨ InC D b v e) → 1 < Nat.gcd (red 3 (half d)) (red 3 (half e))) ∧
        -- every support in `C` meets every support in `A`
        (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, InC D b v d → InA D e →
          1 < Nat.gcd (red 3 (half d)) (red 3 (half e))) := by
  classical
  obtain ⟨b, hb, hND, hcov, hodd, hmult, hshare⟩ := parity_restriction D a hN h2 h4
  refine ⟨b, hb, fun v => ?_⟩
  have hpos : ∀ d ∈ D.erase 2, 0 < half d := fun d hd => by have := (hodd d hd).2; omega
  obtain ⟨b', -, hb', hND', hcov', hBC⟩ :=
    fibre_restriction (D.erase 2) half b hND hcov hpos 3 Nat.prime_three v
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
  -- Shared-prime argument for a doubled `3 k` against a doubled modulus prime to `3`.
  have hcancel : ∀ d e : ℕ, 3 ∣ half d → ¬ 3 ∣ half e → 1 < Nat.gcd (half d) (half e) →
      1 < Nat.gcd (red 3 (half d)) (red 3 (half e)) := by
    intro d e h3d h3e hg
    obtain ⟨k, hk⟩ := h3d
    have hrd : red 3 (half d) = k := by
      simp [red, hk, Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]
    rw [hrd, hred e h3e]
    rw [hk] at hg
    have hcop : Nat.Coprime 3 (half e) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3e
    rwa [Nat.Coprime.gcd_mul_left_cancel k hcop] at hg
  refine ⟨b', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd s; exact hb' d (by simpa [slice] using hd) s
  · simpa [slice] using hND'
  · simpa [slice] using hcov'
  · intro d hd e he hde hlist heq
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
  · intro d hd e he hde hAd hAe
    rw [hred d hAd.1, hred e hAe.1]
    exact hshare d (hsl d hd) e (hsl e he) hde hAd.2.1 hAe.2.1
  · intro d hd e he hde hd' he'
    have h3d : 3 ∣ half d ∧ b d ≡ v [ZMOD 3] := by
      rcases hd' with h | h
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨h.1, h.2.2.1⟩
    have h3e : 3 ∣ half e ∧ b e ≡ v [ZMOD 3] := by
      rcases he' with h | h
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨h.1, h.2.2.1⟩
    exact hBC d (hsl d hd) e (hsl e he) hde h3d.1 h3e.1 h3d.2 h3e.2
  · intro d hd e he hCd hAe
    have hde : d ≠ e := fun h => hAe.1 (h ▸ hCd.1)
    exact hcancel d e hCd.1 hAe.1 (hshare d (hsl d hd) e (hsl e he) hde hCd.2.1 hAe.2.1)

/-- When no modulus is divisible by `9`, every modulus on the slice is prime to `6`. -/
theorem slice_coprime_six (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (h4 : ∀ d ∈ D, ¬ 4 ∣ d)
    (h9 : ∀ d ∈ D, ¬ 9 ∣ d) (hgt : ∀ d ∈ D, 1 < d) :
    ∀ d ∈ slice D b v, ¬ 2 ∣ red 3 (half d) ∧ ¬ 3 ∣ red 3 (half d) := by
  intro d hd
  simp only [slice, mem_filter, mem_erase] at hd
  obtain ⟨⟨hd2, hdD⟩, -⟩ := hd
  have hodd := (half_odd_gt d (hgt d hdD) hd2 (h4 d hdD)).1
  refine ⟨fun h => hodd (h.trans (red_dvd 3 _)), ?_⟩
  unfold red
  split_ifs with h3
  · obtain ⟨k, hk⟩ := h3
    rw [hk, Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]
    intro ⟨j, hj⟩
    apply h9 d hdD
    have : 9 ∣ half d := ⟨j, by rw [hk, hj]; ring⟩
    exact this.trans (half_dvd d)
  · exact h3

/-- If the slice avoids the classes whose projected modulus is `3` (from the moduli `3` and `6`),
every modulus on the slice exceeds one. -/
theorem slice_one_lt (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (h4 : ∀ d ∈ D, ¬ 4 ∣ d)
    (hgt : ∀ d ∈ D, 1 < d) (hv : ∀ d ∈ D.erase 2, half d = 3 → ¬ b d ≡ v [ZMOD 3]) :
    ∀ d ∈ slice D b v, 1 < red 3 (half d) := by
  intro d hd
  simp only [slice, mem_filter] at hd
  obtain ⟨hdE, hcase⟩ := hd
  obtain ⟨hd2, hdD⟩ := mem_erase.1 hdE
  have hgt' := (half_odd_gt d (hgt d hdD) hd2 (h4 d hdD)).2
  unfold red
  split_ifs with h3
  · have hbv := hcase.resolve_left (not_not.2 h3)
    obtain ⟨k, hk⟩ := h3
    rw [hk, Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]
    have hne : half d ≠ 3 := fun h => hv d hdE h hbv
    rw [hk] at hne hgt'
    omega
  · exact hgt'

/-- **If 3 is doubled** (paper, Section 3): when `6` is a modulus, list `A` is empty on every slice,
so besides the base list only the lists `B` and `C` from classes `3 d` remain, and their supports
pairwise intersect by `ternary_slice`. -/
theorem slice_A_empty_of_six (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) (h6 : 6 ∈ D) (b : ℕ → ℤ) (v : ℤ) :
    ∀ d ∈ slice D b v, ¬ InA D d := by
  intro d hd hA
  simp only [slice, mem_filter, mem_erase] at hd
  obtain ⟨⟨hd2, hdD⟩, -⟩ := hd
  by_cases hd6 : d = 6
  · subst hd6; exact hA.1 (by decide)
  · exact hA.1 (doubled_contain_three D a hN h2 h4 h6 d hdD hd2 hd6 hA.2.1)

/-- **A class `3 d` with a copy on each slice** (paper, Section 3): if the odd modulus `d` with
`3 ∣ d` also has its doubled copy `2 d` in the system, then the support of `d` on the slice meets
every support in list `A`. -/
theorem B_meets_A_of_doubled_copy (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) (d e : ℕ) (hdd : 2 * d ∈ D) (hd2 : ¬ 2 ∣ d)
    (h3 : 3 ∣ d) (he : e ∈ D) (he2 : e ≠ 2) (hA : InA D e) :
    1 < Nat.gcd (red 3 (half d)) (red 3 (half e)) := by
  obtain ⟨b, -, -, -, -, -, hshare⟩ := parity_restriction D a hN h2 h4
  have hhd : half d = d := by simp [half, hd2]
  have hh2d : half (2 * d) = d := by simp [half, Nat.mul_div_cancel_left d two_pos]
  have h2d2 : 2 * d ≠ 2 := by
    intro h; have : d = 1 := by omega
    exact absurd (this ▸ h3) (by decide)
  have hne : 2 * d ≠ e := fun h => hA.1 (by rw [← h, hh2d]; exact h3)
  have hg := hshare (2 * d) (mem_erase.2 ⟨h2d2, hdd⟩) e (mem_erase.2 ⟨he2, he⟩) hne
    (dvd_mul_right 2 d) hA.2.1
  rw [hh2d] at hg
  obtain ⟨k, hk⟩ := h3
  have hrd : red 3 (half d) = k := by
    rw [hhd]; simp [red, hk, Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]
  have hre : red 3 (half e) = half e := by simp [red, hA.1]
  rw [hrd, hre]
  rw [hk] at hg
  have hcop : Nat.Coprime 3 (half e) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hA.1
  rwa [Nat.Coprime.gcd_mul_left_cancel k hcop] at hg

end NDCS
