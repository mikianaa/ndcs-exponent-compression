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

/-- Base list: first copies of moduli prime to `3`. -/
def InBase (d : ℕ) : Prop := ¬ 3 ∣ half d ∧ ¬ 2 ∣ d
/-- List `A`: second copies of moduli prime to `3`. -/
def InA (d : ℕ) : Prop := ¬ 3 ∣ half d ∧ 2 ∣ d
/-- List `B`: first copies of moduli `3 d` on the slice. -/
def InB (b : ℕ → ℤ) (v : ℤ) (d : ℕ) : Prop := 3 ∣ half d ∧ ¬ 2 ∣ d ∧ b d ≡ v [ZMOD 3]
/-- List `C`: second copies of moduli `3 d` on the slice. -/
def InC (b : ℕ → ℤ) (v : ℤ) (d : ℕ) : Prop := 3 ∣ half d ∧ 2 ∣ d ∧ b d ≡ v [ZMOD 3]

/-- The slice is the disjoint union of the four lists. -/
theorem slice_lists (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) :
    ∀ d ∈ slice D b v, InBase d ∨ InA d ∨ InB b v d ∨ InC b v d := by
  intro d hd
  classical
  simp only [slice, mem_filter] at hd
  unfold InBase InA InB InC
  by_cases h3 : 3 ∣ half d <;> by_cases h2 : 2 ∣ d <;> simp_all

/-- Two members of the same list with the same reduced modulus coincide. -/
theorem same_list_inj {d e : ℕ} (h2 : 2 ∣ d ↔ 2 ∣ e) (h3 : 3 ∣ half d ↔ 3 ∣ half e)
    (h : red 3 (half d) = red 3 (half e)) : d = e := by
  have hh : half d = half e := by
    unfold red at h
    by_cases hd : 3 ∣ half d
    · have he := h3.1 hd
      simp only [hd, he, if_true] at h
      obtain ⟨k, hk⟩ := hd; obtain ⟨k', hk'⟩ := he
      rw [hk, hk'] at h ⊢; omega
    · have he : ¬ 3 ∣ half e := fun he => hd (h3.2 he)
      simpa [hd, he] using h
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
        (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e → (2 ∣ d ↔ 2 ∣ e) →
          (3 ∣ half d ↔ 3 ∣ half e) → red 3 (half d) ≠ red 3 (half e)) ∧
        -- supports in `A` pairwise intersect
        (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e → InA d → InA e →
          1 < Nat.gcd (red 3 (half d)) (red 3 (half e))) ∧
        -- supports in `B ∪ C` pairwise intersect
        (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e → (InB b v d ∨ InC b v d) →
          (InB b v e ∨ InC b v e) → 1 < Nat.gcd (red 3 (half d)) (red 3 (half e))) ∧
        -- every support in `C` meets every support in `A`
        (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, InC b v d → InA e →
          1 < Nat.gcd (red 3 (half d)) (red 3 (half e))) := by
  classical
  obtain ⟨b, hb, hND, hcov, hodd, -, hshare⟩ := parity_restriction D a hN h2 h4
  refine ⟨b, hb, fun v => ?_⟩
  have hpos : ∀ d ∈ D.erase 2, 0 < half d := fun d hd => by have := (hodd d hd).2; omega
  obtain ⟨b', -, hb', hND', hcov', hBC⟩ :=
    fibre_restriction (D.erase 2) half b hND hcov hpos 3 Nat.prime_three v
  have hsl : ∀ d ∈ slice D b v, d ∈ D.erase 2 := fun d hd => by
    simp only [slice, mem_filter] at hd; exact hd.1
  have hred : ∀ d, ¬ 3 ∣ half d → red 3 (half d) = half d := fun d h => by simp [red, h]
  refine ⟨b', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd s; exact hb' d (by simpa [slice] using hd) s
  · simpa [slice] using hND'
  · simpa [slice] using hcov'
  · intro d _ e _ hde h2e h3e heq
    exact hde (same_list_inj h2e h3e heq)
  · intro d hd e he hde hAd hAe
    rw [hred d hAd.1, hred e hAe.1]
    exact hshare d (hsl d hd) e (hsl e he) hde hAd.2 hAe.2
  · intro d hd e he hde hd' he'
    have h3d : 3 ∣ half d ∧ b d ≡ v [ZMOD 3] := by
      rcases hd' with h | h
      · exact ⟨h.1, h.2.2⟩
      · exact ⟨h.1, h.2.2⟩
    have h3e : 3 ∣ half e ∧ b e ≡ v [ZMOD 3] := by
      rcases he' with h | h
      · exact ⟨h.1, h.2.2⟩
      · exact ⟨h.1, h.2.2⟩
    exact hBC d (hsl d hd) e (hsl e he) hde h3d.1 h3e.1 h3d.2 h3e.2
  · intro d hd e he hCd hAe
    have hde : d ≠ e := fun h => hAe.1 (h ▸ hCd.1)
    have hg := hshare d (hsl d hd) e (hsl e he) hde hCd.2.1 hAe.2
    obtain ⟨k, hk⟩ := hCd.1
    have hrd : red 3 (half d) = k := by
      simp [red, hk, Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]
    rw [hrd, hred e hAe.1]
    rw [hk] at hg
    have hcop : Nat.Coprime 3 (half e) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hAe.1
    rwa [Nat.Coprime.gcd_mul_left_cancel k hcop] at hg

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
    ∀ d ∈ slice D b v, ¬ InA d := by
  intro d hd hA
  simp only [slice, mem_filter, mem_erase] at hd
  obtain ⟨⟨hd2, hdD⟩, -⟩ := hd
  by_cases hd6 : d = 6
  · subst hd6; exact hA.1 (by decide)
  · exact hA.1 (doubled_contain_three D a hN h2 h4 h6 d hdD hd2 hd6 hA.2)

/-- **A class `3 d` with a copy on each slice** (paper, Section 3): if the odd modulus `d` with
`3 ∣ d` also has its doubled copy `2 d` in the system, then the support of `d` on the slice meets
every support in list `A`. -/
theorem B_meets_A_of_doubled_copy (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) (d e : ℕ) (hdd : 2 * d ∈ D) (hd2 : ¬ 2 ∣ d)
    (h3 : 3 ∣ d) (he : e ∈ D) (he2 : e ≠ 2) (hA : InA e) :
    1 < Nat.gcd (red 3 (half d)) (red 3 (half e)) := by
  obtain ⟨b, -, -, -, -, -, hshare⟩ := parity_restriction D a hN h2 h4
  have hhd : half d = d := by simp [half, hd2]
  have hh2d : half (2 * d) = d := by simp [half, Nat.mul_div_cancel_left d two_pos]
  have h2d2 : 2 * d ≠ 2 := by
    intro h; have : d = 1 := by omega
    exact absurd (this ▸ h3) (by decide)
  have hne : 2 * d ≠ e := fun h => hA.1 (by rw [← h, hh2d]; exact h3)
  have hg := hshare (2 * d) (mem_erase.2 ⟨h2d2, hdd⟩) e (mem_erase.2 ⟨he2, he⟩) hne
    (dvd_mul_right 2 d) hA.2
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
