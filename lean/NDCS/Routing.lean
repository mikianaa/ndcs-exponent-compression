/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 3.1: the structural facts behind the routing

The routing of Section 3.1 chooses a slice and a case according to whether the lists have a
*singleton*, a modulus that is a power of one prime. It relies on the following facts.

* An intersecting list containing a singleton at `p` is *centred* at `p`: every member contains `p`.
* Two singletons in an intersecting list are at the same prime.
* (Case 1) If `6` is a modulus, the extras on a slice are `B ∪ C`, so with a singleton they share
  its prime as a centre.
* (Case 2) If both slices carry a singleton at the same prime `p` in `B`, and `p` occurs to exponent
  at most one, then `3 p` is doubled across the slices and `A` is centred at `p`.
  Two copies of `3 p` on the chosen slice force every extra to contain `p` (the case `p = 7`).
* (Case 3) If `A` has a singleton at `p`, every doubled odd modulus contains `p`; if moreover `B`
  has a singleton at `r ≠ p`, every support in `C` contains both `p` and `r`.

The assignment of the resulting cases to the numerical bounds of Sections 4 to 7 is not part of
this file.
-/
import NDCS.TernarySlice

namespace NDCS

open Finset

/-- `n` is a singleton at the prime `p`: a positive power of `p`. -/
def SingletonAt (p n : ℕ) : Prop := p.Prime ∧ ∃ k, 1 ≤ k ∧ n = p ^ k

/-- A member meeting a singleton at `p` contains `p`. -/
theorem dvd_of_meets_singleton {p m n : ℕ} (hs : SingletonAt p m) (hg : 1 < Nat.gcd m n) :
    p ∣ n := by
  obtain ⟨hp, k, -, rfl⟩ := hs
  by_contra h
  have hcop : Nat.Coprime (p ^ k) n :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
  rw [Nat.Coprime] at hcop
  omega

/-- Two intersecting singletons are at the same prime. -/
theorem singleton_unique {p q m n : ℕ} (hm : SingletonAt p m) (hn : SingletonAt q n)
    (hg : 1 < Nat.gcd m n) : p = q := by
  have hpn := dvd_of_meets_singleton hm hg
  obtain ⟨hq, l, -, rfl⟩ := hn
  exact (Nat.prime_dvd_prime_iff_eq hm.1 hq).1 (hm.1.dvd_of_dvd_pow hpn)

/-- **An intersecting list with a singleton is centred.** -/
theorem centred_of_singleton {ι : Type*} (L : Finset ι) (n : ι → ℕ)
    (hint : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → 1 < Nat.gcd (n i) (n j)) {p : ℕ} {i₀ : ι} (hi₀ : i₀ ∈ L)
    (hs : SingletonAt p (n i₀)) : ∀ j ∈ L, p ∣ n j := by
  intro j hj
  by_cases h : j = i₀
  · subst h; obtain ⟨-, k, hk, he⟩ := hs; rw [he]; exact dvd_pow_self p (by omega)
  · exact dvd_of_meets_singleton hs (hint i₀ hi₀ j hj (Ne.symm h))

/-! ## The parity residues and the facts that do not depend on the slice -/

/-- The family obtained from the parity residues `b` is ND and covers. -/
theorem parity_family (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (b : ℕ → ℤ)
    (hb : ∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2 + 1 + 2 * t)) :
    IsNDFam (D.erase 2) half b ∧ CoversFam (D.erase 2) half b := by
  obtain ⟨hgt, hND, hcov⟩ := hN
  constructor
  · intro d hd e he hde hg t ⟨htd, hte⟩
    obtain ⟨-, hdD⟩ := mem_erase.1 hd
    obtain ⟨-, heD⟩ := mem_erase.1 he
    have hg' : 1 < Nat.gcd d e := by
      have hdvd : Nat.gcd (half d) (half e) ∣ Nat.gcd d e :=
        Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (half_dvd d))
          ((Nat.gcd_dvd_right _ _).trans (half_dvd e))
      have hpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left _ (by have := hgt d hdD; omega)
      exact lt_of_lt_of_le hg (Nat.le_of_dvd hpos hdvd)
    exact hND d hdD e heD hde hg' _ ⟨(hb d hd t).1 htd, (hb e he t).1 hte⟩
  · intro t
    obtain ⟨d, hdD, hx⟩ := hcov (a 2 + 1 + 2 * t)
    have hd2 : d ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd).1 hx
      omega
    exact ⟨d, mem_erase.2 ⟨hd2, hdD⟩, (hb d (mem_erase.2 ⟨hd2, hdD⟩) t).2 hx⟩

/-- `B ∪ C` supports intersect on a slice, for any parity residues `b`. -/
theorem slice_BC_intersect (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) (b : ℕ → ℤ)
    (hb : ∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2 + 1 + 2 * t))
    (v : ℤ) : ∀ d ∈ D.erase 2, ∀ e ∈ D.erase 2, d ≠ e → 3 ∣ half d → 3 ∣ half e →
      b d ≡ v [ZMOD 3] → b e ≡ v [ZMOD 3] → 1 < Nat.gcd (red 3 (half d)) (red 3 (half e)) := by
  obtain ⟨hND, hcov⟩ := parity_family D a hN b hb
  have hpos : ∀ d ∈ D.erase 2, 0 < half d := fun d hd => by
    obtain ⟨hd2, hdD⟩ := mem_erase.1 hd
    have := (half_odd_gt d (hN.1 d hdD) hd2 (h4 d hdD)).2; omega
  obtain ⟨-, -, -, -, -, hBC⟩ :=
    fibre_restriction (D.erase 2) half b hND hcov hpos 3 Nat.prime_three v
  exact hBC

/-- Doubled odd moduli share a prime (independent of the residues). -/
theorem doubled_share (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) : ∀ d ∈ D.erase 2, ∀ e ∈ D.erase 2, d ≠ e → 2 ∣ d → 2 ∣ e →
      1 < Nat.gcd (half d) (half e) := by
  obtain ⟨-, -, -, -, -, -, hshare⟩ := parity_restriction D a hN h2 h4
  exact hshare

/-- Two copies of one projected modulus: one odd and one doubled. -/
theorem copies_pair (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) : ∀ d ∈ D.erase 2, ∀ e ∈ D.erase 2, d ≠ e → half d = half e →
      (2 ∣ d ↔ ¬ 2 ∣ e) := by
  obtain ⟨-, -, -, -, -, hmult, -⟩ := parity_restriction D a hN h2 h4
  exact hmult

/-- Cancelling the factor `3`: a doubled `3 k` that meets a modulus prime to `3` meets it in `k`. -/
theorem gcd_red_of_three {x y : ℕ} (hx : 3 ∣ x) (hy : ¬ 3 ∣ y) (hg : 1 < Nat.gcd x y) :
    1 < Nat.gcd (red 3 x) y := by
  obtain ⟨k, rfl⟩ := hx
  have hrd : red 3 (3 * k) = k := by
    simp [red, Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]
  rw [hrd]
  have hcop : Nat.Coprime 3 y := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hy
  rwa [Nat.Coprime.gcd_mul_left_cancel k hcop] at hg

/-! ## Case 1: `3` doubled -/

/-- **Case 1.** If `6` is a modulus and an extra (`B ∪ C`) on the slice is a singleton at `p`,
every extra contains `p`. (List `A` is empty by `slice_A_empty_of_six`.) -/
theorem case1_centred (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) (b : ℕ → ℤ)
    (hb : ∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2 + 1 + 2 * t))
    (v : ℤ) {p d₀ : ℕ} (hd₀ : d₀ ∈ D.erase 2) (h3d₀ : 3 ∣ half d₀) (hbd₀ : b d₀ ≡ v [ZMOD 3])
    (hs : SingletonAt p (red 3 (half d₀))) :
    ∀ e ∈ D.erase 2, 3 ∣ half e → b e ≡ v [ZMOD 3] → p ∣ red 3 (half e) := by
  classical
  have hint := slice_BC_intersect D a hN h4 b hb v
  set L := (D.erase 2).filter (fun e => 3 ∣ half e ∧ b e ≡ v [ZMOD 3]) with hL
  intro e he h3e hbe
  exact centred_of_singleton L (fun e => red 3 (half e))
    (fun i hi j hj hij => by
      simp only [hL, mem_filter] at hi hj
      exact hint i hi.1 j hj.1 hij hi.2.1 hj.2.1 hi.2.2 hj.2.2)
    (by simp [hL, hd₀, h3d₀, hbd₀]) hs e (by simp [hL, he, h3e, hbe])

/-! ## Case 2: `3` single, singletons in `B` -/

/-- **Case 2, coinciding primes.** Suppose `B`-type classes on two different slices are singletons at
the same prime `p`, and no modulus is divisible by `p ^ 2`. Then they are the two copies of `3 p`:
`3 p` and `6 p` are both moduli, and every support in `A` contains `p`. -/
theorem case2_same_prime (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) (b : ℕ → ℤ) (v v' : ℤ) (hvv : ¬ v ≡ v' [ZMOD 3]) {p d d' : ℕ}
    (hp2 : ∀ x ∈ D, ¬ p ^ 2 ∣ x)
    (hd : d ∈ D.erase 2) (hd' : d' ∈ D.erase 2)
    (h3d : 3 ∣ half d) (h3d' : 3 ∣ half d') (hbd : b d ≡ v [ZMOD 3]) (hbd' : b d' ≡ v' [ZMOD 3])
    (hs : SingletonAt p (red 3 (half d))) (hs' : SingletonAt p (red 3 (half d'))) :
    3 * p ∈ D ∧ 6 * p ∈ D ∧
      ∀ e ∈ D.erase 2, InA D e → p ∣ half e := by
  have hne : d ≠ d' := by
    rintro rfl; exact hvv (hbd.symm.trans hbd')
  -- Exponent one at `p` forces both reduced moduli to equal `p`.
  have hred_p : ∀ x ∈ D.erase 2, 3 ∣ half x → SingletonAt p (red 3 (half x)) → half x = 3 * p := by
    intro x hx h3x hsx
    obtain ⟨hp, k, hk, hke⟩ := hsx
    obtain ⟨j, hj⟩ := h3x
    have hrx : red 3 (half x) = j := by
      simp [red, hj, Nat.mul_div_cancel_left j (by norm_num : 0 < 3)]
    rw [hrx] at hke
    have hk1 : k = 1 := by
      by_contra hk1
      apply hp2 x (mem_erase.1 hx).2
      have : p ^ 2 ∣ half x := by
        rw [hj, hke]; exact Dvd.dvd.mul_left (pow_dvd_pow p (by omega)) 3
      exact this.trans (half_dvd x)
    rw [hj, hke, hk1, pow_one]
  have hhd := hred_p d hd h3d hs
  have hhd' := hred_p d' hd' h3d' hs'
  have hm := copies_pair D a hN h2 h4 d hd d' hd' hne (hhd.trans hhd'.symm)
  -- One of `d, d'` is odd (it equals `3 p`) and the other is doubled (it equals `6 p`).
  have hodd_eq : ∀ x, ¬ 2 ∣ x → half x = 3 * p → x = 3 * p := fun x hx h => by
    simpa [half, hx] using h
  have hev_eq : ∀ x, 2 ∣ x → half x = 3 * p → x = 6 * p := fun x hx h => by
    simp only [half, hx, if_true] at h
    obtain ⟨k, rfl⟩ := hx
    rw [Nat.mul_div_cancel_left k two_pos] at h
    rw [h]; ring
  have hboth : 3 * p ∈ D ∧ 6 * p ∈ D := by
    by_cases h2d : 2 ∣ d
    · have h2d' := hm.1 h2d
      exact ⟨hodd_eq d' h2d' hhd' ▸ (mem_erase.1 hd').2, hev_eq d h2d hhd ▸ (mem_erase.1 hd).2⟩
    · have h2d' : 2 ∣ d' := by by_contra h; exact h2d (hm.2 h)
      exact ⟨hodd_eq d h2d hhd ▸ (mem_erase.1 hd).2, hev_eq d' h2d' hhd' ▸ (mem_erase.1 hd').2⟩
  refine ⟨hboth.1, hboth.2, fun e he hA => ?_⟩
  have h6p : 6 * p ∈ D.erase 2 := mem_erase.2 ⟨by have := hs.1.two_le; omega, hboth.2⟩
  have hh6 : half (6 * p) = 3 * p := by
    simp only [half, show 2 ∣ 6 * p from ⟨3 * p, by ring⟩, if_true]; omega
  have hne' : 6 * p ≠ e := fun h => hA.1 (by rw [← h, hh6]; exact dvd_mul_right 3 p)
  have hg := doubled_share D a hN h2 h4 (6 * p) h6p e he hne' ⟨3 * p, by ring⟩ hA.2.1
  rw [hh6] at hg
  have hg' := gcd_red_of_three (dvd_mul_right 3 p) hA.1 hg
  have hrp : red 3 (3 * p) = p := by
    simp [red, Nat.mul_div_cancel_left p (by norm_num : 0 < 3)]
  rw [hrp] at hg'
  exact dvd_of_meets_singleton ⟨hs.1, 1, le_rfl, (pow_one p).symm⟩ hg'

/-- **Case 2, two copies of `3 p` on the chosen slice** (used with `p = 7`): every extra on the slice
contains `p`. -/
theorem case2_two_copies (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) (b : ℕ → ℤ)
    (hb : ∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2 + 1 + 2 * t))
    (v : ℤ) {p : ℕ} (hp : p.Prime) (h3p : 3 * p ∈ D) (h6p : 6 * p ∈ D)
    (hb3p : b (3 * p) ≡ v [ZMOD 3]) :
    (∀ e ∈ D.erase 2, InA D e → p ∣ half e) ∧
      (∀ e ∈ D.erase 2, 3 ∣ half e → b e ≡ v [ZMOD 3] → p ∣ red 3 (half e)) := by
  have h3pE : 3 * p ∈ D.erase 2 := mem_erase.2 ⟨by have := hp.two_le; omega, h3p⟩
  have h6pE : 6 * p ∈ D.erase 2 := mem_erase.2 ⟨by have := hp.two_le; omega, h6p⟩
  have hh6 : half (6 * p) = 3 * p := by
    simp only [half, show 2 ∣ 6 * p from ⟨3 * p, by ring⟩, if_true]; omega
  have hp_odd : ¬ 2 ∣ 3 * p := by
    intro h
    have : 2 ∣ half (6 * p) := hh6 ▸ h
    exact (half_odd_gt (6 * p) (hN.1 _ h6p) (by have := hp.two_le; omega) (h4 _ h6p)).1 this
  have hh3 : half (3 * p) = 3 * p := by simp [half, hp_odd]
  have hrp : red 3 (3 * p) = p := by
    simp [red, Nat.mul_div_cancel_left p (by norm_num : 0 < 3)]
  refine ⟨fun e he hA => ?_, fun e he h3e hbe => ?_⟩
  · have hne : 6 * p ≠ e := fun h => hA.1 (by rw [← h, hh6]; exact dvd_mul_right 3 p)
    have hg := doubled_share D a hN h2 h4 (6 * p) h6pE e he hne ⟨3 * p, by ring⟩ hA.2.1
    rw [hh6] at hg
    have hg' := gcd_red_of_three (dvd_mul_right 3 p) hA.1 hg
    rw [hrp] at hg'
    exact dvd_of_meets_singleton ⟨hp, 1, le_rfl, (pow_one p).symm⟩ hg'
  · have hs : SingletonAt p (red 3 (half (3 * p))) := ⟨hp, 1, le_rfl, by rw [hh3, hrp, pow_one]⟩
    exact case1_centred D a hN h4 b hb v h3pE (by rw [hh3]; exact dvd_mul_right 3 p) hb3p hs
      e he h3e hbe

/-! ## Case 3: a singleton in `A` -/

/-- **Case 3.** If `A` contains a singleton at `p`, every doubled odd modulus contains `p`. -/
theorem case3_doubled_centred (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) {p d₀ : ℕ} (hd₀ : d₀ ∈ D.erase 2) (hA : InA D d₀)
    (hs : SingletonAt p (half d₀)) : ∀ e ∈ D.erase 2, 2 ∣ e → p ∣ half e := by
  intro e he h2e
  by_cases h : e = d₀
  · subst h; obtain ⟨-, k, hk, he⟩ := hs; rw [he]; exact dvd_pow_self p (by omega)
  · exact dvd_of_meets_singleton hs (doubled_share D a hN h2 h4 d₀ hd₀ e he (Ne.symm h) hA.2.1 h2e)

/-- **Case 3 with a second centre.** If `A` has a singleton at `p` and an extra `B`-type class on
the slice is a singleton at `r`, then every support in `C` contains both `p` and `r`. -/
theorem case3_two_centres (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) (b : ℕ → ℤ)
    (hb : ∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2 + 1 + 2 * t))
    (v : ℤ) {p r d₀ d₁ : ℕ} (hd₀ : d₀ ∈ D.erase 2) (hA : InA D d₀) (hs : SingletonAt p (half d₀))
    (hp3 : p ≠ 3) (hd₁ : d₁ ∈ D.erase 2) (h3d₁ : 3 ∣ half d₁) (hbd₁ : b d₁ ≡ v [ZMOD 3])
    (hr : SingletonAt r (red 3 (half d₁))) :
    ∀ e ∈ D.erase 2, InC D b v e → p ∣ red 3 (half e) ∧ r ∣ red 3 (half e) := by
  intro e he hC
  refine ⟨?_, case1_centred D a hN h4 b hb v hd₁ h3d₁ hbd₁ hr e he hC.1 hC.2.2.1⟩
  have hpe := case3_doubled_centred D a hN h2 h4 hd₀ hA hs e he hC.2.1
  obtain ⟨k, hk⟩ := hC.1
  have hrd : red 3 (half e) = k := by
    simp [red, hk, Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]
  rw [hrd]
  rw [hk] at hpe
  exact ((Nat.Prime.dvd_mul hs.1).1 hpe).resolve_left fun h =>
    hp3 ((Nat.prime_dvd_prime_iff_eq hs.1 Nat.prime_three).1 h)

end NDCS
