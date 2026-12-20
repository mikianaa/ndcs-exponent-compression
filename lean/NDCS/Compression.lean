/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Lemma 3: restriction to one lift per first digit

Fix a prime `p`. For a modulus `d` write `d = p ^ v * m` with `p ∤ m` (`v = vp p d`, `m = pfree p d`).
The compression `Tp p d` keeps `d` when `v = 0` and replaces it by `m * p` when `v ≥ 1`.

A modulus `d` is **marked** if some other modulus `d'` of the system has the same `p`-free part and a
smaller positive exponent at `p`; on each list of positive exponents all but the smallest are marked.

**Lemma 3 (paper, Section 2).** Suppose that for every first digit `r` (mod `p`) we are given a lift
`lift r ≡ r (mod p)` that avoids the prefix `a d (mod p ^ v)` of every marked modulus `d`. Then an NDCS
on `D` induces an NDCS on a subset of `Tp p '' D`.

The proof restricts the `p`-coordinate to the chosen lifts by a CRT map `φ`, exactly as in the paper.
The quantitative sufficient condition `c_p(D) < 1` for the existence of the lifts is a separate
counting statement and is not formalized here yet.
-/
import NDCS.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Set.Function
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace NDCS

open Finset

/-- The exponent of `p` in `d`. -/
def vp (p d : ℕ) : ℕ := d.factorization p

/-- The `p`-free part of `d`. -/
def pfree (p d : ℕ) : ℕ := d / p ^ vp p d

/-- The compression `T_p`: keep `d` if `p ∤ d`, otherwise replace `p ^ v * m` by `p * m`. -/
def Tp (p d : ℕ) : ℕ := if vp p d = 0 then d else pfree p d * p

/-- `d` is marked: another modulus with the same `p`-free part has a smaller positive exponent. -/
def Marked (p : ℕ) (D : Finset ℕ) (d : ℕ) : Prop :=
  ∃ d' ∈ D, pfree p d' = pfree p d ∧ 1 ≤ vp p d' ∧ vp p d' < vp p d

section basic

variable {p d : ℕ}

theorem pow_vp_mul_pfree (p d : ℕ) : p ^ vp p d * pfree p d = d :=
  Nat.ordProj_mul_ordCompl_eq_self d p

theorem pfree_dvd (p d : ℕ) : pfree p d ∣ d := Nat.ordCompl_dvd d p

theorem pfree_ne_zero (hd : d ≠ 0) : pfree p d ≠ 0 := by
  intro h
  have := pow_vp_mul_pfree p d
  rw [h, mul_zero] at this
  exact hd this.symm

theorem coprime_p_pfree (hp : p.Prime) (hd : d ≠ 0) : Nat.Coprime p (pfree p d) :=
  Nat.coprime_ordCompl hp hd

theorem not_dvd_of_vp_eq_zero (hp : p.Prime) (hd : d ≠ 0) (h : vp p d = 0) : ¬ p ∣ d := by
  intro hpd
  have := (Nat.factorization_eq_zero_iff d p).1 h
  rcases this with h1 | h1 | h1
  · exact h1 hp
  · exact h1 hpd
  · exact hd h1

theorem Tp_dvd (p d : ℕ) : Tp p d ∣ d := by
  unfold Tp
  split_ifs with h
  · exact dvd_rfl
  · conv_rhs => rw [← pow_vp_mul_pfree p d]
    rw [mul_comm (pfree p d) p]
    exact Nat.mul_dvd_mul_right (dvd_pow_self p h) _

theorem one_lt_Tp (hp : p.Prime) (hd : 1 < d) : 1 < Tp p d := by
  unfold Tp
  split_ifs with h
  · exact hd
  · have h1 : 1 ≤ pfree p d := Nat.one_le_iff_ne_zero.2 (pfree_ne_zero (by omega))
    have h2 := hp.two_le
    nlinarith

end basic

/-- Distinct unmarked members of `D` have distinct compressions. -/
theorem Tp_injOn (p : ℕ) (hp : p.Prime) (D : Finset ℕ) (hD : ∀ d ∈ D, d ≠ 0) :
    Set.InjOn (Tp p) {d | d ∈ D ∧ ¬ Marked p D d} := by
  rintro d ⟨hd, hdm⟩ d' ⟨hd', hdm'⟩ heq
  simp only [Tp] at heq
  by_cases h0 : vp p d = 0 <;> by_cases h0' : vp p d' = 0 <;> simp only [h0, h0', if_true,
    if_false] at heq
  · exact heq
  · -- `p ∤ d` but `p ∣ pfree d' * p`.
    exact absurd (heq ▸ dvd_mul_left p _) (not_dvd_of_vp_eq_zero hp (hD d hd) h0)
  · exact absurd (heq.symm ▸ dvd_mul_left p _) (not_dvd_of_vp_eq_zero hp (hD d' hd') h0')
  · have hm : pfree p d = pfree p d' := Nat.eq_of_mul_eq_mul_right hp.pos heq
    rcases lt_trichotomy (vp p d) (vp p d') with hlt | heqv | hgt
    · exact absurd ⟨d, hd, hm, Nat.one_le_iff_ne_zero.2 h0, hlt⟩ hdm'
    · rw [← pow_vp_mul_pfree p d, ← pow_vp_mul_pfree p d', heqv, hm]
    · exact absurd ⟨d', hd', hm.symm, Nat.one_le_iff_ne_zero.2 h0', hgt⟩ hdm

/-- **Lemma 3** (restriction to one lift per first digit). -/
theorem compression (p : ℕ) (hp : p.Prime) (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a)
    (lift : ℕ → ℤ) (hlift : ∀ r : ℕ, lift r ≡ (r : ℤ) [ZMOD (p : ℤ)])
    (havoid : ∀ r : ℕ, ∀ d ∈ D, Marked p D d →
      ¬ lift r ≡ a d [ZMOD ((p ^ vp p d : ℕ) : ℤ)]) :
    ∃ D' : Finset ℕ, ∃ a' : ℕ → ℤ, D' ⊆ D.image (Tp p) ∧ IsNDCS D' a' := by
  classical
  obtain ⟨hgt, hND, hcov⟩ := hN
  have hD0 : ∀ d ∈ D, d ≠ 0 := fun d hd => by have := hgt d hd; omega
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  -- First digit of an integer.
  set rr : ℤ → ℕ := fun x => (x % (p : ℤ)).toNat with hrr
  have hrr_mod : ∀ x : ℤ, ((rr x : ℕ) : ℤ) ≡ x [ZMOD (p : ℤ)] := by
    intro x
    simp only [hrr]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg x hp0.ne')]
    exact Int.mod_modEq x p
  have hrr_eq : ∀ x y : ℤ, x ≡ y [ZMOD (p : ℤ)] → rr x = rr y := by
    intro x y h
    simp only [hrr]
    rw [h]
  -- The CRT moduli: `K` collects all `p`-free parts, `p ^ E` all `p`-parts.
  set E : ℕ := D.sup (vp p) with hE
  set K : ℕ := ∏ d ∈ D, pfree p d with hK
  have hcop : Nat.Coprime K (p ^ E) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    exact Nat.Coprime.prod_right (fun d hd => coprime_p_pfree hp (hD0 d hd))
  -- The restriction map `φ`.
  have hex : ∀ x : ℤ, ∃ y : ℤ, InClass x K y ∧ InClass (lift (rr x)) (p ^ E) y := by
    intro x
    apply (classes_meet_iff x (lift (rr x)) K (p ^ E)).2
    rw [hcop]
    simpa using (Int.modEq_one : x ≡ lift (rr x) [ZMOD 1])
  choose φ hφK hφP using hex
  -- Characterization of `φ x ∈ A_d`.
  have hφm : ∀ d ∈ D, ∀ x : ℤ, φ x ≡ x [ZMOD (pfree p d : ℤ)] := by
    intro d hd x
    exact Int.ModEq.of_dvd (by exact_mod_cast Finset.dvd_prod_of_mem (pfree p) hd) (hφK x)
  have hφv : ∀ d ∈ D, ∀ x : ℤ, φ x ≡ lift (rr x) [ZMOD ((p ^ vp p d : ℕ) : ℤ)] := by
    intro d hd x
    refine Int.ModEq.of_dvd ?_ (hφP x)
    exact_mod_cast pow_dvd_pow p (Finset.le_sup (f := vp p) hd)
  have hsplit : ∀ d ∈ D, ∀ y b : ℤ, (y ≡ b [ZMOD (d : ℤ)] ↔
      y ≡ b [ZMOD ((p ^ vp p d : ℕ) : ℤ)] ∧ y ≡ b [ZMOD (pfree p d : ℤ)]) := by
    intro d hd y b
    conv_lhs => rw [← pow_vp_mul_pfree p d]
    push_cast
    rw [Int.modEq_and_modEq_iff_modEq_mul]
    simpa [Int.natAbs_pow] using
      (Nat.Coprime.pow_left (vp p d) (coprime_p_pfree hp (hD0 d hd)))
  have hchar : ∀ d ∈ D, ∀ x : ℤ, InClass (a d) d (φ x) ↔
      (x ≡ a d [ZMOD (pfree p d : ℤ)] ∧ lift (rr x) ≡ a d [ZMOD ((p ^ vp p d : ℕ) : ℤ)]) := by
    intro d hd x
    unfold InClass
    rw [hsplit d hd]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨((hφm d hd x).symm.trans h2), ((hφv d hd x).symm.trans h1)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hφv d hd x).trans h2, (hφm d hd x).trans h1⟩
  -- The surviving moduli.
  set Incl : ℕ → Prop := fun d => lift (rr (a d)) ≡ a d [ZMOD ((p ^ vp p d : ℕ) : ℤ)] with hIncl
  set S : Finset ℕ := D.filter (fun d => ¬ Marked p D d ∧ (vp p d = 0 ∨ Incl d)) with hS
  have hSD : ∀ d ∈ S, d ∈ D ∧ ¬ Marked p D d ∧ (vp p d = 0 ∨ Incl d) := by
    intro d hd; simpa [hS] using hd
  have hinj : Set.InjOn (Tp p) (S : Set ℕ) := by
    intro d hd d' hd' h
    exact Tp_injOn p hp D hD0 ⟨(hSD d hd).1, (hSD d hd).2.1⟩ ⟨(hSD d' hd').1, (hSD d' hd').2.1⟩ h
  -- New class of a surviving `d` pulls back into `A_d` under `φ`.
  have hback : ∀ d ∈ S, ∀ x : ℤ, InClass (a d) (Tp p d) x → InClass (a d) d (φ x) := by
    intro d hd x hx
    obtain ⟨hdD, -, hvI⟩ := hSD d hd
    by_cases h0 : vp p d = 0
    · have hTp : Tp p d = d := by simp [Tp, h0]
      rw [hTp] at hx
      have hm : pfree p d = d := by
        have := pow_vp_mul_pfree p d; rw [h0, pow_zero, one_mul] at this; exact this
      have := hφm d hdD x
      rw [hm] at this
      exact this.trans hx
    · have hTp : Tp p d = pfree p d * p := by simp [Tp, h0]
      rw [hTp] at hx
      have hI : Incl d := hvI.resolve_left h0
      unfold InClass at hx
      push_cast at hx
      have hxm : x ≡ a d [ZMOD (pfree p d : ℤ)] := Int.ModEq.of_mul_right _ hx
      have hxp : x ≡ a d [ZMOD (p : ℤ)] := Int.ModEq.of_mul_left _ hx
      rw [hchar d hdD x, hrr_eq x (a d) hxp]
      exact ⟨hxm, hI⟩
  -- Conversely, `φ x ∈ A_d` puts `d` in `S` and `x` in its new class.
  have hfwd : ∀ d ∈ D, ∀ x : ℤ, InClass (a d) d (φ x) → d ∈ S ∧ InClass (a d) (Tp p d) x := by
    intro d hdD x hx
    have hc := (hchar d hdD x).1 hx
    have hnm : ¬ Marked p D d := fun hm => havoid (rr x) d hdD hm hc.2
    by_cases h0 : vp p d = 0
    · refine ⟨by simp [hS, hdD, hnm, h0], ?_⟩
      have hTp : Tp p d = d := by simp [Tp, h0]
      have hm : pfree p d = d := by
        have := pow_vp_mul_pfree p d; rw [h0, pow_zero, one_mul] at this; exact this
      rw [hTp]
      have := hc.1
      rw [hm] at this
      exact this
    · have hpv : (p : ℤ) ∣ ((p ^ vp p d : ℕ) : ℤ) := by
        exact_mod_cast dvd_pow_self p h0
      have hlp : lift (rr x) ≡ a d [ZMOD (p : ℤ)] := Int.ModEq.of_dvd hpv hc.2
      have hxp : x ≡ a d [ZMOD (p : ℤ)] :=
        ((hrr_mod x).symm.trans ((hlift (rr x)).symm.trans hlp))
      have hI : Incl d := by
        simp only [hIncl]; rw [← hrr_eq x (a d) hxp]; exact hc.2
      refine ⟨by simp [hS, hdD, hnm, hI], ?_⟩
      have hTp : Tp p d = pfree p d * p := by simp [Tp, h0]
      unfold InClass
      rw [hTp]
      push_cast
      rw [← Int.modEq_and_modEq_iff_modEq_mul]
      · exact ⟨hc.1, hxp⟩
      · simpa using (coprime_p_pfree hp (hD0 d hdD)).symm
  -- The induced system.
  refine ⟨S.image (Tp p), fun n => a (Function.invFunOn (Tp p) (S : Set ℕ) n), ?_, ?_⟩
  · exact Finset.image_subset_image (Finset.filter_subset _ _)
  have hinv : ∀ d ∈ S, Function.invFunOn (Tp p) (S : Set ℕ) (Tp p d) = d :=
    fun d hd => hinj.leftInvOn_invFunOn (by simpa using hd)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hn
    exact one_lt_Tp hp (hgt d (hSD d hd).1)
  · intro n hn n' hn' hne hg x ⟨hx, hx'⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 hn'
    simp only [hinv d hd] at hx
    simp only [hinv d' hd'] at hx'
    have hdd : d ≠ d' := fun h => hne (h ▸ rfl)
    have hg' : 1 < Nat.gcd d d' := by
      have hdvd : Nat.gcd (Tp p d) (Tp p d') ∣ Nat.gcd d d' :=
        Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Tp_dvd p d))
          ((Nat.gcd_dvd_right _ _).trans (Tp_dvd p d'))
      have hpos : 0 < Nat.gcd d d' := Nat.gcd_pos_of_pos_left _
        (Nat.pos_of_ne_zero (hD0 d (hSD d hd).1))
      exact lt_of_lt_of_le hg (Nat.le_of_dvd hpos hdvd)
    exact hND d (hSD d hd).1 d' (hSD d' hd').1 hdd hg' (φ x)
      ⟨hback d hd x hx, hback d' hd' x hx'⟩
  · intro x
    obtain ⟨d, hdD, hx⟩ := hcov (φ x)
    obtain ⟨hdS, hxn⟩ := hfwd d hdD x hx
    refine ⟨Tp p d, Finset.mem_image_of_mem _ hdS, ?_⟩
    simp only
    rw [hinv d hdS]
    exact hxn

end NDCS
