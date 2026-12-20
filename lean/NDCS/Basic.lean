/-
Copyright (c) 2026. Released under the MIT license (see LICENSE at the repository root).

# Nearly disjoint covering systems: definitions

A *system* is a finite set `D` of moduli together with one residue `a d` for each `d ∈ D`.
Using a `Finset` of moduli builds in the requirement that the moduli are distinct.

* `IsND D a`     : two classes whose moduli are not coprime are disjoint.
* `Covers D a`   : every integer lies in some class.
* `IsNDCS D a`   : all moduli exceed one, the system is ND, and it covers `ℤ`.

This matches the definition in Section 1 of the paper.
-/
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic

namespace NDCS

/-- The residue class `a + d ℤ`, as a predicate on integers. -/
def InClass (a : ℤ) (d : ℕ) (x : ℤ) : Prop := x ≡ a [ZMOD (d : ℤ)]

/-- Nearly disjoint: classes with distinct, non-coprime moduli do not meet. -/
def IsND (D : Finset ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ d ∈ D, ∀ e ∈ D, d ≠ e → 1 < Nat.gcd d e → ∀ x : ℤ, ¬ (InClass (a d) d x ∧ InClass (a e) e x)

/-- The system covers the integers. -/
def Covers (D : Finset ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ x : ℤ, ∃ d ∈ D, InClass (a d) d x

/-- A nearly disjoint covering system with distinct moduli greater than one. -/
def IsNDCS (D : Finset ℕ) (a : ℕ → ℤ) : Prop :=
  (∀ d ∈ D, 1 < d) ∧ IsND D a ∧ Covers D a

/-! ## When do two residue classes meet? -/

/-- Two residue classes `a + dℤ` and `b + eℤ` meet iff `a ≡ b (mod gcd d e)`.
This is the generalised Chinese remainder theorem used throughout the paper. -/
theorem classes_meet_iff (a b : ℤ) (d e : ℕ) :
    (∃ x : ℤ, InClass a d x ∧ InClass b e x) ↔ a ≡ b [ZMOD (Nat.gcd d e : ℤ)] := by
  unfold InClass
  have hg : ((Nat.gcd d e : ℕ) : ℤ) = Int.gcd (d : ℤ) (e : ℤ) := by
    simp [Int.gcd_natCast_natCast]
  constructor
  · rintro ⟨x, hx, hy⟩
    -- `d ∣ x - a` and `e ∣ x - b`, so `gcd d e` divides both and hence `b - a`.
    have h1 : ((Nat.gcd d e : ℕ) : ℤ) ∣ x - a := by
      have : (d : ℤ) ∣ x - a := (Int.ModEq.dvd hx.symm)
      exact dvd_trans (by exact_mod_cast Nat.gcd_dvd_left d e) this
    have h2 : ((Nat.gcd d e : ℕ) : ℤ) ∣ x - b := by
      have : (e : ℤ) ∣ x - b := (Int.ModEq.dvd hy.symm)
      exact dvd_trans (by exact_mod_cast Nat.gcd_dvd_right d e) this
    have : ((Nat.gcd d e : ℕ) : ℤ) ∣ b - a := by
      have := dvd_sub h1 h2
      simpa using this
    exact (Int.modEq_iff_dvd).2 this
  · intro h
    -- Bézout: `gcd d e = d * u + e * v`.
    obtain ⟨k, hk⟩ : ((Nat.gcd d e : ℕ) : ℤ) ∣ b - a := (Int.modEq_iff_dvd).1 h
    have hbez : ((Nat.gcd d e : ℕ) : ℤ) = (d : ℤ) * Int.gcdA d e + (e : ℤ) * Int.gcdB d e := by
      rw [hg]; exact Int.gcd_eq_gcd_ab (d : ℤ) (e : ℤ)
    refine ⟨a + (d : ℤ) * Int.gcdA d e * k, ?_, ?_⟩
    · -- `x - a` is a multiple of `d`.
      apply (Int.modEq_iff_dvd).2
      exact ⟨-(Int.gcdA d e * k), by ring⟩
    · -- `x - b = -(e * v * k)` by Bézout.
      apply (Int.modEq_iff_dvd).2
      refine ⟨Int.gcdB d e * k, ?_⟩
      have : b - a = ((d : ℤ) * Int.gcdA d e + (e : ℤ) * Int.gcdB d e) * k := by
        rw [← hbez]; exact hk
      linarith [this]

/-- ND, restated with congruences: for distinct non-coprime moduli the residues are
incongruent modulo the gcd.  This is the form displayed in Corollary 2 of the paper. -/
theorem isND_iff (D : Finset ℕ) (a : ℕ → ℤ) :
    IsND D a ↔ ∀ d ∈ D, ∀ e ∈ D, d ≠ e → 1 < Nat.gcd d e →
      ¬ a d ≡ a e [ZMOD (Nat.gcd d e : ℤ)] := by
  unfold IsND
  constructor
  · intro h d hd e he hde hg hcong
    obtain ⟨x, hx⟩ := (classes_meet_iff (a d) (a e) d e).2 hcong
    exact h d hd e he hde hg x hx
  · intro h d hd e he hde hg x hx
    exact h d hd e he hde hg ((classes_meet_iff (a d) (a e) d e).1 ⟨x, hx⟩)

end NDCS
