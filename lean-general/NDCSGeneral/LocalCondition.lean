import NDCS.Basic
import NDCS.Squarefree

namespace NDCSGeneral
open NDCS

/-- Number of distinct prime factors larger than five. -/
def rankAboveFive (d : ℕ) : ℕ := (d.primeFactors.filter (5 < ·)).card

/-- The exact local numerical tests in the 2026-12-24 weak-structure note. -/
def LocalPair (d e : ℕ) : Prop :=
  1 < Nat.gcd d e ∧ Nat.gcd d e ∣ 30 ∧ min (rankAboveFive d) (rankAboveFive e) ≤ 3

/-- The weak disjointness condition; no squarefreeness or coverage hidden here. -/
def WeakLocal (D : Finset ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ d ∈ D, ∀ e ∈ D, d ≠ e → LocalPair d e →
    ∀ x : ℤ, ¬ (InClass (a d) d x ∧ InClass (a e) e x)

/-- The target is a proposition, not an admitted theorem. -/
def WeakSquarefreeNoncoverage : Prop :=
  ∀ (D : Finset ℕ) (a : ℕ → ℤ), (∀ d ∈ D, 1 < d) →
    (∀ d ∈ D, Squarefree d) → WeakLocal D a → ¬ Covers D a

/-- The old ND condition is stronger than the new local condition. -/
theorem weakLocal_of_isND {D : Finset ℕ} {a : ℕ → ℤ} (h : IsND D a) : WeakLocal D a := by
  intro d hd e he hne hp x
  exact h d hd e he hne hp.1 x

/-- CRT bridge: as in the original proof, disjointness is equivalent to incongruence. -/
theorem weakLocal_iff (D : Finset ℕ) (a : ℕ → ℤ) : WeakLocal D a ↔
    ∀ d ∈ D, ∀ e ∈ D, d ≠ e → LocalPair d e →
      ¬ a d ≡ a e [ZMOD (Nat.gcd d e : ℤ)] := by
  constructor
  · intro h d hd e he hne hp hc
    obtain ⟨x, hx⟩ := (classes_meet_iff (a d) (a e) d e).2 hc
    exact h d hd e he hne hp x hx
  · intro h d hd e he hne hp x hx
    exact h d hd e he hne hp ((classes_meet_iff (a d) (a e) d e).1 ⟨x, hx⟩)

/-- Any proof of the new target gives the paper's intersecting-pair conclusion. -/
theorem local_intersection_of_target (H : WeakSquarefreeNoncoverage)
    (D : Finset ℕ) (a : ℕ → ℤ) (hgt : ∀ d ∈ D, 1 < d)
    (hsq : ∀ d ∈ D, Squarefree d) (hcov : Covers D a) :
    ∃ d ∈ D, ∃ e ∈ D, d ≠ e ∧ LocalPair d e ∧
      a d ≡ a e [ZMOD (Nat.gcd d e : ℤ)] := by
  classical
  by_contra h
  apply H D a hgt hsq _ hcov
  rw [weakLocal_iff]
  intro d hd e he hne hp hc
  exact h ⟨d, hd, e, he, hne, hp, hc⟩

end NDCSGeneral
