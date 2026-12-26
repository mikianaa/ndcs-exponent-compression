/-
# Verified weak squarefree noncoverage and corollaries
These statements have no unproved case-bound hypotheses. 
-/
import NDCSGeneral.Mixed7Routing
import NDCSGeneral.WeakConsequences
import NDCSGeneral.MinimalCover

namespace NDCSGeneral
open NDCS Finset

theorem weak_squarefree_noncoverage
    (D : Finset ℕ) (a : ℕ→ℤ)
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    (h : WeakLocal D a) : ¬ Covers D a :=
  weak_squarefree_verified D a hgt hsq h

/-- Squarefree covering systems must have a pair intersecting at a gcd
    dividing 30. The proved weak theorem only tests pairs where at least
    one modulus has at most three prime factors greater than five. -/
theorem gcd30_squarefree_noncoverage
    (D : Finset ℕ) (a : ℕ→ℤ) (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    (h : ∀ d∈D,∀ e∈D,d≠e→1<Nat.gcd d e→Nat.gcd d e∣30→
      ∀ x : ℤ,¬(InClass (a d) d x∧InClass (a e) e x)) : ¬ Covers D a :=
  gcd30_noncoverage_of_weak weak_squarefree_verified D a hgt hsq h

theorem weak_intersection_verified
    (D : Finset ℕ) (a : ℕ→ℤ) (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    (hcov : Covers D a) :
    ∃ d∈D,∃ e∈D,d≠e∧LocalPair d e∧(¬d∣e)∧(¬e∣d)∧
      a d≡a e [ZMOD (Nat.gcd d e : ℤ)] :=
  incomparable_local_intersection_of_target weak_squarefree_verified D a hgt hsq hcov


end NDCSGeneral
