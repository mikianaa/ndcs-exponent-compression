import NDCSGeneral.LocalCondition
import Mathlib.Data.Nat.Squarefree
namespace NDCSGeneral
open NDCS Finset

/-- The rank-limited local condition includes the unrestricted 30-test. -/
theorem gcd30_noncoverage_of_weak (H : WeakSquarefreeNoncoverage)
    (D : Finset ℕ) (a : ℕ→ℤ) (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    (h : ∀ d∈D,∀ e∈D,d≠e→1<Nat.gcd d e→Nat.gcd d e∣30→
      ∀ x : ℤ,¬(InClass (a d) d x∧InClass (a e) e x)) : ¬ Covers D a := by
  apply H D a hgt hsq
  intro d hd e he hne hp x
  exact h d hd e he hne hp.1 hp.2.1 x


end NDCSGeneral
