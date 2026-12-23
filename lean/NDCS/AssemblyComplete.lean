import NDCS.AssemblyPartial
import NDCS.ListMixed7Actual
import NDCS.Theorem1

namespace NDCS.Assembly

/-- Unconditional Theorem 4: no NDCS has square-free exponents at all six small primes. -/
theorem sixPrimeTheorem : SixPrimeTheorem :=
  sixPrimeTheorem_of_mixed7 (fun _ _ _ _ ctx h=>ListInst.case_mixed7 ctx h)

/-- Theorem 1, with the six-prime theorem discharged. -/
theorem theorem1_verified (l : List ℕ) (hl : ∀ q ∈ l, q.Prime)
    (hsix : ∀ q ∈ sixPrimes, q ∈ l) (D : Finset ℕ) (a : ℕ → ℤ) (hc : CostOK l D) :
    ¬ IsNDCS D a := NDCS.theorem1 sixPrimeTheorem l hl hsix D a hc

/-- Corollary 2, with no unproved mathematical premise. -/
theorem no_squarefree_NDCS_verified (D : Finset ℕ) (a : ℕ → ℤ)
    (hsq : ∀ d ∈ D, Squarefree d) : ¬ IsNDCS D a :=
  NDCS.no_squarefree_NDCS sixPrimeTheorem D a hsq

#print axioms sixPrimeTheorem
#print axioms theorem1_verified
#print axioms no_squarefree_NDCS_verified

end NDCS.Assembly

