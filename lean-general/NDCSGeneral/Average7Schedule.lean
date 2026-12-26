/- Certified correspondence of the explicit stage data with the first
   5000 primes and the paper's ordinary threshold schedule. -/
import NDCSGeneral.Average7Prefix
import NDCS.Sieve

namespace NDCSGeneral
namespace Average7Prefix

open NDCS SquarefreeGrid GridCert

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def primes5000 : List ℕ := Sieve.sieve 2 48610 (List.range 221) 1

theorem mem_primes5000 {x : ℕ} : x ∈ primes5000 ↔ x.Prime ∧ x < 48612 := by
  unfold primes5000
  rw [Sieve.mem_sieve_iff_prime (le_refl 2)]
  · constructor
    · rintro ⟨-, h2, h3⟩
      exact ⟨h3, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.two_le, by omega, h1⟩
  · intro p _ hpp
    rw [List.mem_range]
    by_contra h
    have : 221 ≤ p := by omega
    nlinarith

theorem primes5000_sorted : primes5000.Pairwise (· < ·) :=
  Sieve.sieve_sorted _ _ _ _

theorem primes5000_length : primes5000.length = 5000 := by decide +kernel

theorem primes5000_eq_nth (k : ℕ) (hk : k < 5000) :
    primes5000[k]'(by rw [primes5000_length]; exact hk) = Nat.nth Nat.Prime k :=
  Sieve.getElem_eq_nth_prime primes5000_sorted (fun _ => mem_primes5000) k _

/-- Keep the original prime index when omitting the core prime 7.
    staticT is twice the ordinary threshold in the note; unlike old
    exponent-compression computations here its second argument is q. -/
def ordinaryStages : List ℕ → ℕ → List Stage
  | [], _ => []
  | q::qs, k =>
    if q = 7 then ordinaryStages qs (k+1) else
      (staticT k q, 2*q-staticT k q) :: ordinaryStages qs (k+1)

/-- The actual computed data are exactly the note's stages, not arbitrary
    numbers chosen to make the certificate small. -/
theorem stages_eq : ordinaryStages (primes5000.drop 2) 3 = stages := by decide +kernel

end Average7Prefix
end NDCSGeneral
