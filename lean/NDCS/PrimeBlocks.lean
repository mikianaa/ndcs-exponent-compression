/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Primes in dyadic blocks

The analytic tail replaces Dusart's bound by an elementary count. Every prime in `(n, 2n]` divides the
central binomial coefficient `C(2n, n) ≤ 4^n`, so the product of these primes is at most `4^n`. For
`n = 2^m` each such prime exceeds `2^m`, which gives

`#{primes in (2^m, 2^{m+1}]} · m ≤ 2^{m+1}`.
-/
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Order.Interval.Finset.Nat

namespace NDCS

open Finset

/-- The primes in `(n, 2n]`. -/
def blockPrimes (n : ℕ) : Finset ℕ := (Ioc n (2 * n)).filter Nat.Prime

/-- The product of the primes in `(n, 2n]` divides `C(2n, n)`. -/
theorem prod_blockPrimes_dvd (n : ℕ) : ∏ p ∈ blockPrimes n, p ∣ Nat.centralBinom n := by
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (mem_filter.mp hp).2.prime
  · intro p hp
    obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
    rw [mem_Ioc] at hpI
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact hpp.dvd_choose_add hpI.1 hpI.1 (by omega)

/-- The product of the primes in `(n, 2n]` is at most `4^n`. -/
theorem prod_blockPrimes_le (n : ℕ) : ∏ p ∈ blockPrimes n, p ≤ 4 ^ n :=
  (Nat.le_of_dvd (Nat.centralBinom_pos n) (prod_blockPrimes_dvd n)).trans
    (Nat.centralBinom_le_four_pow n)

/-- **Primes in a dyadic block.** `#{primes in (2^m, 2^{m+1}]} · m ≤ 2^{m+1}`. -/
theorem card_blockPrimes_mul_le (m : ℕ) :
    (blockPrimes (2 ^ m)).card * m ≤ 2 ^ (m + 1) := by
  have hlow : (2 ^ m) ^ (blockPrimes (2 ^ m)).card ≤ ∏ p ∈ blockPrimes (2 ^ m), p := by
    rw [← prod_const]
    apply prod_le_prod'
    intro p hp
    exact (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  have h : 2 ^ (m * (blockPrimes (2 ^ m)).card) ≤ 2 ^ (2 ^ (m + 1)) := by
    calc 2 ^ (m * (blockPrimes (2 ^ m)).card) = (2 ^ m) ^ (blockPrimes (2 ^ m)).card := by
          rw [pow_mul]
      _ ≤ ∏ p ∈ blockPrimes (2 ^ m), p := hlow
      _ ≤ 4 ^ (2 ^ m) := prod_blockPrimes_le _
      _ = 2 ^ (2 ^ (m + 1)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ, mul_comm]
  rw [mul_comm]
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

end NDCS
