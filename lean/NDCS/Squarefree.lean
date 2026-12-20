/-
Copyright (c) 2026. Released under the MIT license (see LICENSE at the repository root).

# Corollary 2 from Theorem 4

Theorem 4 of the paper (computer-assisted, **not formalized here**) states that no NDCS exists
when the least common multiple of the moduli has exponent at most one at each of the primes
`2, 3, 5, 7, 11, 13`.  We record it as the proposition `SixPrimeTheorem` and prove, with it as an
explicit hypothesis, the square-free consequence (Corollary 2), in both of its forms.

Nothing here is an `axiom`: every result that depends on Theorem 4 takes `SixPrimeTheorem` as an
argument, so `#print axioms` shows only the standard axioms of Lean.
-/
import NDCS.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.NormNum.Prime

namespace NDCS

/-- The six small primes of Theorem 4. -/
def sixPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13}

/-- **Theorem 4** (paper, computer-assisted; stated, not proved, here).
If `v_p(lcm D) ≤ 1` for each of the six small primes `p`, then no assignment is an NDCS. -/
def SixPrimeTheorem : Prop :=
  ∀ (D : Finset ℕ) (a : ℕ → ℤ), (∀ p ∈ sixPrimes, ¬ p ^ 2 ∣ D.lcm id) → ¬ IsNDCS D a

/-- For a prime `p` and a two-element lcm: `p ^ 2 ∣ lcm m n` forces `p ^ 2 ∣ m` or `p ^ 2 ∣ n`. -/
theorem sq_dvd_lcm {p m n : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hn : n ≠ 0)
    (h : p ^ 2 ∣ Nat.lcm m n) : p ^ 2 ∣ m ∨ p ^ 2 ∣ n := by
  have hl : Nat.lcm m n ≠ 0 := Nat.lcm_ne_zero hm hn
  rw [hp.pow_dvd_iff_le_factorization hl, Nat.factorization_lcm hm hn] at h
  rw [hp.pow_dvd_iff_le_factorization hm, hp.pow_dvd_iff_le_factorization hn]
  simp only [Finsupp.sup_apply] at h
  rcases le_total (m.factorization p) (n.factorization p) with hle | hle
  · right; exact le_trans h (by simp [hle])
  · left; exact le_trans h (by simp [hle])

/-- A prime square dividing the lcm of a finite set of nonzero numbers divides one of them. -/
theorem sq_dvd_finset_lcm {p : ℕ} (hp : p.Prime) :
    ∀ D : Finset ℕ, (∀ d ∈ D, d ≠ 0) → p ^ 2 ∣ D.lcm id → ∃ d ∈ D, p ^ 2 ∣ d := by
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _ h
    simp only [Finset.lcm_empty] at h
    exact absurd (Nat.le_of_dvd one_pos h) (by
      have := hp.two_le; nlinarith)
  | insert x s hx ih =>
    intro hne h
    rw [Finset.lcm_insert] at h
    have hx0 : x ≠ 0 := hne x (Finset.mem_insert_self x s)
    have hs0 : ∀ d ∈ s, d ≠ 0 := fun d hd => hne d (Finset.mem_insert_of_mem hd)
    have hl0 : s.lcm id ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]; simpa using fun h0 => hs0 0 h0 rfl
    rcases sq_dvd_lcm hp hx0 hl0 (by simpa [lcm] using h) with h1 | h1
    · exact ⟨x, Finset.mem_insert_self x s, h1⟩
    · obtain ⟨d, hd, hd2⟩ := ih hs0 h1
      exact ⟨d, Finset.mem_insert_of_mem hd, hd2⟩

/-- A square-free number is not divisible by the square of a prime. -/
theorem not_sq_dvd_of_squarefree {p d : ℕ} (hp : p.Prime) (hd : Squarefree d) : ¬ p ^ 2 ∣ d := by
  intro h
  have : IsUnit p := hd p (by simpa [pow_two] using h)
  exact hp.not_isUnit this

/-- **Corollary 2** (conditional on Theorem 4): there is no NDCS with square-free moduli. -/
theorem no_squarefree_NDCS (h4 : SixPrimeTheorem) (D : Finset ℕ) (a : ℕ → ℤ)
    (hsq : ∀ d ∈ D, Squarefree d) : ¬ IsNDCS D a := by
  intro hN
  apply h4 D a _ hN
  intro p hp hdiv
  have hpp : p.Prime := by
    simp only [sixPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hne : ∀ d ∈ D, d ≠ 0 := fun d hd => by have := hN.1 d hd; omega
  obtain ⟨d, hd, hd2⟩ := sq_dvd_finset_lcm hpp D hne hdiv
  exact not_sq_dvd_of_squarefree hpp (hsq d hd) hd2

/-- **Corollary 2**, displayed form (conditional on Theorem 4): in every covering of `ℤ` by one
class for each of finitely many distinct square-free moduli greater than one, some two classes
with distinct, non-coprime moduli `d, e` satisfy `a d ≡ a e (mod gcd d e)`, i.e. they meet. -/
theorem squarefree_cover_has_intersection (h4 : SixPrimeTheorem) (D : Finset ℕ) (a : ℕ → ℤ)
    (hgt : ∀ d ∈ D, 1 < d) (hsq : ∀ d ∈ D, Squarefree d) (hcov : Covers D a) :
    ∃ d ∈ D, ∃ e ∈ D, d ≠ e ∧ 1 < Nat.gcd d e ∧ a d ≡ a e [ZMOD (Nat.gcd d e : ℤ)] := by
  by_contra hcon
  apply no_squarefree_NDCS h4 D a hsq
  refine ⟨hgt, ?_, hcov⟩
  rw [isND_iff]
  intro d hd e he hde hg hcong
  exact hcon ⟨d, hd, e, he, hde, hg, hcong⟩

end NDCS
