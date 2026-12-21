/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# From integers to prime-power coordinates

The paper works on "the CRT product of prime-power coordinates". This file gives the bridge used for
coverage: if a family of classes covers `ℤ` and every modulus has exponent at most `e p` at each prime
`p ∈ ps`, then every tuple of residues `r p` modulo `p ^ e p` lies in some class, in the sense that
`r p ≡ b_i (mod p ^ v_p(n_i))` for every `p ∈ ps`.
-/
import NDCS.NormalForm
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic

namespace NDCS

open Finset

/-- **Coverage of the product of prime-power coordinates.** -/
theorem cover_tuple {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (hcov : CoversFam I n b)
    (ps : Finset ℕ) (hps : ∀ p ∈ ps, p.Prime) (e : ℕ → ℕ)
    (hn : ∀ i ∈ I, ∀ p ∈ ps, (n i).factorization p ≤ e p) (r : ℕ → ℕ) :
    ∃ i ∈ I, ∀ p ∈ ps, (r p : ℤ) ≡ b i [ZMOD ((p ^ (n i).factorization p : ℕ) : ℤ)] := by
  have hs : ∀ p ∈ ps, p ^ e p ≠ 0 := fun p hp => pow_ne_zero _ (hps p hp).ne_zero
  have pp : Set.Pairwise (ps : Set ℕ) (Function.onFun Nat.Coprime fun p => p ^ e p) := by
    intro p hp q hq hpq
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hps p hp) (hps q hq)).mpr hpq)
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset r (fun p => p ^ e p) ps hs pp
  obtain ⟨i, hi, hki⟩ := hcov (k : ℤ)
  refine ⟨i, hi, fun p hp => ?_⟩
  have h1 : ((p ^ (n i).factorization p : ℕ) : ℤ) ∣ (n i : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd (n i) p)
  have h2 : ((p ^ (n i).factorization p : ℕ) : ℤ) ∣ ((p ^ e p : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (hn i hi p hp))
  have hkb : (k : ℤ) ≡ b i [ZMOD ((p ^ (n i).factorization p : ℕ) : ℤ)] :=
    Int.ModEq.of_dvd h1 hki
  have hkr : (k : ℤ) ≡ (r p : ℤ) [ZMOD ((p ^ (n i).factorization p : ℕ) : ℤ)] :=
    Int.ModEq.of_dvd h2 (Int.natCast_modEq_iff.mpr (hk p hp))
  exact hkr.symm.trans hkb

end NDCS
