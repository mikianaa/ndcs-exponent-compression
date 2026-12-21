/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# The analytic tail by dyadic blocks

Beyond a point `2^{m₀}` the paper bounds each stage by its third moment. The moment grows by a factor
at most `1 + c/p` at each prime `p`, and the stage at `q` costs a multiple of `moment / (q - 1)^3`.
Instead of Dusart's bound we group the primes into dyadic blocks `(2^m, 2^{m+1}]`, which contain at most
`2^{m+1}/m` primes (`NDCS/PrimeBlocks.lean`). Writing

`G(q) = ∏_{2^{m₀} < p < q, p prime} (1 + c/p)`,

this file proves, for `q` in block `m ≥ m₀`, `G(q) ≤ exp(∑_{m₀ ≤ m' ≤ m} 2c/m')`, hence

`∑_{q prime in (2^{m₀}, 2^M]} G(q) / (q - 1)^3 ≤ ∑_{m₀ ≤ m < M} (2^{m+1}/m) exp(∑_{m'=m₀}^{m} 2c/m') / 8^m`.
-/
import NDCS.PrimeBlocks
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace NDCS

open Finset Real

/-- The growth factor from `2^{m₀}` up to (but excluding) `q`. -/
noncomputable def growth (c : ℝ) (m₀ q : ℕ) : ℝ :=
  ∏ p ∈ (Ioo (2 ^ m₀) q).filter Nat.Prime, (1 + c / p)

/-- The exponent `∑_{m₀ ≤ m' ≤ m} 2c/m'`. -/
noncomputable def expo (c : ℝ) (m₀ m : ℕ) : ℝ := ∑ m' ∈ Icc m₀ m, 2 * c / m'

/-- The primes below `2^{m+1}` above `2^{m₀}` lie in the blocks `m₀, …, m`. -/
theorem primes_sub_blocks (m₀ m q : ℕ) (hq : q ≤ 2 ^ (m + 1)) :
    (Ioo (2 ^ m₀) q).filter Nat.Prime ⊆ (Icc m₀ m).biUnion (fun m' => blockPrimes (2 ^ m')) := by
  intro p hp
  obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
  rw [mem_Ioo] at hpI
  rw [mem_biUnion]
  -- the block of `p` is `m' = log₂ (p - 1)`
  refine ⟨Nat.log 2 (p - 1), ?_, ?_⟩
  · rw [mem_Icc]
    have hp1 : 2 ^ m₀ ≤ p - 1 := by omega
    have hp2 : p - 1 < 2 ^ (m + 1) := by omega
    constructor
    · exact Nat.le_log_of_pow_le (by norm_num) hp1
    · have h1 : (1 : ℕ) ≤ 2 ^ m₀ := Nat.one_le_two_pow
      have := Nat.log_lt_of_lt_pow (show p - 1 ≠ 0 by omega) hp2
      omega
  · rw [blockPrimes, mem_filter, mem_Ioc]
    have hpos : p - 1 ≠ 0 := by
      have : 1 ≤ 2 ^ m₀ := Nat.one_le_two_pow
      omega
    have h1 := Nat.pow_log_le_self 2 hpos
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
    refine ⟨⟨by omega, ?_⟩, hpp⟩
    rw [pow_succ] at h2
    omega

theorem blocks_disjoint :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (fun m' => blockPrimes (2 ^ m')) := by
  intro a _ b _ hab
  rw [Function.onFun, disjoint_left]
  intro p hpa hpb
  have ha := (mem_Ioc.mp (mem_filter.mp hpa).1)
  have hb := (mem_Ioc.mp (mem_filter.mp hpb).1)
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at this
    omega
  · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at this
    omega

section

variable (c : ℝ) (hc : 0 ≤ c)
include hc

theorem one_le_factor (p : ℕ) : 1 ≤ 1 + c / p := by
  have : 0 ≤ c / p := div_nonneg hc (Nat.cast_nonneg p)
  linarith

/-- One block multiplies the growth by at most `exp(2c/m)`. -/
theorem block_prod_le (m : ℕ) (hm : 1 ≤ m) :
    ∏ p ∈ blockPrimes (2 ^ m), (1 + c / p) ≤ exp (2 * c / m) := by
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  calc ∏ p ∈ blockPrimes (2 ^ m), (1 + c / p)
      ≤ ∏ _p ∈ blockPrimes (2 ^ m), exp (c / 2 ^ m) := by
        apply prod_le_prod
        · intro p _; exact le_trans zero_le_one (one_le_factor c hc p)
        · intro p hp
          have hp' : (2 : ℝ) ^ m < p := by
            have := (mem_Ioc.mp (mem_filter.mp hp).1).1
            exact_mod_cast this
          calc 1 + c / p ≤ exp (c / p) := by
                have := add_one_le_exp (c / p); linarith
            _ ≤ exp (c / 2 ^ m) := by
                apply exp_le_exp.mpr
                exact div_le_div_of_nonneg_left hc h2m hp'.le
    _ = exp ((blockPrimes (2 ^ m)).card * (c / 2 ^ m)) := by
        rw [prod_const, ← exp_nat_mul]
    _ ≤ exp (2 * c / m) := by
        apply exp_le_exp.mpr
        have hcard := card_blockPrimes_mul_le m
        have hcard' : ((blockPrimes (2 ^ m)).card : ℝ) * m ≤ 2 ^ (m + 1) := by exact_mod_cast hcard
        have hmr : (0 : ℝ) < m := by exact_mod_cast hm
        rw [mul_div_assoc', div_le_div_iff₀ h2m hmr]
        have : ((blockPrimes (2 ^ m)).card : ℝ) * c * m ≤ 2 ^ (m + 1) * c := by
          calc ((blockPrimes (2 ^ m)).card : ℝ) * c * m
              = ((blockPrimes (2 ^ m)).card * m) * c := by ring
            _ ≤ 2 ^ (m + 1) * c := mul_le_mul_of_nonneg_right hcard' hc
        calc ((blockPrimes (2 ^ m)).card : ℝ) * c * m ≤ 2 ^ (m + 1) * c := this
          _ = 2 * c * 2 ^ m := by ring

/-- **Growth up to block `m`.** -/
theorem growth_le (m₀ m q : ℕ) (hm₀ : 1 ≤ m₀) (hq : q ≤ 2 ^ (m + 1)) :
    growth c m₀ q ≤ exp (expo c m₀ m) := by
  calc growth c m₀ q
      ≤ ∏ p ∈ (Icc m₀ m).biUnion (fun m' => blockPrimes (2 ^ m')), (1 + c / p) := by
        have hsub := primes_sub_blocks m₀ m q hq
        rw [← prod_sdiff hsub]
        have h1 : 1 ≤ ∏ p ∈ (Icc m₀ m).biUnion (fun m' => blockPrimes (2 ^ m'))
            \ (Ioo (2 ^ m₀) q).filter Nat.Prime, (1 + c / p) := by
          calc (1 : ℝ) = ∏ _p ∈ (Icc m₀ m).biUnion (fun m' => blockPrimes (2 ^ m'))
                \ (Ioo (2 ^ m₀) q).filter Nat.Prime, (1 : ℝ) := by rw [prod_const_one]
            _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun p _ => one_le_factor c hc p)
        have h0 : 0 ≤ ∏ p ∈ (Ioo (2 ^ m₀) q).filter Nat.Prime, (1 + c / p) :=
          prod_nonneg (fun p _ => le_trans zero_le_one (one_le_factor c hc p))
        unfold growth
        nlinarith
    _ = ∏ m' ∈ Icc m₀ m, ∏ p ∈ blockPrimes (2 ^ m'), (1 + c / p) := by
        rw [prod_biUnion (blocks_disjoint.subset (Set.subset_univ _))]
    _ ≤ ∏ m' ∈ Icc m₀ m, exp (2 * c / m') := by
        apply prod_le_prod
        · intro m' _
          exact prod_nonneg (fun p _ => le_trans zero_le_one (one_le_factor c hc p))
        · intro m' hm'
          exact block_prod_le c hc m' (le_trans hm₀ (mem_Icc.mp hm').1)
    _ = exp (expo c m₀ m) := by rw [expo, exp_sum]

/-- **The sum over one block.** -/
theorem block_sum_le (m₀ m : ℕ) (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m) :
    ∑ q ∈ blockPrimes (2 ^ m), growth c m₀ q / ((q : ℝ) - 1) ^ 3
      ≤ 2 ^ (m + 1) / m * exp (expo c m₀ m) / 8 ^ m := by
  have hm1 : 1 ≤ m := le_trans hm₀ hm
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
  have h8 : (0 : ℝ) < 8 ^ m := by positivity
  calc ∑ q ∈ blockPrimes (2 ^ m), growth c m₀ q / ((q : ℝ) - 1) ^ 3
      ≤ ∑ _q ∈ blockPrimes (2 ^ m), exp (expo c m₀ m) / 8 ^ m := by
        apply sum_le_sum
        intro q hq
        have hqI := mem_Ioc.mp (mem_filter.mp hq).1
        have hq1 : (2 : ℝ) ^ m ≤ (q : ℝ) - 1 := by
          have : 2 ^ m + 1 ≤ q := hqI.1
          have : ((2 ^ m + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast this
          push_cast at this; linarith
        have hg := growth_le c hc m₀ m q hm₀ (by rw [pow_succ]; omega)
        have hg0 : 0 ≤ growth c m₀ q :=
          prod_nonneg (fun p _ => le_trans zero_le_one (one_le_factor c hc p))
        have hcube : (8 : ℝ) ^ m ≤ ((q : ℝ) - 1) ^ 3 := by
          calc (8 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
            _ ≤ ((q : ℝ) - 1) ^ 3 := pow_le_pow_left₀ (by positivity) hq1 3
        calc growth c m₀ q / ((q : ℝ) - 1) ^ 3 ≤ growth c m₀ q / 8 ^ m :=
              div_le_div_of_nonneg_left hg0 h8 hcube
          _ ≤ exp (expo c m₀ m) / 8 ^ m := div_le_div_of_nonneg_right hg h8.le
    _ = (blockPrimes (2 ^ m)).card * (exp (expo c m₀ m) / 8 ^ m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ (m + 1) / m * (exp (expo c m₀ m) / 8 ^ m) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [le_div_iff₀ hmr]
        exact_mod_cast card_blockPrimes_mul_le m
    _ = 2 ^ (m + 1) / m * exp (expo c m₀ m) / 8 ^ m := by ring

end

/-- The primes in `(2^{m₀}, 2^M]` are the union of the blocks `m₀ ≤ m < M`. -/
theorem primes_eq_blocks (m₀ M : ℕ) :
    (Ioc (2 ^ m₀) (2 ^ M)).filter Nat.Prime = (Ico m₀ M).biUnion (fun m => blockPrimes (2 ^ m)) := by
  ext p
  simp only [mem_filter, mem_Ioc, mem_biUnion, mem_Ico, blockPrimes]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    have h0 : (1 : ℕ) ≤ 2 ^ m₀ := Nat.one_le_two_pow
    refine ⟨Nat.log 2 (p - 1), ⟨Nat.le_log_of_pow_le (by norm_num) (by omega), ?_⟩, ⟨?_, ?_⟩, hp⟩
    · have := Nat.log_lt_of_lt_pow (show p - 1 ≠ 0 by omega) (show p - 1 < 2 ^ M by omega)
      exact this
    · have := Nat.pow_log_le_self 2 (show p - 1 ≠ 0 by omega); omega
    · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
      rw [pow_succ] at this; omega
  · rintro ⟨m, ⟨hm1, hm2⟩, ⟨h1, h2⟩, hp⟩
    refine ⟨⟨?_, ?_⟩, hp⟩
    · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hm1; omega
    · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show m + 1 ≤ M by omega)
      rw [pow_succ] at this; omega

section

variable (c : ℝ) (hc : 0 ≤ c)
include hc

/-- The block terms. -/
noncomputable def blockTerm (m₀ m : ℕ) : ℝ := 2 ^ (m + 1) / m * exp (expo c m₀ m) / 8 ^ m

omit hc in
theorem expo_succ (m₀ m : ℕ) (hm : m₀ ≤ m + 1) :
    expo c m₀ (m + 1) = expo c m₀ m + 2 * c / ((m + 1 : ℕ) : ℝ) := by
  rw [expo, expo, sum_Icc_succ_top hm]

/-- **Ratio of consecutive block terms.** -/
theorem blockTerm_succ_le (m₀ m : ℕ) (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m) :
    blockTerm c m₀ (m + 1) ≤ blockTerm c m₀ m * (exp (2 * c / (m₀ + 1)) / 4) := by
  have hm1 : 1 ≤ m := le_trans hm₀ hm
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm1r : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have heq : blockTerm c m₀ (m + 1)
      = blockTerm c m₀ m * ((m : ℝ) / (m + 1) * exp (2 * c / ((m + 1 : ℕ) : ℝ)) / 4) := by
    rw [blockTerm, blockTerm, expo_succ c m₀ m (by omega), exp_add]
    push_cast
    field_simp
    ring
  rw [heq]
  have hB : 0 ≤ blockTerm c m₀ m := by unfold blockTerm; positivity
  apply mul_le_mul_of_nonneg_left _ hB
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hfrac : (m : ℝ) / (m + 1) ≤ 1 := by rw [div_le_one hm1r]; linarith
  have hexp : exp (2 * c / ((m + 1 : ℕ) : ℝ)) ≤ exp (2 * c / (m₀ + 1)) := by
    apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    push_cast
    have : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  calc (m : ℝ) / (m + 1) * exp (2 * c / ((m + 1 : ℕ) : ℝ))
      ≤ 1 * exp (2 * c / (m₀ + 1)) :=
        mul_le_mul hfrac hexp (exp_pos _).le zero_le_one
    _ = exp (2 * c / (m₀ + 1)) := one_mul _

theorem blockTerm_le_geom (m₀ : ℕ) (hm₀ : 1 ≤ m₀) :
    ∀ i, blockTerm c m₀ (m₀ + i) ≤ blockTerm c m₀ m₀ * (exp (2 * c / (m₀ + 1)) / 4) ^ i
  | 0 => by simp
  | i + 1 => by
    have hρ : 0 ≤ exp (2 * c / (m₀ + 1)) / 4 := by positivity
    calc blockTerm c m₀ (m₀ + (i + 1)) = blockTerm c m₀ (m₀ + i + 1) := by rw [add_assoc]
      _ ≤ blockTerm c m₀ (m₀ + i) * (exp (2 * c / (m₀ + 1)) / 4) :=
          blockTerm_succ_le c hc m₀ (m₀ + i) hm₀ (by omega)
      _ ≤ blockTerm c m₀ m₀ * (exp (2 * c / (m₀ + 1)) / 4) ^ i * (exp (2 * c / (m₀ + 1)) / 4) :=
          mul_le_mul_of_nonneg_right (blockTerm_le_geom m₀ hm₀ i) hρ
      _ = _ := by rw [pow_succ]; ring

/-- **The geometric bound.** If `ρ = exp(2c/(m₀+1))/4 < 1`, the block terms add up to at most
`blockTerm m₀ / (1 - ρ)`. -/
theorem sum_blockTerm_le (m₀ M : ℕ) (hm₀ : 1 ≤ m₀) (hρ : exp (2 * c / (m₀ + 1)) / 4 < 1) :
    ∑ m ∈ Ico m₀ M, blockTerm c m₀ m
      ≤ blockTerm c m₀ m₀ / (1 - exp (2 * c / (m₀ + 1)) / 4) := by
  have hρ0 : 0 ≤ exp (2 * c / (m₀ + 1)) / 4 := by positivity
  have hB : 0 ≤ blockTerm c m₀ m₀ := by unfold blockTerm; positivity
  rw [sum_Ico_eq_sum_range]
  calc ∑ i ∈ range (M - m₀), blockTerm c m₀ (m₀ + i)
      ≤ ∑ i ∈ range (M - m₀), blockTerm c m₀ m₀ * (exp (2 * c / (m₀ + 1)) / 4) ^ i :=
        sum_le_sum (fun i _ => blockTerm_le_geom c hc m₀ hm₀ i)
    _ = blockTerm c m₀ m₀ * ∑ i ∈ Ico 0 (M - m₀), (exp (2 * c / (m₀ + 1)) / 4) ^ i := by
        rw [mul_sum, range_eq_Ico]
    _ ≤ blockTerm c m₀ m₀ * ((exp (2 * c / (m₀ + 1)) / 4) ^ 0 / (1 - exp (2 * c / (m₀ + 1)) / 4)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hρ0 hρ) hB
    _ = _ := by rw [pow_zero]; ring

/-- **The tail, block by block.** -/
theorem tail_le_blocks (m₀ M : ℕ) (hm₀ : 1 ≤ m₀) :
    ∑ q ∈ (Ioc (2 ^ m₀) (2 ^ M)).filter Nat.Prime, growth c m₀ q / ((q : ℝ) - 1) ^ 3
      ≤ ∑ m ∈ Ico m₀ M, blockTerm c m₀ m := by
  rw [primes_eq_blocks m₀ M, sum_biUnion (blocks_disjoint.subset (Set.subset_univ _))]
  exact sum_le_sum (fun m hm => block_sum_le c hc m₀ m hm₀ (mem_Ico.mp hm).1)

end

end NDCS
