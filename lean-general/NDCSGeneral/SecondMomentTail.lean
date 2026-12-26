/- Adapted from upstream NDCS.BlockTail (MIT), with a second-moment
   bound in place of the third moment. -/
import NDCS.BlockTail
import NDCSGeneral.Averaging

namespace NDCSGeneral
open NDCS Finset Real

section
variable (c : ℝ) (hc : 0 ≤ c)
include hc

theorem block_sum2_le (m₀ m : ℕ) (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m) :
    ∑ q ∈ blockPrimes (2 ^ m), growth c m₀ q / ((q : ℝ) - 1) ^ 2
      ≤ 2 ^ (m + 1) / m * exp (expo c m₀ m) / 4 ^ m := by
  have hm1 : 1 ≤ m := le_trans hm₀ hm
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
  have h4 : (0 : ℝ) < 4 ^ m := by positivity
  calc ∑ q ∈ blockPrimes (2 ^ m), growth c m₀ q / ((q : ℝ) - 1) ^ 2
      ≤ ∑ _q ∈ blockPrimes (2 ^ m), exp (expo c m₀ m) / 4 ^ m := by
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
        have hcube : (4 : ℝ) ^ m ≤ ((q : ℝ) - 1) ^ 2 := by
          calc (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
            _ ≤ ((q : ℝ) - 1) ^ 2 := pow_le_pow_left₀ (by positivity) hq1 2
        calc growth c m₀ q / ((q : ℝ) - 1) ^ 2 ≤ growth c m₀ q / 4 ^ m :=
              div_le_div_of_nonneg_left hg0 h4 hcube
          _ ≤ exp (expo c m₀ m) / 4 ^ m := div_le_div_of_nonneg_right hg h4.le
    _ = (blockPrimes (2 ^ m)).card * (exp (expo c m₀ m) / 4 ^ m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ (m + 1) / m * (exp (expo c m₀ m) / 4 ^ m) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [le_div_iff₀ hmr]
        exact_mod_cast card_blockPrimes_mul_le m
    _ = 2 ^ (m + 1) / m * exp (expo c m₀ m) / 4 ^ m := by ring


noncomputable def blockTerm2 (m₀ m : ℕ) : ℝ := 2 ^ (m + 1) / m * exp (expo c m₀ m) / 4 ^ m

/-- **Ratio of consecutive block terms.** -/
theorem blockTerm2_succ_le (m₀ m : ℕ) (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m) :
    blockTerm2 c m₀ (m + 1) ≤ blockTerm2 c m₀ m * (exp (2 * c / (m₀ + 1)) / 2) := by
  have hm1 : 1 ≤ m := le_trans hm₀ hm
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm1r : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have heq : blockTerm2 c m₀ (m + 1)
      = blockTerm2 c m₀ m * ((m : ℝ) / (m + 1) * exp (2 * c / ((m + 1 : ℕ) : ℝ)) / 2) := by
    rw [blockTerm2, blockTerm2, expo_succ c m₀ m (by omega), exp_add]
    push_cast
    field_simp
    ring
  rw [heq]
  have hB : 0 ≤ blockTerm2 c m₀ m := by unfold blockTerm2; positivity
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

theorem blockTerm2_le_geom (m₀ : ℕ) (hm₀ : 1 ≤ m₀) :
    ∀ i, blockTerm2 c m₀ (m₀ + i) ≤ blockTerm2 c m₀ m₀ * (exp (2 * c / (m₀ + 1)) / 2) ^ i
  | 0 => by simp
  | i + 1 => by
    have hρ : 0 ≤ exp (2 * c / (m₀ + 1)) / 2 := by positivity
    calc blockTerm2 c m₀ (m₀ + (i + 1)) = blockTerm2 c m₀ (m₀ + i + 1) := by rw [add_assoc]
      _ ≤ blockTerm2 c m₀ (m₀ + i) * (exp (2 * c / (m₀ + 1)) / 2) :=
          blockTerm2_succ_le c hc m₀ (m₀ + i) hm₀ (by omega)
      _ ≤ blockTerm2 c m₀ m₀ * (exp (2 * c / (m₀ + 1)) / 2) ^ i * (exp (2 * c / (m₀ + 1)) / 2) :=
          mul_le_mul_of_nonneg_right (blockTerm2_le_geom m₀ hm₀ i) hρ
      _ = _ := by rw [pow_succ]; ring

/-- **The geometric bound.** If `ρ = exp(2c/(m₀+1))/4 < 1`, the block terms add up to at most
`blockTerm2 m₀ / (1 - ρ)`. -/
theorem sum_blockTerm2_le (m₀ M : ℕ) (hm₀ : 1 ≤ m₀) (hρ : exp (2 * c / (m₀ + 1)) / 2 < 1) :
    ∑ m ∈ Ico m₀ M, blockTerm2 c m₀ m
      ≤ blockTerm2 c m₀ m₀ / (1 - exp (2 * c / (m₀ + 1)) / 2) := by
  have hρ0 : 0 ≤ exp (2 * c / (m₀ + 1)) / 2 := by positivity
  have hB : 0 ≤ blockTerm2 c m₀ m₀ := by unfold blockTerm2; positivity
  rw [sum_Ico_eq_sum_range]
  calc ∑ i ∈ range (M - m₀), blockTerm2 c m₀ (m₀ + i)
      ≤ ∑ i ∈ range (M - m₀), blockTerm2 c m₀ m₀ * (exp (2 * c / (m₀ + 1)) / 2) ^ i :=
        sum_le_sum (fun i _ => blockTerm2_le_geom c hc m₀ hm₀ i)
    _ = blockTerm2 c m₀ m₀ * ∑ i ∈ Ico 0 (M - m₀), (exp (2 * c / (m₀ + 1)) / 2) ^ i := by
        rw [mul_sum, range_eq_Ico]
    _ ≤ blockTerm2 c m₀ m₀ * ((exp (2 * c / (m₀ + 1)) / 2) ^ 0 / (1 - exp (2 * c / (m₀ + 1)) / 2)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hρ0 hρ) hB
    _ = _ := by rw [pow_zero]; ring

/-- **The tail, block by block.** -/
theorem tail2_le_blocks (m₀ M : ℕ) (hm₀ : 1 ≤ m₀) :
    ∑ q ∈ (Ioc (2 ^ m₀) (2 ^ M)).filter Nat.Prime, growth c m₀ q / ((q : ℝ) - 1) ^ 2
      ≤ ∑ m ∈ Ico m₀ M, blockTerm2 c m₀ m := by
  rw [primes_eq_blocks m₀ M, sum_biUnion (blocks_disjoint.subset (Set.subset_univ _))]
  exact sum_le_sum (fun m hm => block_sum2_le c hc m₀ m hm₀ (mem_Ico.mp hm).1)


end

/-- For threshold q/2, the positive-part stage cost is no more than
    the squared count divided by q squared. -/
theorem half_threshold_square (q x : ℝ) (hq : 0 < q) :
    (2/q) * hinge (q/2) x ≤ x^2/q^2 := by
  unfold hinge
  by_cases h : x-q/2 ≤ 0
  · rw [max_eq_right h, mul_zero]
    positivity
  · rw [max_eq_left (le_of_lt (lt_of_not_ge h))]
    have hn : 0 ≤ (x-q)^2 := sq_nonneg _
    apply (le_div_iff₀ (sq_pos_of_pos hq)).2
    field_simp
    nlinarith

/-- A rational upper bound for exp, by applying 1-y ≤ exp(-y)
    at y=x/8 and raising to the eighth power. -/
theorem exp_le_rational8 (x : ℝ) (hx : x < 8) :
    Real.exp x ≤ (1 / (1-x/8))^8 := by
  have hpos : 0 < 1-x/8 := by linarith
  have h := Real.add_one_le_exp (-x/8)
  rw [show -x/8 = -(x/8) by ring, Real.exp_neg] at h
  have hb : Real.exp (x/8) ≤ 1/(1-x/8) := by
    apply (le_div_iff₀ hpos).2
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (x/8)).le
    have hne := (Real.exp_pos (x/8)).ne'
    rw [inv_mul_cancel₀ hne] at h'
    nlinarith
  have hp := pow_le_pow_left₀ (Real.exp_nonneg _) hb 8
  rw [← Real.exp_nat_mul] at hp
  rw [show ((8:ℕ):ℝ)*(x/8) = x by push_cast; ring] at hp
  exact hp

/-- Uniform block bound for second-moment growth, based solely on the
    cardinality of a finite set of primes (or positive integers). -/
theorem growth_block_upper (S : Finset ℕ) (lo N : ℕ) (hlo : 0 < lo)
    (hS : ∀ p ∈ S, lo < p) (hN : S.card ≤ N) :
    (∏ p ∈ S, (1+6/(p:ℝ))) ≤ Real.exp (6*(N:ℝ)/lo) := by
  have hl : (0:ℝ) < lo := by exact_mod_cast hlo
  calc
    ∏ p ∈ S, (1+6/(p:ℝ)) ≤ ∏ p ∈ S, Real.exp (6/(p:ℝ)) := by
      apply prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        simpa [add_comm] using Real.add_one_le_exp (6/(p:ℝ))
    _ = Real.exp (∑ p ∈ S, 6/(p:ℝ)) := by rw [Real.exp_sum]
    _ ≤ Real.exp (6*(N:ℝ)/lo) := by
      apply Real.exp_le_exp.mpr
      calc ∑ p ∈ S, 6/(p:ℝ) ≤ ∑ _p ∈ S, 6/(lo:ℝ) := by
            apply sum_le_sum
            intro p hp
            exact div_le_div_of_nonneg_left (by norm_num) hl (by exact_mod_cast (hS p hp).le)
        _ = (S.card:ℝ) * (6/(lo:ℝ)) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ 6*(N:ℝ)/lo := by
            have hc : (S.card:ℝ) ≤ N := by exact_mod_cast hN
            calc (S.card:ℝ)*(6/(lo:ℝ)) ≤ N*(6/(lo:ℝ)) :=
                  mul_le_mul_of_nonneg_right hc (by positivity)
              _ = _ := by ring

/-- Cost of a whole block from initial second moment M with coefficient h2.
    At each stage, even the full-block product upper-bounds earlier growth. -/
theorem block_cost_second (S : Finset ℕ) (lo N : ℕ) (hlo : 0 < lo)
    (hS : ∀ p ∈ S, lo < p) (hN : S.card ≤ N)
    (M h2 F : ℝ) (hM : 0 ≤ M) (hh : 0 ≤ h2)
    (hF : Real.exp (6*(N:ℝ)/lo) ≤ F) :
    (∑ q ∈ S, h2*M*(∏ p ∈ S.filter (· < q), (1+6/(p:ℝ))) / ((q:ℝ)-1)^2) ≤
      h2*M*F*N/(lo:ℝ)^2 := by
  have hl : (0:ℝ) < lo := by exact_mod_cast hlo
  have hF0 : 0 ≤ F := (Real.exp_pos _).le.trans hF
  calc ∑ q ∈ S, h2*M*(∏ p ∈ S.filter (· < q), (1+6/(p:ℝ))) / ((q:ℝ)-1)^2
      ≤ ∑ _q ∈ S, h2*M*F/(lo:ℝ)^2 := by
        apply sum_le_sum
        intro q hq
        have hsub : (S.filter (· < q)).card ≤ N :=
          (card_le_card (filter_subset _ _)).trans hN
        have hg := (growth_block_upper (S.filter (· < q)) lo N hlo
          (fun p hp => hS p (mem_filter.mp hp).1) hsub).trans hF
        have hq' : (lo:ℝ) ≤ (q:ℝ)-1 := by
          have hn : lo+1 ≤ q := hS q hq
          have hn' : ((lo+1:ℕ):ℝ) ≤ q := by exact_mod_cast hn
          push_cast at hn'
          linarith
        have hg0 : 0 ≤ ∏ p ∈ S.filter (· < q), (1+6/(p:ℝ)) :=
          prod_nonneg (fun _ _ => by positivity)
        refine (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hh hM) hg0) (by positivity)
          (pow_le_pow_left₀ hl.le hq' 2)).trans ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg (mul_nonneg hh hM)) (by positivity)
    _ = (S.card:ℝ)*(h2*M*F/(lo:ℝ)^2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ h2*M*F*N/(lo:ℝ)^2 := by
        have hc : (S.card:ℝ) ≤ N := by exact_mod_cast hN
        calc (S.card:ℝ)*(h2*M*F/(lo:ℝ)^2) ≤ N*(h2*M*F/(lo:ℝ)^2) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = _ := by ring

/-- Certified rational upper bounds used for the six blocks and the
    geometric continuation. The constants intentionally round upwards. -/
theorem average7_exp_bounds :
    Real.exp (6*1550/48611 : ℝ) ≤ 5/4 ∧
    Real.exp (6*5800/65536 : ℝ) ≤ 7/4 ∧
    Real.exp (6*10800/131072 : ℝ) ≤ 17/10 ∧
    Real.exp (6*20400/262144 : ℝ) ≤ 33/20 ∧
    Real.exp (6*39000/524288 : ℝ) ≤ 8/5 ∧
    Real.exp (6*74000/1048576 : ℝ) ≤ 31/20 ∧
    Real.exp (12/21 : ℝ) ≤ 91/50 ∧ Real.exp (12/22 : ℝ) ≤ 9/5 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    first | exact (exp_le_rational8 _ (by norm_num)).trans (by norm_num)

end NDCSGeneral
