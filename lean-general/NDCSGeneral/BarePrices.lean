/- Prices for restoring a missing bare core support at one stage.
   These are independent of the arithmetic application. -/
import NDCSGeneral.GeneralTwoStarArithmetic

namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid

theorem lawAfter_total_mass (ss : List Stage) :
    ∑ j∈range (ss.length+1), lawAfter ss delta0 j=1 := by
  have h := actual_moment_product 0 ss
  unfold moment momentProduct at h
  simp at h
  exact h

theorem rowPhi_bare_diff_le (t d r h j : ℕ) (hd : 0<d) :
    rowPhi t d 0 h j-rowPhi t d r h j≤2*(r:ℝ)/d := by
  unfold rowPhi NDCS.pos
  simp only [Nat.cast_zero,mul_zero,sub_zero]
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  rw [← sub_div]
  apply (div_le_div_iff_of_pos_right hdR).2
  have hmax : max (2*(h:ℝ)*2^j-t) 0 ≤
      max (2*(h:ℝ)*2^j-t-2*r) 0+2*r := by
    apply max_le
    · have h := le_max_left (2*(h:ℝ)*2^j-t-2*r) 0
      linarith
    · have h := le_max_right (2*(h:ℝ)*2^j-t-2*r) 0
      positivity
  linarith

noncomputable def barePrice (r h w t d : ℕ) (ss : List Stage) : ℝ :=
  (∑ j∈range (ss.length+1), lawAfter ss delta0 j*(rowPhi t d 0 h j-rowPhi t d w h j))/(r:ℝ)

theorem barePrice_le (r h w t d : ℕ) (hr : 0<r) (hd : 0<d)
    (ss : List Stage) (hden : ∀ s∈ss, 2≤s.2) :
    barePrice r h w t d ss ≤ (2*(w:ℝ)/d)/(r:ℝ) := by
  have hnon : ∀ j, 0≤delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hv := lawAfter_nonneg ss delta0 hden hnon
  unfold barePrice
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc _ ≤ ∑ j∈range (ss.length+1), lawAfter ss delta0 j*(2*(w:ℝ)/d) :=
      sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (rowPhi_bare_diff_le t d w h j hd) (hv j))
    _ = _ := by rw [← sum_mul,lawAfter_total_mass,one_mul]

theorem rowPhi_bare_diff_nonneg (t d r h j : ℕ) :
    0≤rowPhi t d 0 h j-rowPhi t d r h j := by
  unfold rowPhi NDCS.pos
  apply sub_nonneg.mpr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply max_le_max _ le_rfl
  push_cast
  linarith [show (0:ℝ)≤r by exact_mod_cast Nat.zero_le r]

theorem barePrice_nonneg (r h w t d : ℕ) (ss : List Stage) (hden : ∀ s∈ss, 2≤s.2) :
    0≤barePrice r h w t d ss := by
  have hnon : ∀ j, 0≤delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hv := lawAfter_nonneg ss delta0 hden hnon
  unfold barePrice
  exact div_nonneg (sum_nonneg (fun j _ => mul_nonneg (hv j) (rowPhi_bare_diff_nonneg t d w h j))) (Nat.cast_nonneg _)

/-- At most two paid bare supports: one special price at index 0, all
    remaining prices bounded by the common second price. -/
theorem sum_two_prices_bound (T : Finset ℕ) (hT : T.card≤2) (price : ℕ → ℝ)
    (h0 : price 0≤1/4) (hrest : ∀ k∈T, k≠0 → price k≤1/10) :
    ∑ k∈T, price k ≤ (35:ℝ)/100 := by
  by_cases h : 0∈T
  · have hcard : (T.erase 0).card≤1 := by rw [card_erase_of_mem h]; omega
    have hsum : (∑ k∈T.erase 0, price k)≤(1/10:ℝ) := by
      calc _ ≤ ∑ _k∈T.erase 0, (1/10:ℝ) :=
          sum_le_sum (fun k hk => hrest k (mem_erase.mp hk).2 (mem_erase.mp hk).1)
        _ = ((T.erase 0).card:ℝ)*(1/10) := by simp
        _ ≤ _ := by
          have hh : ((T.erase 0).card:ℝ)≤1 := by exact_mod_cast hcard
          linarith
    rw [← sum_erase_add _ _ h]
    linarith
  · calc _ ≤ ∑ _k∈T, (1/10:ℝ) := sum_le_sum (fun k hk => hrest k hk (by intro he; subst k; exact h hk))
      _ = (T.card:ℝ)*(1/10) := by simp
      _ ≤ _ := by
        have hh : (T.card:ℝ)≤2 := by exact_mod_cast hT
        linarith

end NDCSGeneral
