import NDCSGeneral.BlockMoments
namespace NDCSGeneral
open NDCS Finset Real
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Ptail3_after_25 (m : ℕ) :
    Ptail3 (2^25) (2^m) ≤
      (2:ℝ)^26/25*(334205/100000)/(8:ℝ)^25/(1-79482/100000) := by
  have h25 : exp (2*14/(25:ℝ)) ≤ (334205:ℝ)/100000 := by
    apply (exp_le_rational8 _ (by norm_num)).trans
    norm_num
  have h26 : exp (2*14/(26:ℝ))/4 ≤ (79482:ℝ)/100000 := by
    have h := exp_le_rational8 (2*14/(26:ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hr : exp (2*14/((25:ℕ)+1):ℝ)/4 < 1 := by
    norm_num at h26 ⊢
    linarith
  have h := tail_le_blocks 14 (by norm_num) 25 m (by decide)
  have h' := sum_blockTerm_le 14 (by norm_num) 25 m (by decide) hr
  have hsum := h.trans h'
  have heq : Ptail3 (2^25) (2^m) =
      ∑ q ∈ (Ioc (2^25) (2^m)).filter Nat.Prime, growth 14 25 q / ((q:ℝ)-1)^3 := by
    unfold Ptail3 primesBetween
    apply sum_congr rfl
    intro q hq
    have hq0 : 2^25 < q := (mem_Ioc.mp (mem_filter.mp hq).1).1
    have he : (Ioc (2^25) (q-1)).filter Nat.Prime = (Ioo (2^25) q).filter Nat.Prime := by
      ext p
      simp only [mem_filter,mem_Ioc,mem_Ioo]
      have hpq : 0 < q := by omega
      constructor
      · rintro ⟨⟨h1,h2⟩,h3⟩
        exact ⟨⟨h1,by omega⟩,h3⟩
      · rintro ⟨⟨h1,h2⟩,h3⟩
        exact ⟨⟨h1,by omega⟩,h3⟩
    rw [Pgrowth3,primesBetween,growth,he]
  rw [heq]
  have hterm : blockTerm 14 25 25 ≤ (2:ℝ)^26/25*(334205/100000)/(8:ℝ)^25 := by
    unfold blockTerm expo
    rw [Icc_self,sum_singleton]
    norm_num at h25 ⊢
    linarith
  have hden : (0:ℝ) < 1-exp (2*14/((25:ℕ)+1):ℝ)/4 := by linarith
  have hden' : (1:ℝ)-79482/100000 ≤ 1-exp (2*14/((25:ℕ)+1):ℝ)/4 := by
    norm_num at h26 ⊢
    linarith
  have hn : (0:ℝ) ≤ (2:ℝ)^26/25*(334205/100000)/(8:ℝ)^25 := by positivity
  refine hsum.trans ?_
  refine (div_le_div_of_nonneg_right hterm hden.le).trans ?_
  exact div_le_div_of_nonneg_left hn (by norm_num) hden'
theorem tail3_after_25_any (hi : ℕ) :
    Ptail3 33554432 hi<(1159:ℝ)/10^18 := by
  have h0 : hi<2^hi := Nat.lt_pow_self (by decide)
  have hh : hi≤2^(max 25 hi) := h0.le.trans
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (le_max_right _ _))
  have h := (Ptail3_mono 33554432 hh).trans (Ptail3_after_25 (max 25 hi))
  norm_num at h ⊢
  linarith

end NDCSGeneral
