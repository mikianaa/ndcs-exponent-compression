/- Two further centre-7 numerical certificates, using the shared row
   transitions and the sharpened universal second-moment tail. -/
import NDCSGeneral.Centre7Row1
import NDCSGeneral.Centre7Row5
import NDCSGeneral.FineTail
import NDCSGeneral.SingleCoreDistortion
import NDCSGeneral.Average7Complete

namespace NDCSGeneral
open NDCS CertStep GridCert SquarefreeGrid Finset Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem core7_exactRun_rows (r M : ℕ) :
    ∀ (ss : List Stage) (v : ℕ → ℝ),
    exactRun (singleCoreRows r 5) M ss v =
      ((r-1:ℕ):ℝ)*exactRun Centre7Row1.row M ss v+exactRun Centre7Row5.row M ss v
  | [],_ => by simp [exactRun]
  | (t,d)::ss,v => by
    simp only [exactRun,core7_exactRun_rows r M ss]
    simp only [singleCoreRows,Centre7Row1.row,Centre7Row5.row,rowsExactOn,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.cast_one,one_mul]
    ring

theorem centre7_five_prefix (M : ℕ) (hM : 48≤M) :
    exactRun (singleCoreRows 5 5) M stages delta0 / 5 < (9465:ℝ)/10000 := by
  rw [core7_exactRun_rows]
  have h1 := Centre7Row1.rowPrefix M hM
  have h5 := Centre7Row5.rowPrefix M hM
  norm_num at h1 h5 ⊢
  linarith

theorem centre7_six_prefix (M : ℕ) (hM : 48≤M) :
    exactRun (singleCoreRows 6 5) M stages delta0 / 6 < (793:ℝ)/1000 := by
  rw [core7_exactRun_rows]
  have h1 := Centre7Row1.rowPrefix M hM
  have h5 := Centre7Row5.rowPrefix M hM
  norm_num at h1 h5 ⊢
  linarith

theorem centre7_core_tail (r M hi : ℕ) (hr : 2≤r) (hhi : 48611≤hi)
    (qs : List ℕ) (hs : qs.Pairwise (· < ·)) (hmem : ∀ q∈qs, q∈primesBetween 48611 hi) :
    exactRun (singleCoreRows r 5) M (qs.map fun q => (q,q)) (lawAfter stages delta0)/(r:ℝ) ≤
      (rowSquareMass (singleCoreRows r 5):ℝ)*1600*Ptail 48611 hi/(r:ℝ) := by
  let v := lawAfter stages delta0
  have hnon : ∀ j, 0≤delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hzero : ∀ j, 0<j → delta0 j=0 := by intro j hj; simp [delta0,ne_of_gt hj]
  have hv : ∀ j, 0≤v j := lawAfter_nonneg _ _ denominators hnon
  have hv0 : ∀ j, stages.length<j → v j=0 := by
    intro j hj
    exact lawAfter_support _ _ 0 hzero j (by simpa using hj)
  have hq : ∀ q∈qs, 2≤q := fun q h => ((mem_filter.mp (hmem q h)).2).two_le
  have hm : moment 2 stages.length v≤1600 := by
    unfold v
    rw [actual_moment_product]
    exact mom2_bound
  have hn : 0≤moment 2 stages.length v := sum_nonneg (fun j _ => mul_nonneg (hv j) (by positivity))
  have htail := exact_tail_le (singleCoreRows r 5) M qs stages.length v hq hv hv0
  have hL := Ltail_le_Ptail qs 48611 hi hhi hs hmem
  have hpn := Ptail_nonneg 48611 hi
  have hnrows : (0:ℝ)≤rowSquareMass (singleCoreRows r 5) := Nat.cast_nonneg _
  calc _ ≤ (rowSquareMass (singleCoreRows r 5):ℝ)*moment 2 stages.length v*Ltail qs/(r:ℝ) :=
      div_le_div_of_nonneg_right htail (Nat.cast_nonneg _)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left hL (mul_nonneg hnrows hn)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hnrows) hpn)

theorem centre7_five_numerical (M hi : ℕ) (hM : 48≤M) (hhi : 48611≤hi)
    (qs : List ℕ) (hs : qs.Pairwise (· < ·)) (hmem : ∀ q∈qs, q∈primesBetween 48611 hi) :
    exactRun (singleCoreRows 5 5) M (stages++qs.map fun q => (q,q)) delta0/5 < 1 := by
  have hpre := centre7_five_prefix M hM
  have htail := centre7_core_tail 5 M hi (by decide) hhi qs hs hmem
  have hrow : rowSquareMass (singleCoreRows 5 5)=29 := by decide
  rw [hrow] at htail
  have hfine := fine_tail_any hi
  rw [exactRun_append]
  norm_num at htail hpre ⊢
  linarith

theorem centre7_six_numerical (M hi : ℕ) (hM : 48≤M) (hhi : 48611≤hi)
    (qs : List ℕ) (hs : qs.Pairwise (· < ·)) (hmem : ∀ q∈qs, q∈primesBetween 48611 hi) :
    exactRun (singleCoreRows 6 5) M (stages++qs.map fun q => (q,q)) delta0/6 < 1 := by
  have hpre := centre7_six_prefix M hM
  have htail := centre7_core_tail 6 M hi (by decide) hhi qs hs hmem
  have hrow : rowSquareMass (singleCoreRows 6 5)=30 := by decide
  rw [hrow] at htail
  have hfine := fine_tail_any hi
  rw [exactRun_append]
  norm_num at htail hpre ⊢
  linarith

end NDCSGeneral
