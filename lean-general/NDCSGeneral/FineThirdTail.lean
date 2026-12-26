import NDCSGeneral.ThirdMomentTail
import NDCSGeneral.FineTail
namespace NDCSGeneral
open NDCS Finset Real
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem Ptail3_after_23 (m : ℕ) :
    Ptail3 (2^23) (2^m) ≤
      (2:ℝ)^24/23*(374582/100000)/(8:ℝ)^23/(1-88227/100000) := by
  have h23 : exp (2*14/(23:ℝ)) ≤ (374582:ℝ)/100000 := by
    apply (exp_le_rational8 _ (by norm_num)).trans
    norm_num
  have h24 : exp (2*14/(24:ℝ))/4 ≤ (88227:ℝ)/100000 := by
    have h := exp_le_rational8 (2*14/(24:ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hr : exp (2*14/((23:ℕ)+1):ℝ)/4 < 1 := by
    norm_num at h24 ⊢
    linarith
  have h := tail_le_blocks 14 (by norm_num) 23 m (by decide)
  have h' := sum_blockTerm_le 14 (by norm_num) 23 m (by decide) hr
  have hsum := h.trans h'
  have heq : Ptail3 (2^23) (2^m) =
      ∑ q ∈ (Ioc (2^23) (2^m)).filter Nat.Prime, growth 14 23 q / ((q:ℝ)-1)^3 := by
    unfold Ptail3 primesBetween
    apply sum_congr rfl
    intro q hq
    have hq0 : 2^23 < q := (mem_Ioc.mp (mem_filter.mp hq).1).1
    have he : (Ioc (2^23) (q-1)).filter Nat.Prime = (Ioo (2^23) q).filter Nat.Prime := by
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
  have hterm : blockTerm 14 23 23 ≤ (2:ℝ)^24/23*(374582/100000)/(8:ℝ)^23 := by
    unfold blockTerm expo
    rw [Icc_self,sum_singleton]
    norm_num at h23 ⊢
    linarith
  have hden : (0:ℝ) < 1-exp (2*14/((23:ℕ)+1):ℝ)/4 := by linarith
  have hden' : (1:ℝ)-88227/100000 ≤ 1-exp (2*14/((23:ℕ)+1):ℝ)/4 := by
    norm_num at h24 ⊢
    linarith
  have hn : (0:ℝ) ≤ (2:ℝ)^24/23*(374582/100000)/(8:ℝ)^23 := by positivity
  refine hsum.trans ?_
  refine (div_le_div_of_nonneg_right hterm hden.le).trans ?_
  exact div_le_div_of_nonneg_left hn (by norm_num) hden'
theorem fineExp3_0 : exp (14*(392:ℝ)/48611)≤(112042:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_1 : exp (14*(395:ℝ)/52842)≤(111110:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_2 : exp (14*(381:ℝ)/57073)≤(109858:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_3 : exp (14*(374:ℝ)/61304)≤(108967:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_4 : exp (14*(1467:ℝ)/65536)≤(137670:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_5 : exp (14*(1430:ℝ)/81920)≤(128172:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_6 : exp (14*(1407:ℝ)/98304)≤(122499:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_7 : exp (14*(1405:ℝ)/114688)≤(118932:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_8 : exp (14*(2748:ℝ)/131072)≤(134857:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_9 : exp (14*(2705:ℝ)/163840)≤(126434:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_10 : exp (14*(2675:ℝ)/196608)≤(121263:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_11 : exp (14*(2621:ℝ)/229376)≤(117539:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_12 : exp (14*(5223:ℝ)/262144)≤(132833:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_13 : exp (14*(5112:ℝ)/327680)≤(124788:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_14 : exp (14*(5033:ℝ)/393216)≤(119870:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_15 : exp (14*(5022:ℝ)/458752)≤(116737:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_16 : exp (14*(9838:ℝ)/524288)≤(130619:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_17 : exp (14*(9718:ℝ)/655360)≤(123410:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_18 : exp (14*(9601:ℝ)/786432)≤(118860:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_19 : exp (14*(9478:ℝ)/917504)≤(115714:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_20 : exp (14*(18761:ℝ)/1048576)≤(128981:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_21 : exp (14*(18482:ℝ)/1310720)≤(122127:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_22 : exp (14*(18256:ℝ)/1572864)≤(117842:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_23 : exp (14*(18087:ℝ)/1835008)≤(114936:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_24 : exp (14*(35697:ℝ)/2097152)≤(127370:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_25 : exp (14*(35241:ℝ)/2621440)≤(120981:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_26 : exp (14*(34829:ℝ)/3145728)≤(116945:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_27 : exp (14*(34569:ℝ)/3670016)≤(114222:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_28 : exp (14*(68248:ℝ)/4194304)≤(126000:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_29 : exp (14*(67307:ℝ)/5242880)≤(119935:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_30 : exp (14*(66675:ℝ)/6291456)≤(116156:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fineExp3_31 : exp (14*(65986:ℝ)/7340032)≤(113526:ℝ)/100000 := by
  apply (exp_le_rational8 _ (by norm_num)).trans
  norm_num
theorem fine_tail3_48611_lt (m : ℕ) (hm : 23≤m) :
    Ptail3 48611 (2^m)<(8695:ℝ)/10^14 := by
  have hhi : 8388608 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm
  have last := Ptail3_after_23 m
  have b0 := Pblock3 48611 52842 392 (by decide) fineCard0 (112042/100000) fineExp3_0
  have b1 := Pblock3 52842 57073 395 (by decide) fineCard1 (111110/100000) fineExp3_1
  have b2 := Pblock3 57073 61304 381 (by decide) fineCard2 (109858/100000) fineExp3_2
  have b3 := Pblock3 61304 65536 374 (by decide) fineCard3 (108967/100000) fineExp3_3
  have b4 := Pblock3 65536 81920 1467 (by decide) fineCard4 (137670/100000) fineExp3_4
  have b5 := Pblock3 81920 98304 1430 (by decide) fineCard5 (128172/100000) fineExp3_5
  have b6 := Pblock3 98304 114688 1407 (by decide) fineCard6 (122499/100000) fineExp3_6
  have b7 := Pblock3 114688 131072 1405 (by decide) fineCard7 (118932/100000) fineExp3_7
  have b8 := Pblock3 131072 163840 2748 (by decide) fineCard8 (134857/100000) fineExp3_8
  have b9 := Pblock3 163840 196608 2705 (by decide) fineCard9 (126434/100000) fineExp3_9
  have b10 := Pblock3 196608 229376 2675 (by decide) fineCard10 (121263/100000) fineExp3_10
  have b11 := Pblock3 229376 262144 2621 (by decide) fineCard11 (117539/100000) fineExp3_11
  have b12 := Pblock3 262144 327680 5223 (by decide) fineCard12 (132833/100000) fineExp3_12
  have b13 := Pblock3 327680 393216 5112 (by decide) fineCard13 (124788/100000) fineExp3_13
  have b14 := Pblock3 393216 458752 5033 (by decide) fineCard14 (119870/100000) fineExp3_14
  have b15 := Pblock3 458752 524288 5022 (by decide) fineCard15 (116737/100000) fineExp3_15
  have b16 := Pblock3 524288 655360 9838 (by decide) fineCard16 (130619/100000) fineExp3_16
  have b17 := Pblock3 655360 786432 9718 (by decide) fineCard17 (123410/100000) fineExp3_17
  have b18 := Pblock3 786432 917504 9601 (by decide) fineCard18 (118860/100000) fineExp3_18
  have b19 := Pblock3 917504 1048576 9478 (by decide) fineCard19 (115714/100000) fineExp3_19
  have b20 := Pblock3 1048576 1310720 18761 (by decide) fineCard20 (128981/100000) fineExp3_20
  have b21 := Pblock3 1310720 1572864 18482 (by decide) fineCard21 (122127/100000) fineExp3_21
  have b22 := Pblock3 1572864 1835008 18256 (by decide) fineCard22 (117842/100000) fineExp3_22
  have b23 := Pblock3 1835008 2097152 18087 (by decide) fineCard23 (114936/100000) fineExp3_23
  have b24 := Pblock3 2097152 2621440 35697 (by decide) fineCard24 (127370/100000) fineExp3_24
  have b25 := Pblock3 2621440 3145728 35241 (by decide) fineCard25 (120981/100000) fineExp3_25
  have b26 := Pblock3 3145728 3670016 34829 (by decide) fineCard26 (116945/100000) fineExp3_26
  have b27 := Pblock3 3670016 4194304 34569 (by decide) fineCard27 (114222/100000) fineExp3_27
  have b28 := Pblock3 4194304 5242880 68248 (by decide) fineCard28 (126000/100000) fineExp3_28
  have b29 := Pblock3 5242880 6291456 67307 (by decide) fineCard29 (119935/100000) fineExp3_29
  have b30 := Pblock3 6291456 7340032 66675 (by decide) fineCard30 (116156/100000) fineExp3_30
  have b31 := Pblock3 7340032 8388608 65986 (by decide) fineCard31 (113526/100000) fineExp3_31
  have h31 := Ptail3_join_le 7340032 8388608 (2^m) (by decide) (by omega) _ _ _ b31.2 b31.1 last
  have h30 := Ptail3_join_le 6291456 7340032 (2^m) (by decide) (by omega) _ _ _ b30.2 b30.1 h31
  have h29 := Ptail3_join_le 5242880 6291456 (2^m) (by decide) (by omega) _ _ _ b29.2 b29.1 h30
  have h28 := Ptail3_join_le 4194304 5242880 (2^m) (by decide) (by omega) _ _ _ b28.2 b28.1 h29
  have h27 := Ptail3_join_le 3670016 4194304 (2^m) (by decide) (by omega) _ _ _ b27.2 b27.1 h28
  have h26 := Ptail3_join_le 3145728 3670016 (2^m) (by decide) (by omega) _ _ _ b26.2 b26.1 h27
  have h25 := Ptail3_join_le 2621440 3145728 (2^m) (by decide) (by omega) _ _ _ b25.2 b25.1 h26
  have h24 := Ptail3_join_le 2097152 2621440 (2^m) (by decide) (by omega) _ _ _ b24.2 b24.1 h25
  have h23 := Ptail3_join_le 1835008 2097152 (2^m) (by decide) (by omega) _ _ _ b23.2 b23.1 h24
  have h22 := Ptail3_join_le 1572864 1835008 (2^m) (by decide) (by omega) _ _ _ b22.2 b22.1 h23
  have h21 := Ptail3_join_le 1310720 1572864 (2^m) (by decide) (by omega) _ _ _ b21.2 b21.1 h22
  have h20 := Ptail3_join_le 1048576 1310720 (2^m) (by decide) (by omega) _ _ _ b20.2 b20.1 h21
  have h19 := Ptail3_join_le 917504 1048576 (2^m) (by decide) (by omega) _ _ _ b19.2 b19.1 h20
  have h18 := Ptail3_join_le 786432 917504 (2^m) (by decide) (by omega) _ _ _ b18.2 b18.1 h19
  have h17 := Ptail3_join_le 655360 786432 (2^m) (by decide) (by omega) _ _ _ b17.2 b17.1 h18
  have h16 := Ptail3_join_le 524288 655360 (2^m) (by decide) (by omega) _ _ _ b16.2 b16.1 h17
  have h15 := Ptail3_join_le 458752 524288 (2^m) (by decide) (by omega) _ _ _ b15.2 b15.1 h16
  have h14 := Ptail3_join_le 393216 458752 (2^m) (by decide) (by omega) _ _ _ b14.2 b14.1 h15
  have h13 := Ptail3_join_le 327680 393216 (2^m) (by decide) (by omega) _ _ _ b13.2 b13.1 h14
  have h12 := Ptail3_join_le 262144 327680 (2^m) (by decide) (by omega) _ _ _ b12.2 b12.1 h13
  have h11 := Ptail3_join_le 229376 262144 (2^m) (by decide) (by omega) _ _ _ b11.2 b11.1 h12
  have h10 := Ptail3_join_le 196608 229376 (2^m) (by decide) (by omega) _ _ _ b10.2 b10.1 h11
  have h9 := Ptail3_join_le 163840 196608 (2^m) (by decide) (by omega) _ _ _ b9.2 b9.1 h10
  have h8 := Ptail3_join_le 131072 163840 (2^m) (by decide) (by omega) _ _ _ b8.2 b8.1 h9
  have h7 := Ptail3_join_le 114688 131072 (2^m) (by decide) (by omega) _ _ _ b7.2 b7.1 h8
  have h6 := Ptail3_join_le 98304 114688 (2^m) (by decide) (by omega) _ _ _ b6.2 b6.1 h7
  have h5 := Ptail3_join_le 81920 98304 (2^m) (by decide) (by omega) _ _ _ b5.2 b5.1 h6
  have h4 := Ptail3_join_le 65536 81920 (2^m) (by decide) (by omega) _ _ _ b4.2 b4.1 h5
  have h3 := Ptail3_join_le 61304 65536 (2^m) (by decide) (by omega) _ _ _ b3.2 b3.1 h4
  have h2 := Ptail3_join_le 57073 61304 (2^m) (by decide) (by omega) _ _ _ b2.2 b2.1 h3
  have h1 := Ptail3_join_le 52842 57073 (2^m) (by decide) (by omega) _ _ _ b1.2 b1.1 h2
  have h0 := Ptail3_join_le 48611 52842 (2^m) (by decide) (by omega) _ _ _ b0.2 b0.1 h1
  norm_num at h0 ⊢
  linarith

theorem fine_tail3_48611 (hi : ℕ) :
    Ptail3 48611 hi<(8695:ℝ)/10^14 := by
  have h0 : hi < 2^hi := Nat.lt_pow_self (by decide)
  have hh : hi ≤ 2^(max 23 hi) := h0.le.trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_max_right _ _))
  exact (Ptail3_mono 48611 hh).trans_lt (fine_tail3_48611_lt _ (le_max_left _ _))

theorem fine_tail3_65536_lt (m : ℕ) (hm : 23≤m) :
    Ptail3 65536 (2^m)<(5005:ℝ)/10^14 := by
  have hhi : 8388608 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm
  have last := Ptail3_after_23 m
  have b4 := Pblock3 65536 81920 1467 (by decide) fineCard4 (137670/100000) fineExp3_4
  have b5 := Pblock3 81920 98304 1430 (by decide) fineCard5 (128172/100000) fineExp3_5
  have b6 := Pblock3 98304 114688 1407 (by decide) fineCard6 (122499/100000) fineExp3_6
  have b7 := Pblock3 114688 131072 1405 (by decide) fineCard7 (118932/100000) fineExp3_7
  have b8 := Pblock3 131072 163840 2748 (by decide) fineCard8 (134857/100000) fineExp3_8
  have b9 := Pblock3 163840 196608 2705 (by decide) fineCard9 (126434/100000) fineExp3_9
  have b10 := Pblock3 196608 229376 2675 (by decide) fineCard10 (121263/100000) fineExp3_10
  have b11 := Pblock3 229376 262144 2621 (by decide) fineCard11 (117539/100000) fineExp3_11
  have b12 := Pblock3 262144 327680 5223 (by decide) fineCard12 (132833/100000) fineExp3_12
  have b13 := Pblock3 327680 393216 5112 (by decide) fineCard13 (124788/100000) fineExp3_13
  have b14 := Pblock3 393216 458752 5033 (by decide) fineCard14 (119870/100000) fineExp3_14
  have b15 := Pblock3 458752 524288 5022 (by decide) fineCard15 (116737/100000) fineExp3_15
  have b16 := Pblock3 524288 655360 9838 (by decide) fineCard16 (130619/100000) fineExp3_16
  have b17 := Pblock3 655360 786432 9718 (by decide) fineCard17 (123410/100000) fineExp3_17
  have b18 := Pblock3 786432 917504 9601 (by decide) fineCard18 (118860/100000) fineExp3_18
  have b19 := Pblock3 917504 1048576 9478 (by decide) fineCard19 (115714/100000) fineExp3_19
  have b20 := Pblock3 1048576 1310720 18761 (by decide) fineCard20 (128981/100000) fineExp3_20
  have b21 := Pblock3 1310720 1572864 18482 (by decide) fineCard21 (122127/100000) fineExp3_21
  have b22 := Pblock3 1572864 1835008 18256 (by decide) fineCard22 (117842/100000) fineExp3_22
  have b23 := Pblock3 1835008 2097152 18087 (by decide) fineCard23 (114936/100000) fineExp3_23
  have b24 := Pblock3 2097152 2621440 35697 (by decide) fineCard24 (127370/100000) fineExp3_24
  have b25 := Pblock3 2621440 3145728 35241 (by decide) fineCard25 (120981/100000) fineExp3_25
  have b26 := Pblock3 3145728 3670016 34829 (by decide) fineCard26 (116945/100000) fineExp3_26
  have b27 := Pblock3 3670016 4194304 34569 (by decide) fineCard27 (114222/100000) fineExp3_27
  have b28 := Pblock3 4194304 5242880 68248 (by decide) fineCard28 (126000/100000) fineExp3_28
  have b29 := Pblock3 5242880 6291456 67307 (by decide) fineCard29 (119935/100000) fineExp3_29
  have b30 := Pblock3 6291456 7340032 66675 (by decide) fineCard30 (116156/100000) fineExp3_30
  have b31 := Pblock3 7340032 8388608 65986 (by decide) fineCard31 (113526/100000) fineExp3_31
  have h31 := Ptail3_join_le 7340032 8388608 (2^m) (by decide) (by omega) _ _ _ b31.2 b31.1 last
  have h30 := Ptail3_join_le 6291456 7340032 (2^m) (by decide) (by omega) _ _ _ b30.2 b30.1 h31
  have h29 := Ptail3_join_le 5242880 6291456 (2^m) (by decide) (by omega) _ _ _ b29.2 b29.1 h30
  have h28 := Ptail3_join_le 4194304 5242880 (2^m) (by decide) (by omega) _ _ _ b28.2 b28.1 h29
  have h27 := Ptail3_join_le 3670016 4194304 (2^m) (by decide) (by omega) _ _ _ b27.2 b27.1 h28
  have h26 := Ptail3_join_le 3145728 3670016 (2^m) (by decide) (by omega) _ _ _ b26.2 b26.1 h27
  have h25 := Ptail3_join_le 2621440 3145728 (2^m) (by decide) (by omega) _ _ _ b25.2 b25.1 h26
  have h24 := Ptail3_join_le 2097152 2621440 (2^m) (by decide) (by omega) _ _ _ b24.2 b24.1 h25
  have h23 := Ptail3_join_le 1835008 2097152 (2^m) (by decide) (by omega) _ _ _ b23.2 b23.1 h24
  have h22 := Ptail3_join_le 1572864 1835008 (2^m) (by decide) (by omega) _ _ _ b22.2 b22.1 h23
  have h21 := Ptail3_join_le 1310720 1572864 (2^m) (by decide) (by omega) _ _ _ b21.2 b21.1 h22
  have h20 := Ptail3_join_le 1048576 1310720 (2^m) (by decide) (by omega) _ _ _ b20.2 b20.1 h21
  have h19 := Ptail3_join_le 917504 1048576 (2^m) (by decide) (by omega) _ _ _ b19.2 b19.1 h20
  have h18 := Ptail3_join_le 786432 917504 (2^m) (by decide) (by omega) _ _ _ b18.2 b18.1 h19
  have h17 := Ptail3_join_le 655360 786432 (2^m) (by decide) (by omega) _ _ _ b17.2 b17.1 h18
  have h16 := Ptail3_join_le 524288 655360 (2^m) (by decide) (by omega) _ _ _ b16.2 b16.1 h17
  have h15 := Ptail3_join_le 458752 524288 (2^m) (by decide) (by omega) _ _ _ b15.2 b15.1 h16
  have h14 := Ptail3_join_le 393216 458752 (2^m) (by decide) (by omega) _ _ _ b14.2 b14.1 h15
  have h13 := Ptail3_join_le 327680 393216 (2^m) (by decide) (by omega) _ _ _ b13.2 b13.1 h14
  have h12 := Ptail3_join_le 262144 327680 (2^m) (by decide) (by omega) _ _ _ b12.2 b12.1 h13
  have h11 := Ptail3_join_le 229376 262144 (2^m) (by decide) (by omega) _ _ _ b11.2 b11.1 h12
  have h10 := Ptail3_join_le 196608 229376 (2^m) (by decide) (by omega) _ _ _ b10.2 b10.1 h11
  have h9 := Ptail3_join_le 163840 196608 (2^m) (by decide) (by omega) _ _ _ b9.2 b9.1 h10
  have h8 := Ptail3_join_le 131072 163840 (2^m) (by decide) (by omega) _ _ _ b8.2 b8.1 h9
  have h7 := Ptail3_join_le 114688 131072 (2^m) (by decide) (by omega) _ _ _ b7.2 b7.1 h8
  have h6 := Ptail3_join_le 98304 114688 (2^m) (by decide) (by omega) _ _ _ b6.2 b6.1 h7
  have h5 := Ptail3_join_le 81920 98304 (2^m) (by decide) (by omega) _ _ _ b5.2 b5.1 h6
  have h4 := Ptail3_join_le 65536 81920 (2^m) (by decide) (by omega) _ _ _ b4.2 b4.1 h5
  norm_num at h4 ⊢
  linarith

theorem fine_tail3_65536 (hi : ℕ) :
    Ptail3 65536 hi<(5005:ℝ)/10^14 := by
  have h0 : hi < 2^hi := Nat.lt_pow_self (by decide)
  have hh : hi ≤ 2^(max 23 hi) := h0.le.trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_max_right _ _))
  exact (Ptail3_mono 65536 hh).trans_lt (fine_tail3_65536_lt _ (le_max_left _ _))

theorem fine_tail3_131072_lt (m : ℕ) (hm : 23≤m) :
    Ptail3 131072 (2^m)<(1272:ℝ)/10^14 := by
  have hhi : 8388608 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm
  have last := Ptail3_after_23 m
  have b8 := Pblock3 131072 163840 2748 (by decide) fineCard8 (134857/100000) fineExp3_8
  have b9 := Pblock3 163840 196608 2705 (by decide) fineCard9 (126434/100000) fineExp3_9
  have b10 := Pblock3 196608 229376 2675 (by decide) fineCard10 (121263/100000) fineExp3_10
  have b11 := Pblock3 229376 262144 2621 (by decide) fineCard11 (117539/100000) fineExp3_11
  have b12 := Pblock3 262144 327680 5223 (by decide) fineCard12 (132833/100000) fineExp3_12
  have b13 := Pblock3 327680 393216 5112 (by decide) fineCard13 (124788/100000) fineExp3_13
  have b14 := Pblock3 393216 458752 5033 (by decide) fineCard14 (119870/100000) fineExp3_14
  have b15 := Pblock3 458752 524288 5022 (by decide) fineCard15 (116737/100000) fineExp3_15
  have b16 := Pblock3 524288 655360 9838 (by decide) fineCard16 (130619/100000) fineExp3_16
  have b17 := Pblock3 655360 786432 9718 (by decide) fineCard17 (123410/100000) fineExp3_17
  have b18 := Pblock3 786432 917504 9601 (by decide) fineCard18 (118860/100000) fineExp3_18
  have b19 := Pblock3 917504 1048576 9478 (by decide) fineCard19 (115714/100000) fineExp3_19
  have b20 := Pblock3 1048576 1310720 18761 (by decide) fineCard20 (128981/100000) fineExp3_20
  have b21 := Pblock3 1310720 1572864 18482 (by decide) fineCard21 (122127/100000) fineExp3_21
  have b22 := Pblock3 1572864 1835008 18256 (by decide) fineCard22 (117842/100000) fineExp3_22
  have b23 := Pblock3 1835008 2097152 18087 (by decide) fineCard23 (114936/100000) fineExp3_23
  have b24 := Pblock3 2097152 2621440 35697 (by decide) fineCard24 (127370/100000) fineExp3_24
  have b25 := Pblock3 2621440 3145728 35241 (by decide) fineCard25 (120981/100000) fineExp3_25
  have b26 := Pblock3 3145728 3670016 34829 (by decide) fineCard26 (116945/100000) fineExp3_26
  have b27 := Pblock3 3670016 4194304 34569 (by decide) fineCard27 (114222/100000) fineExp3_27
  have b28 := Pblock3 4194304 5242880 68248 (by decide) fineCard28 (126000/100000) fineExp3_28
  have b29 := Pblock3 5242880 6291456 67307 (by decide) fineCard29 (119935/100000) fineExp3_29
  have b30 := Pblock3 6291456 7340032 66675 (by decide) fineCard30 (116156/100000) fineExp3_30
  have b31 := Pblock3 7340032 8388608 65986 (by decide) fineCard31 (113526/100000) fineExp3_31
  have h31 := Ptail3_join_le 7340032 8388608 (2^m) (by decide) (by omega) _ _ _ b31.2 b31.1 last
  have h30 := Ptail3_join_le 6291456 7340032 (2^m) (by decide) (by omega) _ _ _ b30.2 b30.1 h31
  have h29 := Ptail3_join_le 5242880 6291456 (2^m) (by decide) (by omega) _ _ _ b29.2 b29.1 h30
  have h28 := Ptail3_join_le 4194304 5242880 (2^m) (by decide) (by omega) _ _ _ b28.2 b28.1 h29
  have h27 := Ptail3_join_le 3670016 4194304 (2^m) (by decide) (by omega) _ _ _ b27.2 b27.1 h28
  have h26 := Ptail3_join_le 3145728 3670016 (2^m) (by decide) (by omega) _ _ _ b26.2 b26.1 h27
  have h25 := Ptail3_join_le 2621440 3145728 (2^m) (by decide) (by omega) _ _ _ b25.2 b25.1 h26
  have h24 := Ptail3_join_le 2097152 2621440 (2^m) (by decide) (by omega) _ _ _ b24.2 b24.1 h25
  have h23 := Ptail3_join_le 1835008 2097152 (2^m) (by decide) (by omega) _ _ _ b23.2 b23.1 h24
  have h22 := Ptail3_join_le 1572864 1835008 (2^m) (by decide) (by omega) _ _ _ b22.2 b22.1 h23
  have h21 := Ptail3_join_le 1310720 1572864 (2^m) (by decide) (by omega) _ _ _ b21.2 b21.1 h22
  have h20 := Ptail3_join_le 1048576 1310720 (2^m) (by decide) (by omega) _ _ _ b20.2 b20.1 h21
  have h19 := Ptail3_join_le 917504 1048576 (2^m) (by decide) (by omega) _ _ _ b19.2 b19.1 h20
  have h18 := Ptail3_join_le 786432 917504 (2^m) (by decide) (by omega) _ _ _ b18.2 b18.1 h19
  have h17 := Ptail3_join_le 655360 786432 (2^m) (by decide) (by omega) _ _ _ b17.2 b17.1 h18
  have h16 := Ptail3_join_le 524288 655360 (2^m) (by decide) (by omega) _ _ _ b16.2 b16.1 h17
  have h15 := Ptail3_join_le 458752 524288 (2^m) (by decide) (by omega) _ _ _ b15.2 b15.1 h16
  have h14 := Ptail3_join_le 393216 458752 (2^m) (by decide) (by omega) _ _ _ b14.2 b14.1 h15
  have h13 := Ptail3_join_le 327680 393216 (2^m) (by decide) (by omega) _ _ _ b13.2 b13.1 h14
  have h12 := Ptail3_join_le 262144 327680 (2^m) (by decide) (by omega) _ _ _ b12.2 b12.1 h13
  have h11 := Ptail3_join_le 229376 262144 (2^m) (by decide) (by omega) _ _ _ b11.2 b11.1 h12
  have h10 := Ptail3_join_le 196608 229376 (2^m) (by decide) (by omega) _ _ _ b10.2 b10.1 h11
  have h9 := Ptail3_join_le 163840 196608 (2^m) (by decide) (by omega) _ _ _ b9.2 b9.1 h10
  have h8 := Ptail3_join_le 131072 163840 (2^m) (by decide) (by omega) _ _ _ b8.2 b8.1 h9
  norm_num at h8 ⊢
  linarith

theorem fine_tail3_131072 (hi : ℕ) :
    Ptail3 131072 hi<(1272:ℝ)/10^14 := by
  have h0 : hi < 2^hi := Nat.lt_pow_self (by decide)
  have hh : hi ≤ 2^(max 23 hi) := h0.le.trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_max_right _ _))
  exact (Ptail3_mono 131072 hh).trans_lt (fine_tail3_131072_lt _ (le_max_left _ _))

end NDCSGeneral
