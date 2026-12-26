import NDCSGeneral.FineTailExp
namespace NDCSGeneral
open NDCS Finset Real
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem Ptail_after_23 (m : ℕ) :
    Ptail (2^23) (2^m) ≤
      (2:ℝ)^24/23*(429/250)/(4:ℝ)^23/(1-21/25) := by
  have h23 : exp (2*6/(23:ℝ)) ≤ (429:ℝ)/250 := by
    apply (exp_le_rational8 _ (by norm_num)).trans
    norm_num
  have h24 : exp (2*6/(24:ℝ))/2 ≤ (21:ℝ)/25 := by
    have h := exp_le_rational8 (2*6/(24:ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hr : exp (2*6/((23:ℕ)+1):ℝ)/2 < 1 := by
    norm_num at h24 ⊢
    linarith
  have h := tail2_le_blocks 6 (by norm_num) 23 m (by decide)
  have h' := sum_blockTerm2_le 6 (by norm_num) 23 m (by decide) hr
  have hsum := h.trans h'
  have heq : Ptail (2^23) (2^m) =
      ∑ q ∈ (Ioc (2^23) (2^m)).filter Nat.Prime, growth 6 23 q / ((q:ℝ)-1)^2 := by
    unfold Ptail primesBetween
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
    rw [Pgrowth,primesBetween,growth,he]
  rw [heq]
  have hterm : blockTerm2 6 23 23 ≤ (2:ℝ)^24/23*(429/250)/(4:ℝ)^23 := by
    unfold blockTerm2 expo
    rw [Icc_self,sum_singleton]
    norm_num at h23 ⊢
    linarith
  have hden : (0:ℝ) < 1-exp (2*6/((23:ℕ)+1):ℝ)/2 := by linarith
  have hden' : (1:ℝ)-21/25 ≤ 1-exp (2*6/((23:ℕ)+1):ℝ)/2 := by
    norm_num at h24 ⊢
    linarith
  have hn : (0:ℝ) ≤ (2:ℝ)^24/23*(429/250)/(4:ℝ)^23 := by positivity
  refine hsum.trans ?_
  refine (div_le_div_of_nonneg_right hterm hden.le).trans ?_
  exact div_le_div_of_nonneg_left hn (by norm_num) hden'

theorem fine_tail_lt (m : ℕ) (hm : 23 ≤ m) :
    Ptail 48611 (2^m) < (563:ℝ)/100000000 := by
  have hhi : 8388608 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm
  have last := Ptail_after_23 m
  have b0 := Pblock 48611 52842 392 (by decide) fineCard0 (1050/1000) fineExp0
  have b1 := Pblock 52842 57073 395 (by decide) fineCard1 (1047/1000) fineExp1
  have b2 := Pblock 57073 61304 381 (by decide) fineCard2 (1041/1000) fineExp2
  have b3 := Pblock 61304 65536 374 (by decide) fineCard3 (1038/1000) fineExp3
  have b4 := Pblock 65536 81920 1467 (by decide) fineCard4 (1146/1000) fineExp4
  have b5 := Pblock 81920 98304 1430 (by decide) fineCard5 (1112/1000) fineExp5
  have b6 := Pblock 98304 114688 1407 (by decide) fineCard6 (1091/1000) fineExp6
  have b7 := Pblock 114688 131072 1405 (by decide) fineCard7 (1077/1000) fineExp7
  have b8 := Pblock 131072 163840 2748 (by decide) fineCard8 (1136/1000) fineExp8
  have b9 := Pblock 163840 196608 2705 (by decide) fineCard9 (1105/1000) fineExp9
  have b10 := Pblock 196608 229376 2675 (by decide) fineCard10 (1086/1000) fineExp10
  have b11 := Pblock 229376 262144 2621 (by decide) fineCard11 (1072/1000) fineExp11
  have b12 := Pblock 262144 327680 5223 (by decide) fineCard12 (1129/1000) fineExp12
  have b13 := Pblock 327680 393216 5112 (by decide) fineCard13 (1099/1000) fineExp13
  have b14 := Pblock 393216 458752 5033 (by decide) fineCard14 (1081/1000) fineExp14
  have b15 := Pblock 458752 524288 5022 (by decide) fineCard15 (1069/1000) fineExp15
  have b16 := Pblock 524288 655360 9838 (by decide) fineCard16 (1121/1000) fineExp16
  have b17 := Pblock 655360 786432 9718 (by decide) fineCard17 (1094/1000) fineExp17
  have b18 := Pblock 786432 917504 9601 (by decide) fineCard18 (1077/1000) fineExp18
  have b19 := Pblock 917504 1048576 9478 (by decide) fineCard19 (1065/1000) fineExp19
  have b20 := Pblock 1048576 1310720 18761 (by decide) fineCard20 (1115/1000) fineExp20
  have b21 := Pblock 1310720 1572864 18482 (by decide) fineCard21 (1089/1000) fineExp21
  have b22 := Pblock 1572864 1835008 18256 (by decide) fineCard22 (1073/1000) fineExp22
  have b23 := Pblock 1835008 2097152 18087 (by decide) fineCard23 (1062/1000) fineExp23
  have b24 := Pblock 2097152 2621440 35697 (by decide) fineCard24 (1109/1000) fineExp24
  have b25 := Pblock 2621440 3145728 35241 (by decide) fineCard25 (1085/1000) fineExp25
  have b26 := Pblock 3145728 3670016 34829 (by decide) fineCard26 (1069/1000) fineExp26
  have b27 := Pblock 3670016 4194304 34569 (by decide) fineCard27 (1059/1000) fineExp27
  have b28 := Pblock 4194304 5242880 68248 (by decide) fineCard28 (1104/1000) fineExp28
  have b29 := Pblock 5242880 6291456 67307 (by decide) fineCard29 (1081/1000) fineExp29
  have b30 := Pblock 6291456 7340032 66675 (by decide) fineCard30 (1066/1000) fineExp30
  have b31 := Pblock 7340032 8388608 65986 (by decide) fineCard31 (1056/1000) fineExp31
  have h31 := Ptail_join_le 7340032 8388608 (2^m) (by decide) (by omega) _ _ _ b31.2 b31.1 last
  have h30 := Ptail_join_le 6291456 7340032 (2^m) (by decide) (by omega) _ _ _ b30.2 b30.1 h31
  have h29 := Ptail_join_le 5242880 6291456 (2^m) (by decide) (by omega) _ _ _ b29.2 b29.1 h30
  have h28 := Ptail_join_le 4194304 5242880 (2^m) (by decide) (by omega) _ _ _ b28.2 b28.1 h29
  have h27 := Ptail_join_le 3670016 4194304 (2^m) (by decide) (by omega) _ _ _ b27.2 b27.1 h28
  have h26 := Ptail_join_le 3145728 3670016 (2^m) (by decide) (by omega) _ _ _ b26.2 b26.1 h27
  have h25 := Ptail_join_le 2621440 3145728 (2^m) (by decide) (by omega) _ _ _ b25.2 b25.1 h26
  have h24 := Ptail_join_le 2097152 2621440 (2^m) (by decide) (by omega) _ _ _ b24.2 b24.1 h25
  have h23 := Ptail_join_le 1835008 2097152 (2^m) (by decide) (by omega) _ _ _ b23.2 b23.1 h24
  have h22 := Ptail_join_le 1572864 1835008 (2^m) (by decide) (by omega) _ _ _ b22.2 b22.1 h23
  have h21 := Ptail_join_le 1310720 1572864 (2^m) (by decide) (by omega) _ _ _ b21.2 b21.1 h22
  have h20 := Ptail_join_le 1048576 1310720 (2^m) (by decide) (by omega) _ _ _ b20.2 b20.1 h21
  have h19 := Ptail_join_le 917504 1048576 (2^m) (by decide) (by omega) _ _ _ b19.2 b19.1 h20
  have h18 := Ptail_join_le 786432 917504 (2^m) (by decide) (by omega) _ _ _ b18.2 b18.1 h19
  have h17 := Ptail_join_le 655360 786432 (2^m) (by decide) (by omega) _ _ _ b17.2 b17.1 h18
  have h16 := Ptail_join_le 524288 655360 (2^m) (by decide) (by omega) _ _ _ b16.2 b16.1 h17
  have h15 := Ptail_join_le 458752 524288 (2^m) (by decide) (by omega) _ _ _ b15.2 b15.1 h16
  have h14 := Ptail_join_le 393216 458752 (2^m) (by decide) (by omega) _ _ _ b14.2 b14.1 h15
  have h13 := Ptail_join_le 327680 393216 (2^m) (by decide) (by omega) _ _ _ b13.2 b13.1 h14
  have h12 := Ptail_join_le 262144 327680 (2^m) (by decide) (by omega) _ _ _ b12.2 b12.1 h13
  have h11 := Ptail_join_le 229376 262144 (2^m) (by decide) (by omega) _ _ _ b11.2 b11.1 h12
  have h10 := Ptail_join_le 196608 229376 (2^m) (by decide) (by omega) _ _ _ b10.2 b10.1 h11
  have h9 := Ptail_join_le 163840 196608 (2^m) (by decide) (by omega) _ _ _ b9.2 b9.1 h10
  have h8 := Ptail_join_le 131072 163840 (2^m) (by decide) (by omega) _ _ _ b8.2 b8.1 h9
  have h7 := Ptail_join_le 114688 131072 (2^m) (by decide) (by omega) _ _ _ b7.2 b7.1 h8
  have h6 := Ptail_join_le 98304 114688 (2^m) (by decide) (by omega) _ _ _ b6.2 b6.1 h7
  have h5 := Ptail_join_le 81920 98304 (2^m) (by decide) (by omega) _ _ _ b5.2 b5.1 h6
  have h4 := Ptail_join_le 65536 81920 (2^m) (by decide) (by omega) _ _ _ b4.2 b4.1 h5
  have h3 := Ptail_join_le 61304 65536 (2^m) (by decide) (by omega) _ _ _ b3.2 b3.1 h4
  have h2 := Ptail_join_le 57073 61304 (2^m) (by decide) (by omega) _ _ _ b2.2 b2.1 h3
  have h1 := Ptail_join_le 52842 57073 (2^m) (by decide) (by omega) _ _ _ b1.2 b1.1 h2
  have h0 := Ptail_join_le 48611 52842 (2^m) (by decide) (by omega) _ _ _ b0.2 b0.1 h1
  norm_num at h0 ⊢
  linarith

theorem fine_tail_any (hi : ℕ) : Ptail 48611 hi < (563:ℝ)/100000000 := by
  have h0 : hi < 2^hi := Nat.lt_pow_self (by decide)
  have hh : hi ≤ 2^(max 23 hi) := h0.le.trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_max_right _ _))
  exact (Ptail_mono 48611 hh).trans_lt (fine_tail_lt _ (le_max_left _ _))

end NDCSGeneral
