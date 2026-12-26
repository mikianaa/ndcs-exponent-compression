/- Exact row computation with the 5/7 core omitted. -/
import NDCSGeneral.Centre7No5
namespace NDCSGeneral
namespace DoubleFiveOppositeDoubleSeven
open NDCS CertStep GridCert SquarefreeGrid Average7Prefix Centre7No5 Finset
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def gridRows : List Row := [⟨9,1,0⟩, ⟨3,2,0⟩, ⟨3,4,0⟩, ⟨1,9,0⟩]
theorem gridRun0 : run gridRows chunk0.tail stStart.1 0 = (nSt1.1,92770630419667399316328148195384059836269) := by decide +kernel
theorem gridRun1 : run gridRows chunk1 nSt1.1 92770630419667399316328148195384059836269 = (nSt2.1,94656715705381890067218138762717760231922) := by decide +kernel
theorem gridRun2 : run gridRows chunk2 nSt2.1 94656715705381890067218138762717760231922 = (nSt3.1,95181255501684111544712949373956941799908) := by decide +kernel
theorem gridRun3 : run gridRows chunk3 nSt3.1 95181255501684111544712949373956941799908 = (nSt4.1,95496809263513243814874684642665184553614) := by decide +kernel
theorem gridRun4 : run gridRows chunk4 nSt4.1 95496809263513243814874684642665184553614 = (nSt5.1,95673731817390922595759675984083652324787) := by decide +kernel
theorem gridRun5 : run gridRows chunk5 nSt5.1 95673731817390922595759675984083652324787 = (nSt6.1,95809035829171587096286028125000231966862) := by decide +kernel
theorem gridRun6 : run gridRows chunk6 nSt6.1 95809035829171587096286028125000231966862 = (nSt7.1,95914095770856986987238690231147904621979) := by decide +kernel
theorem gridRun7 : run gridRows chunk7 nSt7.1 95914095770856986987238690231147904621979 = (nSt8.1,95988841636201637855669579019544912708446) := by decide +kernel
theorem gridRun8 : run gridRows chunk8 nSt8.1 95988841636201637855669579019544912708446 = (nSt9.1,96043063982111292635182476504767814545551) := by decide +kernel
theorem gridRun9 : run gridRows chunk9 nSt9.1 96043063982111292635182476504767814545551 = (nSt10.1,96090664405376881976306555843801194420736) := by decide +kernel
theorem gridRun10 : run gridRows chunk10 nSt10.1 96090664405376881976306555843801194420736 = (nSt11.1,96133082020364119712906415695334496623744) := by decide +kernel
theorem gridRun11 : run gridRows chunk11 nSt11.1 96133082020364119712906415695334496623744 = (nSt12.1,96169863252686983293872925851065157166279) := by decide +kernel
theorem gridRun12 : run gridRows chunk12 nSt12.1 96169863252686983293872925851065157166279 = (nSt13.1,96201066047169032599696937629382105358228) := by decide +kernel
theorem gridRun13 : run gridRows chunk13 nSt13.1 96201066047169032599696937629382105358228 = (nSt14.1,96226559755561679054340684445710290293478) := by decide +kernel
theorem gridRun14 : run gridRows chunk14 nSt14.1 96226559755561679054340684445710290293478 = (nSt15.1,96247482023092097347546720635201669822353) := by decide +kernel
theorem gridRun15 : run gridRows chunk15 nSt15.1 96247482023092097347546720635201669822353 = (nSt16.1,96264838545488045237355383124797240304839) := by decide +kernel
theorem gridRun16 : run gridRows chunk16 nSt16.1 96264838545488045237355383124797240304839 = (nSt17.1,96280736428402557753020908150831052660537) := by decide +kernel
theorem gridRun17 : run gridRows chunk17 nSt17.1 96280736428402557753020908150831052660537 = (nSt18.1,96295724301147763810984997081009083519723) := by decide +kernel
theorem gridRun18 : run gridRows chunk18 nSt18.1 96295724301147763810984997081009083519723 = (nSt19.1,96309790492475255746297428865600763362284) := by decide +kernel
theorem gridRun19 : run gridRows chunk19 nSt19.1 96309790492475255746297428865600763362284 = (nSt20.1,96322717866942638561042386773077728716507) := by decide +kernel
theorem gridRun_all : run gridRows stagesNo5 stStart.1 0 = (nSt20.1,96322717866942638561042386773077728716507) := by
  unfold stagesNo5
  simp only [List.append_assoc]
  rw [run_append,gridRun0]
  rw [run_append,gridRun1]
  rw [run_append,gridRun2]
  rw [run_append,gridRun3]
  rw [run_append,gridRun4]
  rw [run_append,gridRun5]
  rw [run_append,gridRun6]
  rw [run_append,gridRun7]
  rw [run_append,gridRun8]
  rw [run_append,gridRun9]
  rw [run_append,gridRun10]
  rw [run_append,gridRun11]
  rw [run_append,gridRun12]
  rw [run_append,gridRun13]
  rw [run_append,gridRun14]
  rw [run_append,gridRun15]
  rw [run_append,gridRun16]
  rw [run_append,gridRun17]
  rw [run_append,gridRun18]
  exact gridRun19
theorem gridPrefix (M : ℕ) (hM : 48≤M) :
    exactRun gridRows M stagesNo5 delta0/16 < (603:ℝ)/1000 := by
  have hs : ∀ j, 0<j → delta0 j=0 := by intro j hj; simp [NDCS.GridCert.delta0,ne_of_gt hj]
  have hn : ∀ j, 0≤delta0 j := by
    intro j
    unfold NDCS.GridCert.delta0
    split_ifs <;> norm_num
  have hm : moment 3 (0+stagesNo5.length) (lawAfter stagesNo5 delta0) ≤ 12000000 := by
    rw [zero_add,actual_moment_product]
    exact moment3No5
  have h := exactRun_truncation gridRows 48 M hM 12000000 stagesNo5 0 delta0 denominatorsNo5 hn hs hm
  have hlen : stages.length=4997 := by decide +kernel
  rw [stages_cons,List.length_cons] at hlen
  have hlen' : stagesNo5.length=4996 := by omega
  rw [hlen'] at h
  have hrow : rowLinearMass gridRows=36 := by decide
  rw [hrow] at h
  have hpre := initial_sound gridRows (10^40) 48 (by decide) stagesNo5 denominatorsNo5
  change ((10^40:ℕ):ℝ)*exactRun gridRows 48 stagesNo5 delta0 ≤ ((run gridRows stagesNo5 stStart.1 0).2:ℝ) at hpre
  rw [gridRun_all] at hpre
  change ((10^40:ℕ):ℝ)*exactRun gridRows 48 stagesNo5 delta0 ≤ ((96322717866942638561042386773077728716507:ℕ):ℝ) at hpre
  norm_num at h hpre ⊢
  linarith

theorem gridNumerical (M hi : ℕ) (hM : 48≤M) (hhi : 48611≤hi)
    (qs : List ℕ) (hs : qs.Pairwise (· < ·)) (hmem : ∀ q∈qs, q∈primesBetween 48611 hi) :
    4/(16:ℝ)+exactRun gridRows M (stagesNo5++qs.map fun q => (q,q)) delta0/16<1 := by
  let v := lawAfter stagesNo5 delta0
  have hnon : ∀ j, 0≤delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hzero : ∀ j, 0<j → delta0 j=0 := by intro j hj; simp [delta0,ne_of_gt hj]
  have hv : ∀ j, 0≤v j := lawAfter_nonneg _ _ denominatorsNo5 hnon
  have hv0 : ∀ j, stagesNo5.length<j → v j=0 := by
    intro j hj
    exact lawAfter_support _ _ 0 hzero j (by simpa using hj)
  have hq : ∀ q∈qs, 2≤q := fun q h => ((mem_filter.mp (hmem q h)).2).two_le
  have hm : moment 2 stagesNo5.length v≤1600 := by
    unfold v
    rw [actual_moment_product]
    exact moment2No5
  have hn : 0≤moment 2 stagesNo5.length v := sum_nonneg (fun j _ => mul_nonneg (hv j) (by positivity))
  have htail := exact_tail_le gridRows M qs stagesNo5.length v hq hv hv0
  have hL := Ltail_le_Ptail qs 48611 hi hhi hs hmem
  have hpn := Ptail_nonneg 48611 hi
  have hrow : rowSquareMass gridRows=150 := by decide
  rw [hrow] at htail
  have htail' : exactRun gridRows M (qs.map fun q => (q,q)) v≤
      150*1600*Ptail 48611 hi := by
    change _ ≤ (150:ℝ)*moment 2 stagesNo5.length v*Ltail qs at htail
    exact htail.trans ((mul_le_mul_of_nonneg_left hL (mul_nonneg (by norm_num) hn)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hpn))
  have hpre := gridPrefix M hM
  have hfine := fine_tail_any hi
  rw [exactRun_append]
  change 4/(16:ℝ)+(_+exactRun gridRows M (qs.map fun q => (q,q)) v)/16<_
  linarith

end DoubleFiveOppositeDoubleSeven
end NDCSGeneral
