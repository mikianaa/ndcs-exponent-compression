/- Exact row computation with the 5/7 core omitted. -/
import NDCSGeneral.Centre7No5
namespace NDCSGeneral
namespace Centres57
open NDCS CertStep GridCert SquarefreeGrid Average7Prefix Centre7No5 Finset
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def gridRows : List Row := [⟨8,1,0⟩, ⟨6,3,0⟩, ⟨1,9,0⟩]
theorem gridRun0 : run gridRows chunk0.tail stStart.1 0 = (nSt1.1,92713254271699907943830062398939003193761) := by decide +kernel
theorem gridRun1 : run gridRows chunk1 nSt1.1 92713254271699907943830062398939003193761 = (nSt2.1,94592805567107099215955432735415900156697) := by decide +kernel
theorem gridRun2 : run gridRows chunk2 nSt2.1 94592805567107099215955432735415900156697 = (nSt3.1,95096671286418047464015840415267422088156) := by decide +kernel
theorem gridRun3 : run gridRows chunk3 nSt3.1 95096671286418047464015840415267422088156 = (nSt4.1,95384897093780395874416509073720928809048) := by decide +kernel
theorem gridRun4 : run gridRows chunk4 nSt4.1 95384897093780395874416509073720928809048 = (nSt5.1,95558177279020250811442931554816658093240) := by decide +kernel
theorem gridRun5 : run gridRows chunk5 nSt5.1 95558177279020250811442931554816658093240 = (nSt6.1,95682089724775612012770362026740005527112) := by decide +kernel
theorem gridRun6 : run gridRows chunk6 nSt6.1 95682089724775612012770362026740005527112 = (nSt7.1,95777809929937805339857147524067154762589) := by decide +kernel
theorem gridRun7 : run gridRows chunk7 nSt7.1 95777809929937805339857147524067154762589 = (nSt8.1,95850850614435075491407935873328763862269) := by decide +kernel
theorem gridRun8 : run gridRows chunk8 nSt8.1 95850850614435075491407935873328763862269 = (nSt9.1,95903706430791517026403855303876262809568) := by decide +kernel
theorem gridRun9 : run gridRows chunk9 nSt9.1 95903706430791517026403855303876262809568 = (nSt10.1,95948530442542972010250049512737426404176) := by decide +kernel
theorem gridRun10 : run gridRows chunk10 nSt10.1 95948530442542972010250049512737426404176 = (nSt11.1,95986791191173351244006107416616167278685) := by decide +kernel
theorem gridRun11 : run gridRows chunk11 nSt11.1 95986791191173351244006107416616167278685 = (nSt12.1,96019780109311491637254661421206781783724) := by decide +kernel
theorem gridRun12 : run gridRows chunk12 nSt12.1 96019780109311491637254661421206781783724 = (nSt13.1,96048666699693699822210240166292143619602) := by decide +kernel
theorem gridRun13 : run gridRows chunk13 nSt13.1 96048666699693699822210240166292143619602 = (nSt14.1,96073348116901637147143153742388697924821) := by decide +kernel
theorem gridRun14 : run gridRows chunk14 nSt14.1 96073348116901637147143153742388697924821 = (nSt15.1,96094140025619638098390830036081143269050) := by decide +kernel
theorem gridRun15 : run gridRows chunk15 nSt15.1 96094140025619638098390830036081143269050 = (nSt16.1,96111136895454684413716530803114864234718) := by decide +kernel
theorem gridRun16 : run gridRows chunk16 nSt16.1 96111136895454684413716530803114864234718 = (nSt17.1,96126441767961502995217015717498196194291) := by decide +kernel
theorem gridRun17 : run gridRows chunk17 nSt17.1 96126441767961502995217015717498196194291 = (nSt18.1,96140605671813431128248093460468388125386) := by decide +kernel
theorem gridRun18 : run gridRows chunk18 nSt18.1 96140605671813431128248093460468388125386 = (nSt19.1,96153616465937811789538720673981913583106) := by decide +kernel
theorem gridRun19 : run gridRows chunk19 nSt19.1 96153616465937811789538720673981913583106 = (nSt20.1,96165268602148143624156152861260941098375) := by decide +kernel
theorem gridRun_all : run gridRows stagesNo5 stStart.1 0 = (nSt20.1,96165268602148143624156152861260941098375) := by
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
    exactRun gridRows M stagesNo5 delta0/15 < (642:ℝ)/1000 := by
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
  have hrow : rowLinearMass gridRows=35 := by decide
  rw [hrow] at h
  have hpre := initial_sound gridRows (10^40) 48 (by decide) stagesNo5 denominatorsNo5
  change ((10^40:ℕ):ℝ)*exactRun gridRows 48 stagesNo5 delta0 ≤ ((run gridRows stagesNo5 stStart.1 0).2:ℝ) at hpre
  rw [gridRun_all] at hpre
  change ((10^40:ℕ):ℝ)*exactRun gridRows 48 stagesNo5 delta0 ≤ ((96165268602148143624156152861260941098375:ℕ):ℝ) at hpre
  norm_num at h hpre ⊢
  linarith

theorem gridNumerical (M hi : ℕ) (hM : 48≤M) (hhi : 48611≤hi)
    (qs : List ℕ) (hs : qs.Pairwise (· < ·)) (hmem : ∀ q∈qs, q∈primesBetween 48611 hi) :
    4/(15:ℝ)+exactRun gridRows M (stagesNo5++qs.map fun q => (q,q)) delta0/15<1 := by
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
  have hrow : rowSquareMass gridRows=143 := by decide
  rw [hrow] at htail
  have htail' : exactRun gridRows M (qs.map fun q => (q,q)) v≤
      143*1600*Ptail 48611 hi := by
    change _ ≤ (143:ℝ)*moment 2 stagesNo5.length v*Ltail qs at htail
    exact htail.trans ((mul_le_mul_of_nonneg_left hL (mul_nonneg (by norm_num) hn)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hpn))
  have hpre := gridPrefix M hM
  have hfine := fine_tail_any hi
  rw [exactRun_append]
  change 4/(15:ℝ)+(_+exactRun gridRows M (qs.map fun q => (q,q)) v)/15<_
  linarith

end Centres57
end NDCSGeneral
