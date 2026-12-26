/- Exact row computation with the 5/7 core omitted. -/
import NDCSGeneral.Centre7No5
namespace NDCSGeneral
namespace SingleFiveOppositeDoubleSeven
open NDCS CertStep GridCert SquarefreeGrid Average7Prefix Centre7No5 Finset
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def gridRows : List Row := [⟨10,1,0⟩, ⟨5,4,0⟩, ⟨2,3,0⟩, ⟨1,10,0⟩]
theorem gridRun0 : run gridRows chunk0.tail stStart.1 0 = (nSt1.1,130755393729714339005529753302674271935538) := by decide +kernel
theorem gridRun1 : run gridRows chunk1 nSt1.1 130755393729714339005529753302674271935538 = (nSt2.1,133520835161591283498242789512928668702707) := by decide +kernel
theorem gridRun2 : run gridRows chunk2 nSt2.1 133520835161591283498242789512928668702707 = (nSt3.1,134282388900941317838410441574760590550058) := by decide +kernel
theorem gridRun3 : run gridRows chunk3 nSt3.1 134282388900941317838410441574760590550058 = (nSt4.1,134720229218103093843623633986338864972203) := by decide +kernel
theorem gridRun4 : run gridRows chunk4 nSt4.1 134720229218103093843623633986338864972203 = (nSt5.1,134987265459074091752655129684825988164165) := by decide +kernel
theorem gridRun5 : run gridRows chunk5 nSt5.1 134987265459074091752655129684825988164165 = (nSt6.1,135171090075900513318231670208726121433886) := by decide +kernel
theorem gridRun6 : run gridRows chunk6 nSt6.1 135171090075900513318231670208726121433886 = (nSt7.1,135317010366361395584131533731418367655174) := by decide +kernel
theorem gridRun7 : run gridRows chunk7 nSt7.1 135317010366361395584131533731418367655174 = (nSt8.1,135426951142893279728768543654799796443196) := by decide +kernel
theorem gridRun8 : run gridRows chunk8 nSt8.1 135426951142893279728768543654799796443196 = (nSt9.1,135510670626367870534801322526006511624429) := by decide +kernel
theorem gridRun9 : run gridRows chunk9 nSt9.1 135510670626367870534801322526006511624429 = (nSt10.1,135575746425365410080335353569842488641391) := by decide +kernel
theorem gridRun10 : run gridRows chunk10 nSt10.1 135575746425365410080335353569842488641391 = (nSt11.1,135633342332363747700720459339178344222612) := by decide +kernel
theorem gridRun11 : run gridRows chunk11 nSt11.1 135633342332363747700720459339178344222612 = (nSt12.1,135683847127552859539743078018206341414793) := by decide +kernel
theorem gridRun12 : run gridRows chunk12 nSt12.1 135683847127552859539743078018206341414793 = (nSt13.1,135727687008077013351501734074804088541014) := by decide +kernel
theorem gridRun13 : run gridRows chunk13 nSt13.1 135727687008077013351501734074804088541014 = (nSt14.1,135764678704539465459347057207403692649454) := by decide +kernel
theorem gridRun14 : run gridRows chunk14 nSt14.1 135764678704539465459347057207403692649454 = (nSt15.1,135796369605706512409673943057624080599571) := by decide +kernel
theorem gridRun15 : run gridRows chunk15 nSt15.1 135796369605706512409673943057624080599571 = (nSt16.1,135823923900578474679754730621529380901846) := by decide +kernel
theorem gridRun16 : run gridRows chunk16 nSt16.1 135823923900578474679754730621529380901846 = (nSt17.1,135847342541297563381420208926620716192209) := by decide +kernel
theorem gridRun17 : run gridRows chunk17 nSt17.1 135847342541297563381420208926620716192209 = (nSt18.1,135867712359123418748266916749470596703869) := by decide +kernel
theorem gridRun18 : run gridRows chunk18 nSt18.1 135867712359123418748266916749470596703869 = (nSt19.1,135886804962254320518268312196610649353833) := by decide +kernel
theorem gridRun19 : run gridRows chunk19 nSt19.1 135886804962254320518268312196610649353833 = (nSt20.1,135904349974315520868144058277995571430511) := by decide +kernel
theorem gridRun_all : run gridRows stagesNo5 stStart.1 0 = (nSt20.1,135904349974315520868144058277995571430511) := by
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
    exactRun gridRows M stagesNo5 delta0/18 < (756:ℝ)/1000 := by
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
  have hrow : rowLinearMass gridRows=46 := by decide
  rw [hrow] at h
  have hpre := initial_sound gridRows (10^40) 48 (by decide) stagesNo5 denominatorsNo5
  change ((10^40:ℕ):ℝ)*exactRun gridRows 48 stagesNo5 delta0 ≤ ((run gridRows stagesNo5 stStart.1 0).2:ℝ) at hpre
  rw [gridRun_all] at hpre
  change ((10^40:ℕ):ℝ)*exactRun gridRows 48 stagesNo5 delta0 ≤ ((135904349974315520868144058277995571430511:ℕ):ℝ) at hpre
  norm_num at h hpre ⊢
  linarith

end SingleFiveOppositeDoubleSeven
end NDCSGeneral
