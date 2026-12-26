import NDCSGeneral.BinaryRuleStore0
import NDCSGeneral.GeneralSingleCoreSchedule
namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid CertStep Average7Prefix Centre7No5
open BinaryRuleCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] stages stagesNo5

theorem bStages_eq : bStages=fullSchedule [] := by
  unfold bStages bChunk0 fullSchedule primeScheduleNo5 stagesNo5
  simp only [List.map_nil,List.append_nil,List.cons_append,List.append_assoc]

theorem bStages_den : GoodB bStages := by unfold GoodB; decide +kernel

theorem bStages_tail_den : ∀ s∈bStages.drop 4,18≤s.2 := by decide +kernel

theorem bStages_topProb (m s : ℕ) (hm : 3≤m) (hm6 : m≤6) (hms : m<s)
    (hs : s<3+bStages.length) : probAtB bStages s≤probAtB bStages m := by
  have hm' : m-3<bStages.length := by omega
  have hs' : s-3<bStages.length := by omega
  have hd : dAtB bStages m≤dAtB bStages s := by
    by_cases hh : s≤6
    · rcases (show (m=3 ∧ s=4) ∨ (m=3 ∧ s=5) ∨ (m=3 ∧ s=6) ∨
          (m=4 ∧ s=5) ∨ (m=4 ∧ s=6) ∨ (m=5 ∧ s=6) by omega) with h|h|h|h|h|h
      all_goals obtain ⟨rfl,rfl⟩ := h; decide
    · have hmden : dAtB bStages m≤18 := by
        rcases (show m=3 ∨ m=4 ∨ m=5 ∨ m=6 by omega) with rfl|rfl|rfl|rfl <;> decide
      have hmem : bStages[s-3]∈bStages.drop 4 := by
        have hlt : s-3-4<(bStages.drop 4).length := by rw [List.length_drop]; omega
        have h := List.getElem_mem (l:=bStages.drop 4) (n:=s-3-4) hlt
        rw [List.getElem_drop] at h
        convert h using 2 <;> omega
      have h := bStages_tail_den _ hmem
      have he : dAtB bStages s=bStages[s-3].2 := by
        unfold dAtB
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hs']; rfl
      rw [he]
      exact hmden.trans h
  have hdR : (dAtB bStages m:ℝ)≤dAtB bStages s := by exact_mod_cast hd
  have hdm : (2:ℝ)≤dAtB bStages m := by exact_mod_cast dAtB_ge _ bStages_den _
  unfold probAtB
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hdR

end NDCSGeneral
