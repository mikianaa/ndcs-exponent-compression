import NDCSGeneral.RectangleTailLaw
import NDCSGeneral.ChordNo15FewAssembly
import NDCSGeneral.ChordNo15AllAssembly
import NDCSGeneral.ChordTwo15Assembly
import NDCSGeneral.No15ChordTail
import NDCSGeneral.Two15ChordTail
namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid
attribute [local irreducible] Centre5FourPrefix.gStages
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem rectangle_numerical (two : Bool) : RectangleNumerical two := by
  classical
  intro hi hhi T₁ T₂ T₃ hcap hT₁ hT₂ hT₃
  let ys := ((primesBetween 48611 hi).sort (·≤·)).map fun q=>(q,q)
  let L := (Centre5FourPrefix.gStages++ys).length+1
  have h48 : 48≤L := by
    have hn : 48≤Centre5FourPrefix.gStages.length := by decide +kernel
    simp only [L,List.length_append]
    omega
  have hL : Centre5FourPrefix.gStages.length+((primesBetween 48611 hi).sort (·≤·)).length+1≤L := by simp [L,ys]
  dsimp only
  rw [rectangle_full_sum_split]
  cases two
  · simp only [RectangleCaps, Bool.false_eq_true, if_false] at hcap
    have ht := No15ChordTail.ordinary_tail_numerical L hi hhi hL
    change exactRun (rectFullRows false) L ys (lawAfter Centre5FourPrefix.gStages delta0)<_ at ht
    rcases hcap with ⟨h1,h23|h23⟩
    · obtain ⟨h2,h3⟩ := h23
      have hp := rectangle_prefix_selected false L h48 T₁ T₂ T₃ 2 2 6 h1 h2 h3 hT₁ hT₂ hT₃
        (ChordNo15Few.thresholds.getD 0 0) (ChordNo15Few.thresholds.getD 1 0) (ChordNo15Few.thresholds.getD 2 0)
      have hth : [ChordNo15Few.thresholds.getD 0 0,ChordNo15Few.thresholds.getD 1 0,ChordNo15Few.thresholds.getD 2 0]=ChordNo15Few.thresholds := rfl
      simp only [rectBase,rectPrices,Bool.false_eq_true,if_false] at hp
      rw [hth,ChordNo15Few.run_all] at hp
      norm_num [ChordNo15Few.st50,ChordNo15Few.thresholds] at hp
      let S := ∑ k∈range Centre5FourPrefix.gStages.length, selectedChord false (decide (k∈T₁)) (decide (k∈T₂)) (decide (k∈T₃))
        (Centre5FourPrefix.gStages.getD k (0,2)).1 (Centre5FourPrefix.gStages.getD k (0,2)).2 L (lawAfter (Centre5FourPrefix.gStages.take k) delta0)
      change S≤_ at hp
      change (0:ℝ)+(S/60+exactRun (rectFullRows false) L ys (lawAfter Centre5FourPrefix.gStages delta0)/6)<1
      linarith only [hp,ht]
    · obtain ⟨h2,h3⟩ := h23
      have hp := rectangle_prefix_selected false L h48 T₁ T₂ T₃ 2 3 3 h1 h2 h3 hT₁ hT₂ hT₃
        (ChordNo15All.thresholds.getD 0 0) (ChordNo15All.thresholds.getD 1 0) (ChordNo15All.thresholds.getD 2 0)
      have hth : [ChordNo15All.thresholds.getD 0 0,ChordNo15All.thresholds.getD 1 0,ChordNo15All.thresholds.getD 2 0]=ChordNo15All.thresholds := rfl
      simp only [rectBase,rectPrices,Bool.false_eq_true,if_false] at hp
      rw [hth,ChordNo15All.run_all] at hp
      norm_num [ChordNo15All.st50,ChordNo15All.thresholds] at hp
      let S := ∑ k∈range Centre5FourPrefix.gStages.length, selectedChord false (decide (k∈T₁)) (decide (k∈T₂)) (decide (k∈T₃))
        (Centre5FourPrefix.gStages.getD k (0,2)).1 (Centre5FourPrefix.gStages.getD k (0,2)).2 L (lawAfter (Centre5FourPrefix.gStages.take k) delta0)
      change S≤_ at hp
      change (0:ℝ)+(S/60+exactRun (rectFullRows false) L ys (lawAfter Centre5FourPrefix.gStages delta0)/6)<1
      linarith only [hp,ht]
  · simp only [RectangleCaps, if_true] at hcap
    obtain ⟨h1,h2,h3⟩ := hcap
    have ht := Two15ChordTail.ordinary_tail_numerical L hi hhi hL
    change exactRun (rectFullRows true) L ys (lawAfter Centre5FourPrefix.gStages delta0)<_ at ht
    have hp := rectangle_prefix_selected true L h48 T₁ T₂ T₃ 0 2 4 h1 h2 h3 hT₁ hT₂ hT₃
      (ChordTwo15.thresholds.getD 0 0) (ChordTwo15.thresholds.getD 1 0) (ChordTwo15.thresholds.getD 2 0)
    have hth : [ChordTwo15.thresholds.getD 0 0,ChordTwo15.thresholds.getD 1 0,ChordTwo15.thresholds.getD 2 0]=ChordTwo15.thresholds := rfl
    simp only [rectBase,rectPrices,if_true] at hp
    rw [hth,ChordTwo15.run_all] at hp
    norm_num [ChordTwo15.st50,ChordTwo15.thresholds] at hp
    let S := ∑ k∈range Centre5FourPrefix.gStages.length, selectedChord true (decide (k∈T₁)) (decide (k∈T₂)) (decide (k∈T₃))
      (Centre5FourPrefix.gStages.getD k (0,2)).1 (Centre5FourPrefix.gStages.getD k (0,2)).2 L (lawAfter (Centre5FourPrefix.gStages.take k) delta0)
    change S≤_ at hp
    change (2:ℝ)/6+(S/60+exactRun (rectFullRows true) L ys (lawAfter Centre5FourPrefix.gStages delta0)/6)<1
    linarith only [hp,ht]
end NDCSGeneral
