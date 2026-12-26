import NDCSGeneral.RectanglePrefixSound
import NDCSGeneral.RectangleArithmetic
namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid
attribute [local irreducible] Centre5FourPrefix.gStages

def rectFullRows (two : Bool) : List Row :=
  if two then [⟨4,1,0⟩,⟨1,3,0⟩,⟨1,5,0⟩]
  else [⟨2,1,0⟩,⟨2,2,0⟩,⟨1,3,0⟩,⟨1,6,0⟩]

theorem selectedChord_all (two : Bool) (t d L : ℕ) (v : ℕ→ℝ) :
    selectedChord two true true true t d L v/60=rowsExactOn (rectFullRows two) t d (range L) v/6 := by
  unfold selectedChord
  simp only [if_true]
  rw [rowsExactOn_point,rowsExactOn_point,diffRowsExact_point,diffRowsExact_point,diffRowsExact_point,
    ←sum_add_distrib,←sum_add_distrib,←sum_add_distrib,sum_div,sum_div]
  apply sum_congr rfl
  intro j hj
  cases two <;> norm_num [rectBase,rectPrices,rectFullRows,no15Base,no15Prices,two15Base,two15Prices,
    pointRowCost,diffPointCost,diffRowPhi,List.getD_cons_zero,List.getD_cons_succ] <;> ring

theorem rectangle_full_sum_split (two : Bool) (ys : List Stage) (T₁ T₂ T₃ : Finset ℕ) :
    let xs := Centre5FourPrefix.gStages
    let ss := xs++ys
    let L := ss.length+1
    (∑ k∈range ss.length,selectedChord two
      (rectangleFlag xs.length T₁ k) (rectangleFlag xs.length T₂ k) (rectangleFlag xs.length T₃ k)
      (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 L (lawAfter (ss.take k) delta0)/60) =
      (∑ k∈range xs.length,selectedChord two (decide (k∈T₁)) (decide (k∈T₂)) (decide (k∈T₃))
        (xs.getD k (0,2)).1 (xs.getD k (0,2)).2 L (lawAfter (xs.take k) delta0))/60+
      exactRun (rectFullRows two) L ys (lawAfter xs delta0)/6 := by
  dsimp only
  let xs := Centre5FourPrefix.gStages
  let ss := xs++ys
  let L := ss.length+1
  change (∑ k∈range ss.length,selectedChord two
      (rectangleFlag xs.length T₁ k) (rectangleFlag xs.length T₂ k) (rectangleFlag xs.length T₃ k)
      (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 L (lawAfter (ss.take k) delta0)/60)=
      (∑ k∈range xs.length,selectedChord two (decide (k∈T₁)) (decide (k∈T₂)) (decide (k∈T₃))
        (xs.getD k (0,2)).1 (xs.getD k (0,2)).2 L (lawAfter (xs.take k) delta0))/60+
      exactRun (rectFullRows two) L ys (lawAfter xs delta0)/6
  have hlen : ss.length=xs.length+ys.length := List.length_append
  nth_rw 1 [hlen]
  rw [sum_range_add]
  have h1 : (∑ k∈range xs.length,selectedChord two
      (rectangleFlag xs.length T₁ k) (rectangleFlag xs.length T₂ k) (rectangleFlag xs.length T₃ k)
      (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 L (lawAfter (ss.take k) delta0)/60)=
      (∑ k∈range xs.length,selectedChord two (decide (k∈T₁)) (decide (k∈T₂)) (decide (k∈T₃))
        (xs.getD k (0,2)).1 (xs.getD k (0,2)).2 L (lawAfter (xs.take k) delta0))/60 := by
    rw [sum_div]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    have ht : ss.take k=xs.take k := by simp [ss,List.take_append,hk'.le]
    have hg : ss.getD k (0,2)=xs.getD k (0,2) := by
      unfold ss
      rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hk']
    rw [ht,hg]; simp [rectangleFlag,not_le_of_gt hk']
  have h2 : (∑ k∈range ys.length,selectedChord two
      (rectangleFlag xs.length T₁ (xs.length+k)) (rectangleFlag xs.length T₂ (xs.length+k))
      (rectangleFlag xs.length T₃ (xs.length+k)) (ss.getD (xs.length+k) (0,2)).1
      (ss.getD (xs.length+k) (0,2)).2 L (lawAfter (ss.take (xs.length+k)) delta0)/60)=
      exactRun (rectFullRows two) L ys (lawAfter xs delta0)/6 := by
    rw [exactRun_sum_prefix,sum_div]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    have ht : ss.take (xs.length+k)=xs++ys.take k := by
      simp [ss,List.take_append]
    have hg : ss.getD (xs.length+k) (0,2)=ys.getD k (0,2) := by
      unfold ss
      rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),show xs.length+k-xs.length=k by omega]
    rw [ht,hg,lawAfter_append]
    simp only [rectangleFlag,show xs.length≤xs.length+k by omega,true_or,decide_true,selectedChord_all]
  rw [h1,h2]

/-- Numerical obligation for either doubled-five rectangle. -/
def RectangleNumerical (two : Bool) : Prop :=
  ∀ hi≥33554432, ∀ T₁ T₂ T₃ : Finset ℕ,RectangleCaps two T₁ T₂ T₃ →
    T₁⊆range Centre5FourPrefix.gStages.length → T₂⊆range Centre5FourPrefix.gStages.length →
    T₃⊆range Centre5FourPrefix.gStages.length →
    let ss := Centre5FourPrefix.gStages++((primesBetween 48611 hi).sort (·≤·)).map fun q=>(q,q)
    (if two then (2:ℝ)/6 else 0)+(∑ k∈range ss.length,selectedChord two
      (rectangleFlag Centre5FourPrefix.gStages.length T₁ k) (rectangleFlag Centre5FourPrefix.gStages.length T₂ k)
      (rectangleFlag Centre5FourPrefix.gStages.length T₃ k)
      (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (ss.length+1) (lawAfter (ss.take k) delta0)/60)<1

end NDCSGeneral
