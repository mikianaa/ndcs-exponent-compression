import NDCSGeneral.RuleTailBound
import NDCSGeneral.BinaryRuleSchedule
import NDCSGeneral.BlockMoments
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
open NDCS.ListProg

noncomputable def ruleShift (r : Rule ℕ) (i : ℕ) : Role := ruleRole r (i-3)

theorem before_shift (k : ℕ) : before (k+3)=(List.range k).map (fun i=>3+i) := by
  unfold before
  rw [show k+3-3=k by omega,List.range'_eq_map_range]

theorem ruleShift_posList (r : Rule ℕ) (ss : List Stage) (k : ℕ) :
    posList (before (k+3)) (probAtB ss) (ruleShift r)=
      (List.range k).map (fun i=>((2:ℝ)/(ss.getD i (0,2)).2,ruleRole r i)) := by
  rw [before_shift]
  simp only [posList,List.map_map]
  apply List.map_congr_left
  intro i hi
  simp [Function.comp_def,probAtB,dAtB,ruleShift,show 3+i-3=i by omega]

theorem ruleShift_x (r : Rule ℕ) (k : ℕ) :
    xOf (codeOf (ruleShift r (k+3)))=if k∈r.centres then 1 else 0 := by
  rw [xOf_codeOf]
  by_cases hc : k∈r.centres <;> by_cases hb : k∈r.leaves <;> simp [ruleShift,ruleRole,hc,hb]

theorem ruleShift_y (r : Rule ℕ) (hr : r.Distinct) (k : ℕ) :
    yOf (codeOf (ruleShift r (k+3)))=if k∈r.leaves then 1 else 0 := by
  rw [yOf_codeOf]
  by_cases hc : k∈r.centres
  · have hn := disjoint_left.mp (Rule.disjoint_centres_leaves hr) hc
    simp [ruleShift,ruleRole,hc,hn]
  · by_cases hb : k∈r.leaves <;> simp [ruleShift,ruleRole,hc,hb]

theorem ruleShift_stageCost (r : Rule ℕ) (hr : r.Distinct) (ss : List Stage) (k L : ℕ) :
    stageCostB r.kind ss L (ruleShift r) (k+3)=
      bexp ((List.range k).map fun i=>((2:ℝ)/(ss.getD i (0,2)).2,ruleRole r i))
        (gCost r.kind (if k∈r.centres then 1 else 0) (if k∈r.leaves then 1 else 0)
          0 (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 L) := by
  unfold stageCostB
  rw [ruleShift_posList,ruleShift_x,ruleShift_y r hr]
  simp [tAtB,dAtB]

theorem roleSuccess_centre_le_one (r : Rule ℕ) (k : ℕ) (v : ℕ → ℝ) :
    roleSuccess (ruleRole r) .centre k v≤1 := by
  rw [roleSuccess_rule_centre]
  exact (card_le_card inter_subset_right).trans ((Rule.centres_card_le r).trans (Rule.nC_le_one r))

theorem ruleShift_count (r : Rule ℕ) (k : ℕ) (b : Role) :
    (before (k+3)).countP (fun i=>decide (ruleShift r i=b))=
      roleSuccess (ruleRole r) b k (fun _=>1) := by
  rw [before_shift,List.countP_map,List.countP_eq_length_filter]
  simp only [Function.comp_def,ruleShift,Nat.add_sub_cancel_left]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),List.toFinset_filter,List.toFinset_range]
  classical
  simp [roleSuccess]

theorem ruleShift_cap (r : Rule ℕ) (hr : r.Distinct) (k : ℕ) (hk : 3≤k) :
    stC (ruleShift r) k+xOf (codeOf (ruleShift r k))≤r.kind.nC ∧
    stB (ruleShift r) k+yOf (codeOf (ruleShift r k))≤r.kind.nL := by
  rw [← stC_succ _ _ hk,← stB_succ _ _ hk]
  have he : k+1=(k-3+1)+3 := by omega
  rw [he]
  unfold stC stB
  rw [ruleShift_count,ruleShift_count,roleSuccess_rule_centre,roleSuccess_rule_leaf _ hr]
  exact ⟨(card_le_card inter_subset_right).trans (Rule.centres_card_le r),
    (card_le_card inter_subset_right).trans (Rule.leaves_card_le r)⟩

theorem momentProduct_one_le (r : ℕ) (ss : List Stage) :
    1≤momentProduct r ss := by
  induction ss with
  | nil => simp [momentProduct]
  | cons s ss ih =>
    change 1≤(1+((2:ℝ)^r-1)*(2/(s.2:ℝ)))*momentProduct r ss
    have hp : 1≤(2:ℝ)^r := one_le_pow₀ (by norm_num)
    have h : (1:ℝ)≤1+((2:ℝ)^r-1)*(2/(s.2:ℝ)) := by
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp) (by positivity))
    exact one_le_mul_of_one_le_of_one_le h ih

theorem momentProduct_take_le (r : ℕ) (ss : List Stage) (k : ℕ) :
    momentProduct r (ss.take k)≤momentProduct r ss := by
  have h := momentProduct_append r (ss.take k) (ss.drop k)
  rw [List.take_append_drop] at h
  rw [h]
  exact le_mul_of_one_le_right (momentProduct_nonneg _ _) (momentProduct_one_le _ _)

theorem bStages_eq_gStages : BinaryRuleCheck.bStages=LargeCentreGe13.gStages := rfl

theorem rulePrefixMoment (k : ℕ) (hk : k≤BinaryRuleCheck.bStages.length) :
    (∑ j∈range (k+1),countLaw (fun i => (2:ℝ)/(BinaryRuleCheck.bStages.getD i (0,2)).2) k j * (8:ℝ)^j)≤26000000 := by
  rw [countLaw_eq_stages _ k hk]
  have h := actual_moment_product 3 (BinaryRuleCheck.bStages.take k)
  rw [List.length_take, min_eq_left hk] at h
  unfold moment at h
  simp only [pow_mul,show (2:ℝ)^3=8 by norm_num] at h
  rw [h]
  exact (momentProduct_take_le _ _ _).trans (bStages_eq_gStages ▸ LargeCentreGe13.gMoment3)

end NDCSGeneral
