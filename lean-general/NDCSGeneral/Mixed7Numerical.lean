import NDCSGeneral.Mixed7PrefixSound
import NDCSGeneral.Mixed7CAssembly
import NDCSGeneral.Mixed7Tail
import NDCSGeneral.Mixed7Charge
import NDCSGeneral.Centre7Numerical
import NDCSGeneral.RulePrimeSchedule
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid BinaryRuleCheck
set_option maxHeartbeats 0
attribute [local irreducible] Average7Prefix.stages Centre7No5.stagesNo5 bStages

theorem mixed7_C_prefix (L : ℕ) (hL : 48≤L) (T : Finset ℕ)
    (hcard : T.card≤3) (hT : T⊆range Average7Prefix.stages.tail.length) :
    (∑ k∈range Average7Prefix.stages.tail.length,
      rowsExactOn (if k∈T then mixed7FullRows else mixed7BaseRows)
        (Average7Prefix.stages.tail.getD k (0,2)).1 (Average7Prefix.stages.tail.getD k (0,2)).2 (range L)
        (lawAfter (Average7Prefix.stages.tail.take k) mixed7v))/6 < (525:ℝ)/1000 := by
  classical
  have hu : Mixed7C.mixed7Initial.length=48 := by decide +kernel
  have hv : ∀ j<Mixed7C.mixed7Initial.length,(10^40:ℝ)*mixed7v j≤Mixed7C.mixed7Initial.getD j 0 := by
    intro j hj
    rw [mixed7v_init_eq j (by omega)]
    rcases j with _|_|j
    · norm_num [Mixed7C.mixed7Initial,List.getD]
    · norm_num [Mixed7C.mixed7Initial,List.getD]
    · simp
  have h := mixed7_prefix_selected L hL T hcard hT (Mixed7C.thresholds.getD 0 0) Mixed7C.mixed7Initial hu hv
  have hth : [Mixed7C.thresholds.getD 0 0]=Mixed7C.thresholds := rfl
  rw [hth,Mixed7C.run_all] at h
  let S := ∑ k∈range Average7Prefix.stages.tail.length,
      rowsExactOn (if k∈T then mixed7FullRows else mixed7BaseRows)
        (Average7Prefix.stages.tail.getD k (0,2)).1 (Average7Prefix.stages.tail.getD k (0,2)).2 (range L)
        (lawAfter (Average7Prefix.stages.tail.take k) mixed7v)
  change S≤_ at h
  change S/6<_
  norm_num [Mixed7C.st50,Mixed7C.thresholds] at h
  linarith

theorem mixed7_schedule_form (hi : ℕ) :
    ruleSchedule hi=(2,8)::(2,12)::(Average7Prefix.stages.tail++ruleTail hi) := by
  unfold ruleSchedule
  rw [bStages_eq_gStages,LargeCentreGe13.stage_relation,Centre7No5.stages_cons]
  rfl

theorem mixed7_sum_later (zs : List Stage) (f : ℕ→Bool) :
    ∑ k∈range (((2,8)::(2,12)::zs : List Stage).length),mixed7Charge ((2,8)::(2,12)::zs) (f k) k =
      1/6+ (∑ k∈range zs.length,
        rowsExactOn (if f (k+2) then mixed7FullRows else mixed7BaseRows)
          (zs.getD k (0,2)).1 (zs.getD k (0,2)).2 (range (zs.length+3))
          (lawAfter ((2,8)::zs.take k) delta0))/6 := by
  simp only [List.length_cons]
  rw [show zs.length+1+1=2+zs.length by omega,sum_range_add]
  have h0 := (mixed7_early zs (f 0)).1
  have h1 := (mixed7_early zs (f 1)).2
  rw [sum_range_succ,sum_range_one,h0,h1,zero_add,sum_div]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  rw [show 2+k=k+2 by omega,mixed7_grid_stage zs k (zs.length+3) hk' (by omega)]

theorem mixed7_full_numerical (hi : ℕ) (hhi : 33554432≤hi) :
    (∑ k∈range (ruleSchedule hi).length,mixed7Charge (ruleSchedule hi) true k)<(796:ℝ)/1000 := by
  rw [mixed7_schedule_form,mixed7_sum_later]
  let xs := Average7Prefix.stages.tail
  let ys := ruleTail hi
  let M := (xs++ys).length+3
  have hx : Average7Prefix.stages=(2,8)::xs := by simp only [xs,Centre7No5.stages_cons,List.tail_cons]
  have hM : 48≤M := by
    have hn : 48≤Average7Prefix.stages.length := by decide +kernel
    rw [hx,List.length_cons] at hn
    simp [M,List.length_append]; omega
  have hM' : Average7Prefix.stages.length+((primesBetween 48611 hi).sort (·≤·)).length+1≤M := by
    rw [hx,List.length_cons]
    simp [M,ys,ruleTail]; omega
  have hpre := centre7_six_prefix M hM
  change exactRun mixed7FullRows M Average7Prefix.stages delta0/6<_ at hpre
  have ht := Mixed7Tail.ordinary_tail_numerical M hi hhi hM'
  change exactRun mixed7FullRows M ys (lawAfter Average7Prefix.stages delta0)<_ at ht
  have he : exactRun mixed7FullRows M (Average7Prefix.stages++ys) delta0 =
      1+(∑ k∈range (xs++ys).length, rowsExactOn mixed7FullRows ((xs++ys).getD k (0,2)).1
        ((xs++ys).getD k (0,2)).2 (range M) (lawAfter ((2,8)::(xs++ys).take k) delta0)) := by
    rw [hx,List.cons_append,exactRun,exactRun_sum_prefix]
    have he0 : rowsExactOn mixed7FullRows 2 8 (range M) delta0=1 := by
      rw [rowsExactOn_point]
      rw [sum_eq_single 0]
      · norm_num [mixed7FullRows,pointRowCost,rowPhi,delta0,pos]
      · intro j hj hj0; simp [delta0,hj0]
      · simp
    rw [he0]
    rfl
  rw [exactRun_append] at he
  change 1/6+(∑ k∈range (xs++ys).length,rowsExactOn mixed7FullRows ((xs++ys).getD k (0,2)).1
    ((xs++ys).getD k (0,2)).2 (range M) (lawAfter ((2,8)::(xs++ys).take k) delta0))/6<_
  linarith


theorem mixed7_C_numerical (hi : ℕ) (hhi : 33554432≤hi) (T : Finset ℕ)
    (hcard : T.card≤3) (hT : T⊆range Average7Prefix.stages.tail.length) :
    (∑ k∈range (ruleSchedule hi).length,
      mixed7Charge (ruleSchedule hi)
        (decide (k<2 ∨ Average7Prefix.stages.tail.length≤k-2 ∨ k-2∈T)) k)<(695:ℝ)/1000 := by
  classical
  rw [mixed7_schedule_form,mixed7_sum_later]
  let xs := Average7Prefix.stages.tail
  let ys := ruleTail hi
  let ss := xs++ys
  let M := ss.length+3
  have hx : Average7Prefix.stages=(2,8)::xs := by simp only [xs,Centre7No5.stages_cons,List.tail_cons]
  have hM : 48≤M := by
    have hn : 48≤Average7Prefix.stages.length := by decide +kernel
    rw [hx,List.length_cons] at hn
    simp [M,ss,List.length_append]; omega
  have hM' : Average7Prefix.stages.length+((primesBetween 48611 hi).sort (·≤·)).length+1≤M := by
    rw [hx,List.length_cons]
    simp [M,ss,ys,ruleTail]; omega
  have hp := mixed7_C_prefix M hM T hcard hT
  have ht := Mixed7Tail.ordinary_tail_numerical M hi hhi hM'
  change exactRun mixed7FullRows M ys (lawAfter Average7Prefix.stages delta0)<_ at ht
  let F (k : ℕ) := rowsExactOn (if xs.length≤k ∨ k∈T then mixed7FullRows else mixed7BaseRows)
    (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (range M) (lawAfter ((2,8)::ss.take k) delta0)
  have hsum : (∑ k∈range ss.length,F k)=
      (∑ k∈range xs.length,rowsExactOn (if k∈T then mixed7FullRows else mixed7BaseRows)
        (xs.getD k (0,2)).1 (xs.getD k (0,2)).2 (range M) (lawAfter (xs.take k) mixed7v))+
      exactRun mixed7FullRows M ys (lawAfter Average7Prefix.stages delta0) := by
    have hlen : ss.length=xs.length+ys.length := List.length_append
    rw [hlen,sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      have hg : ss.getD k (0,2)=xs.getD k (0,2) := by
        unfold ss
        rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hk']
      have ht' : ss.take k=xs.take k := by simp [ss,List.take_append,hk'.le]
      unfold F
      rw [hg,ht']
      simp only [not_le_of_gt hk',false_or]
      rfl
    · rw [exactRun_sum_prefix]
      apply sum_congr rfl
      intro k hk
      have hg : ss.getD (xs.length+k) (0,2)=ys.getD k (0,2) := by
        unfold ss
        rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),show xs.length+k-xs.length=k by omega]
      have ht' : ss.take (xs.length+k)=xs++ys.take k := by simp [ss,List.take_append]
      unfold F
      rw [hg,ht',← List.cons_append,←hx,lawAfter_append]
      simp
  have he : (∑ k∈range ss.length,rowsExactOn
      (if decide (k+2<2 ∨ xs.length≤k+2-2 ∨ k+2-2∈T) then mixed7FullRows else mixed7BaseRows)
      (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (range M) (lawAfter ((2,8)::ss.take k) delta0))=
      ∑ k∈range ss.length,F k := by
    apply sum_congr rfl
    intro k hk
    simp [F,show ¬k+2<2 by omega]
  change 1/6+(_)/6<_
  rw [he,hsum]
  linarith

theorem momentProduct_one_sq_le (ss : List Stage) (hden : ∀ s∈ss,2≤s.2) :
    (momentProduct 1 ss)^2≤momentProduct 2 ss := by
  induction ss with
  | nil=>norm_num [momentProduct]
  | cons s ss ih =>
    have hd := hden s List.mem_cons_self
    have ha : 0≤(2:ℝ)/s.2 ∧ (2:ℝ)/s.2≤1 := by
      constructor
      · positivity
      · exact (div_le_one (by positivity)).mpr (by exact_mod_cast hd)
    have h := ih (fun t ht=>hden t (List.mem_cons_of_mem _ ht))
    simp only [momentProduct,List.map_cons,List.prod_cons] at h ⊢
    have hx : ((1+(2^1-1)*(2/(s.2:ℝ))))^2≤1+(2^2-1)*(2/(s.2:ℝ)) := by
      norm_num
      nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr ha.2)]
    rw [mul_pow]
    exact mul_le_mul hx h (sq_nonneg _) (by positivity)

theorem mixed7_prefix_product : momentProduct 1 bStages≤50 := by
  have h := momentProduct_one_sq_le Average7Prefix.stages Average7Prefix.denominators
  have h2 := Average7Prefix.mom2_bound
  have h1 : momentProduct 1 Average7Prefix.stages≤40 := by
    nlinarith [momentProduct_nonneg 1 Average7Prefix.stages]
  have he : momentProduct 1 bStages=(7/6:ℝ)*momentProduct 1 Average7Prefix.stages := by
    rw [bStages_eq_gStages,LargeCentreGe13.stage_relation,Centre7No5.stages_cons]
    norm_num [momentProduct]
    ring
  rw [he]
  linarith

end NDCSGeneral
