import NDCSGeneral.MarkedGrid
import NDCSGeneral.MarkedMaxStage
import NDCSGeneral.RemainingCases
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid BinaryRuleCheck ShortUniform
open NDCS.ListProg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] bStages LargeCentre11.gStages ruleSchedule

theorem markedCharge_nonneg (ss : List Stage) (hq : GoodB ss) (p k : ℕ) :
    0≤extraCharge ss (.marked p) k := by
  unfold extraCharge
  apply bexp_nonneg
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have h := probAtB_mem ss hq (i+3)
    simpa [probAtB,dAtB] using h
  · intro c b j
    unfold extraCost markedCost NDCS.pos
    positivity

theorem marked_insertion_bound (p : ℕ) (hp : 2≤p) (hpb : p<bStages.length) :
    extraCharge bStages (.marked p) p<(298:ℝ)/1000 := by
  by_cases hpre : p<pref1.length
  · exact marked_insertion_prefix_bound p hp hpre
  · have hsum := markedCharge_tail_le pref1 suff1 (split1 ▸ bStages_den) p
    have hM : 48≤pref1.length+suff1.length+1 := by rw [preLen1]; omega
    have hsu := short_uniform_suff1 _ hM
    have hidx : p-pref1.length<suff1.length := by rw [split1,List.length_append] at hpb; omega
    have h := single_le_sum (f:=fun k=>extraCharge (pref1++suff1) (.marked p) (pref1.length+k))
      (fun k hk=>markedCharge_nonneg _ (split1 ▸ bStages_den) p _) (mem_range.mpr hidx)
    dsimp at h
    rw [show pref1.length+(p-pref1.length)=p by omega,←split1] at h
    rw [←split1] at hsum
    linarith

theorem marked_before0 (p : ℕ) (hp : 2≤p) :
    extraCharge bStages (.marked p) 0=0 := by
  rw [bStages_cons3]
  unfold extraCharge extraRole extraCost
  simp [bexp,markedCost,markedCount,show p≠0 by omega,NDCS.pos,List.getD]

theorem marked_before1 (p : ℕ) (hp : 2≤p) :
    extraCharge bStages (.marked p) 1=(1:ℝ)/24 := by
  rw [bStages_cons3]
  unfold extraCharge extraRole extraCost
  rw [show List.range 1=[0] by decide]
  norm_num [bexp,markedCost,markedCount,markedRole,show 0≠p by omega,show 1≠p by omega,show p≠1 by omega,
    Role.shift,NDCS.pos,List.getD]

theorem marked_before2 (p : ℕ) (hp : 2<p) :
    extraCharge bStages (.marked p) 2=0 := by
  rw [bStages_cons3]
  unfold extraCharge extraRole extraCost
  rw [show List.range 2=[0,1] by decide]
  norm_num [bexp,markedCost,markedCount,markedRole,show 0≠p by omega,show 1≠p by omega,show p≠1 by omega,show p≠2 by omega,
    Role.shift,NDCS.pos,List.getD]

theorem first_two_grid_cost (M : ℕ) (hM : 2≤M) :
    (∑ k∈range 2,rowsExactOn LargeCentre11.gridRows (LargeCentre11.gStages.getD k (0,2)).1
      (LargeCentre11.gStages.getD k (0,2)).2 (range M)
      (lawAfter (LargeCentre11.gStages.take k) GridCert.delta0))/7=(17:ℝ)/56 := by
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
  have hf (k : ℕ) (hk : k<2) :
      rowsExactOn LargeCentre11.gridRows (LargeCentre11.gStages.getD k (0,2)).1
        (LargeCentre11.gStages.getD k (0,2)).2 (range M) (lawAfter (LargeCentre11.gStages.take k) GridCert.delta0)=
      rowsExactOn LargeCentre11.gridRows (LargeCentre11.gStages.getD k (0,2)).1
        (LargeCentre11.gStages.getD k (0,2)).2 (range (k+1)) (lawAfter (LargeCentre11.gStages.take k) GridCert.delta0) := by
    symm
    apply rowsExact_extend _ _ _ _ _ (by omega)
    intro j hj
    exact lawAfter_support _ _ 0 (fun j hj=>by simp [GridCert.delta0,ne_of_gt hj]) j
      (by rw [List.length_take]; omega)
  rw [hf 0 (by decide),hf 1 (by decide)]
  rw [LargeCentre11.gStage_cons]
  norm_num [rowsExactOn,LargeCentre11.gridRows,rowPhi,lawAfter,GridCert.delta0,NDCS.pos,
    conv_bin,binPt,prevR,List.getD,sum_range_succ]

theorem marked_after_two_sum :
    (∑ k∈range (bStages.length-3),extraCharge bStages (.marked 2) (k+3))<(524:ℝ)/1000 := by
  let M := bStages.length+1
  have hlen : bStages.length=LargeCentre11.gStages.length+1 := by
    rw [bStages_cons3]
    have h : 2≤LargeCentre11.gStages.length := by decide +kernel
    simp only [List.length_cons,List.length_tail]
    omega
  have hM : 48≤M := by
    have h : 48≤bStages.length := by decide +kernel
    unfold M
    omega
  have hg := LargeCentre11.gridPrefix M hM
  rw [exactRun_sum_prefix,show LargeCentre11.gStages.length=2+(bStages.length-3) by omega,sum_range_add] at hg
  have he : (∑ k∈range (bStages.length-3), extraCharge bStages (.marked 2) (k+3))=
      (∑ k∈range (bStages.length-3),rowsExactOn LargeCentre11.gridRows
        (LargeCentre11.gStages.getD (2+k) (0,2)).1 (LargeCentre11.gStages.getD (2+k) (0,2)).2
        (range M) (lawAfter (LargeCentre11.gStages.take (2+k)) GridCert.delta0))/7 := by
    rw [sum_div]
    apply sum_congr rfl
    intro k hk
    have h := mem_range.mp hk
    simpa [Nat.add_comm 2 k] using marked_grid_stage k M (by omega) (by unfold M; omega)
  have hfirst := first_two_grid_cost M (by omega)
  rw [he]
  linarith

theorem marked_prefix_bound (p : ℕ) (hp : 2≤p) :
    (∑ k∈range bStages.length,extraCharge bStages (.marked p) k)<(864:ℝ)/1000 := by
  have hl : 3≤bStages.length := by decide +kernel
  have hmax : ∀ k<bStages.length,2≤k→extraCharge bStages (.marked k) k<(298:ℝ)/1000 :=
    fun k hk hk2=>marked_insertion_bound k hk2 hk
  let f := fun k=>extraCharge bStages (.marked p) k
  let g := fun k=>extraCharge bStages (.marked 2) k
  have hg (k : ℕ) : 0≤g k := markedCharge_nonneg bStages bStages_den 2 k
  have hsum : (∑ k∈range bStages.length,f k)≤
      (1:ℝ)/24+(∑ k∈range (bStages.length-3),g (k+3))+(298:ℝ)/1000 := by
    let N := range (bStages.length-2)
    have he : bStages.length=2+(bStages.length-2) := by omega
    nth_rw 1 [he]
    rw [sum_range_add]
    have hh0 : f 0=0 := marked_before0 p hp
    have hh1 : f 1=1/24 := marked_before1 p hp
    rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add,hh0,hh1]
    have hb (k : ℕ) (hk : k∈N) :
        f (2+k)≤(if k=0 then 0 else g (2+k))+(if 2+k=p then (298:ℝ)/1000 else 0) := by
      have hkb : 2+k<bStages.length := by have := mem_range.mp hk; omega
      by_cases hkp : 2+k=p
      · rw [if_pos hkp]
        have hx := hmax (2+k) hkb (by omega)
        have hy : f (2+k)=extraCharge bStages (.marked (2+k)) (2+k) := by rw [hkp]
        rw [hy]
        split_ifs <;> linarith [hg (2+k)]
      · rw [if_neg hkp,add_zero]
        by_cases hk0 : k=0
        · subst k
          rw [if_pos rfl]
          simpa [f] using (marked_before2 p (by omega : 2<p)).le
        · rw [if_neg hk0]
          exact marked_after_bound p (2+k) hp (by omega) hkp hkb
    have ht := sum_le_sum (s:=N) hb
    rw [sum_add_distrib] at ht
    have hsingle : (∑ k∈N,if 2+k=p then (298:ℝ)/1000 else 0)≤(298:ℝ)/1000 := by
      rw [← sum_filter]
      have hc : (N.filter fun k=>2+k=p).card≤1 := by
        rw [card_le_one]
        intro x hx y hy
        have h1 := (mem_filter.mp hx).2
        have h2 := (mem_filter.mp hy).2
        omega
      simp only [sum_const,nsmul_eq_mul]
      have hc' : ((N.filter fun k=>2+k=p).card:ℝ)≤1 := by exact_mod_cast hc
      linarith
    have hrest : (∑ k∈N,if k=0 then 0 else g (2+k))=
        ∑ k∈range (bStages.length-3),g (k+3) := by
      unfold N
      rw [show bStages.length-2=(bStages.length-3)+1 by omega,sum_range_succ']
      simp only [if_true,add_zero,zero_add,Nat.succ_ne_zero,if_false]
      apply sum_congr rfl
      intro k hk
      congr 1 <;> omega
    rw [hrest] at ht
    linarith
  have h := marked_after_two_sum
  norm_num at hsum h ⊢
  linarith

theorem mixed_large_numeric (hi : ℕ) (hhi : 33554432≤hi) (p : ℕ) (hp : 2≤p)
    (_ : p<(ruleSchedule hi).length) :
    (∑ k∈range (ruleSchedule hi).length,extraCharge (ruleSchedule hi) (.marked p) k)<1 := by
  unfold ruleSchedule
  rw [List.length_append,sum_range_add]
  have hpre : (∑ k∈range bStages.length,extraCharge (bStages++ruleTail hi) (.marked p) k)=
      (∑ k∈range bStages.length,extraCharge bStages (.marked p) k) := by
    apply sum_congr rfl
    intro k hk
    exact markedCharge_append_left _ _ p k (mem_range.mp hk)
  rw [hpre]
  have h := marked_prefix_bound p hp
  have ht := markedCharge_tail_le bStages (ruleTail hi) (ruleTail_good hi) p
  have hn := BinomialTail.ordinary_tail_numerical_sharp (bStages.length+(ruleTail hi).length+1) hi hhi
    (by rw [←bStages_eq_gStages]; simp [ruleTail,List.length_map])
  change exactRun uniformRuleRows (bStages.length+(ruleTail hi).length+1) (ruleTail hi)
    (lawAfter LargeCentreGe13.gStages GridCert.delta0)<_ at hn
  rw [←bStages_eq_gStages] at hn
  linarith

theorem mixed_large_verified : MixedLargeSliceBranch :=
  mixed_large_of_numeric all_six_rules_verified mixed_large_numeric

end NDCSGeneral
