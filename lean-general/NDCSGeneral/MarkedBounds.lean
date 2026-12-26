import NDCSGeneral.ExtraDistortion
import NDCSGeneral.RuleEarlyPairTriangle
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid BinaryRuleCheck
open NDCS.ListProg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] bStages ruleSchedule

def baseRows : List Row := [⟨1,1,0⟩]

theorem roleSuccess_marked_leaf (p k : ℕ) (v : ℕ → ℝ) :
    roleSuccess (markedRole p) .leaf k v=0 := by
  classical
  unfold roleSuccess markedRole
  have h : (range k).filter (fun i=>(if i=p then Role.centre else .ord)=.leaf ∧ 1≤v i)=∅ := by
    ext i
    simp only [mem_filter,mem_range,notMem_empty,iff_false]
    split_ifs <;> simp
  rw [h,card_empty]

theorem markedCost_le_uniform (p k t d : ℕ) (v : ℕ → ℝ) :
    markedCost p k t d (roleSuccess (markedRole p) .centre k v)
      (roleSuccess (markedRole p) .leaf k v) (roleSuccess (markedRole p) .ord k v)≤
      pointRowCost uniformRuleRows t d (successCount k v) := by
  have hc := roleSuccess_marked_centre p k v
  have hl := roleSuccess_marked_leaf p k v
  have ht := roleSuccess_total (markedRole p) k v
  rw [hl,hc,add_zero] at ht
  unfold markedCost pointRowCost uniformRuleRows rowPhi
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.cast_one,one_mul,
    Nat.cast_ofNat,Nat.cast_zero,mul_zero,sub_zero]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold NDCS.pos
  apply max_le_max _ le_rfl
  rw [hc]
  by_cases hp : p∈successes k v
  · rw [if_pos hp] at ht ⊢
    have hpk : p≠k := by
      intro h; subst p; simp [successes] at hp
    rw [←ht,add_comm,pow_succ]
    simp [markedCount,hpk]
    have hpow : 0≤(2:ℝ)^roleSuccess (markedRole p) .ord k v := by positivity
    linarith
  · rw [if_neg hp,zero_add] at ht
    rw [if_neg hp,←ht]
    simp only [markedCount,if_pos rfl]
    split_ifs <;> simp_all <;> nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤2) (roleSuccess (markedRole p) .ord k v)]

theorem markedCharge_uniform (ss : List Stage) (hq : GoodB ss) (p k M : ℕ)
    (hk : k<ss.length) (hM : k+1≤M) :
    extraCharge ss (.marked p) k≤rowsExactOn uniformRuleRows (ss.getD k (0,2)).1 (ss.getD k (0,2)).2
      (range M) (lawAfter (ss.take k) GridCert.delta0) := by
  let a := fun i => (2:ℝ)/(ss.getD i (0,2)).2
  have ha : ∀ i,0≤a i ∧ a i≤1 := by
    intro i
    have h := probAtB_mem ss hq (i+3)
    simpa [a,probAtB,dAtB] using h
  unfold extraCharge
  change bexp ((List.range k).map fun i=>(a i,markedRole p i)) (markedCost p k _ _)≤_
  rw [← binaryEx_roles a (markedRole p) k _ (fun _=>0)]
  rw [← countLaw_eq_stages ss k hk.le,← rowsExact_extend _ _ _ _ _ hM _ (countLaw_support a k),
    rowsExactOn_point,← binaryEx_count a k _ (fun _=>0)]
  exact binaryEx_mono a ha _ _ (fun v _=>markedCost_le_uniform p k _ _ v) k _ (fun _=>Or.inl rfl)

theorem markedCost_before_le (p k t d : ℕ) (hpk : k<p) (v : ℕ → ℝ) :
    markedCost p k t d (roleSuccess (markedRole p) .centre k v)
      (roleSuccess (markedRole p) .leaf k v) (roleSuccess (markedRole p) .ord k v)=
      pointRowCost baseRows t d (successCount k v) := by
  have hn : p∉successes k v := by
    intro h
    have hlt := mem_range.mp (mem_filter.mp h).1
    omega
  have hc := roleSuccess_marked_centre p k v
  rw [if_neg hn] at hc
  have hl := roleSuccess_marked_leaf p k v
  have ht := roleSuccess_total (markedRole p) k v
  rw [hc,hl,zero_add,zero_add] at ht
  simp [markedCost,markedCount,ne_of_gt hpk,hc,ht,pointRowCost,baseRows,rowPhi]

theorem markedCharge_before (ss : List Stage) (p k M : ℕ)
    (hk : k<ss.length) (hpk : k<p) (hM : k+1≤M) :
    extraCharge ss (.marked p) k=rowsExactOn baseRows (ss.getD k (0,2)).1 (ss.getD k (0,2)).2
      (range M) (lawAfter (ss.take k) GridCert.delta0) := by
  let a := fun i => (2:ℝ)/(ss.getD i (0,2)).2
  unfold extraCharge
  change bexp ((List.range k).map fun i=>(a i,markedRole p i)) (markedCost p k _ _) =_
  rw [← binaryEx_roles a (markedRole p) k _ (fun _=>0)]
  rw [← countLaw_eq_stages ss k hk.le,← rowsExact_extend _ _ _ _ _ hM _ (countLaw_support a k),
    rowsExactOn_point,← binaryEx_count a k _ (fun _=>0)]
  congr 1
  funext v
  exact markedCost_before_le p k _ _ hpk v

theorem markedCharge_append_left (xs ys : List Stage) (p k : ℕ) (hk : k<xs.length) :
    extraCharge (xs++ys) (.marked p) k=extraCharge xs (.marked p) k := by
  unfold extraCharge
  have hh : (xs++ys).getD k (0,2)=xs.getD k (0,2) := by
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hk]
  rw [hh]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' : i<xs.length := (List.mem_range.mp hi).trans hk
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hi']

theorem markedCharge_tail_le (xs ys : List Stage) (hq : GoodB (xs++ys)) (p : ℕ) :
    (∑ k∈range ys.length,extraCharge (xs++ys) (.marked p) (xs.length+k))≤
      exactRun uniformRuleRows (xs.length+ys.length+1) ys (lawAfter xs GridCert.delta0) := by
  rw [exactRun_sum_prefix]
  apply sum_le_sum
  intro k hk
  have h := markedCharge_uniform (xs++ys) hq p (xs.length+k) (xs.length+ys.length+1)
    (by rw [List.length_append]; have := mem_range.mp hk; omega) (by have := mem_range.mp hk; omega)
  have he : (xs++ys).getD (xs.length+k) (0,2)=ys.getD k (0,2) := by
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
    rw [show xs.length+k-xs.length=k by omega]
  rw [he,List.take_append,List.take_of_length_le (by omega : xs.length≤xs.length+k),
    show xs.length+k-xs.length=k by omega,lawAfter_append] at h
  exact h


theorem markedShift_posList (p : ℕ) (ss : List Stage) (k : ℕ) :
    posList (before (k+3)) (probAtB ss) (fun i=>markedRole p (i-3))=
      (List.range k).map (fun i=>((2:ℝ)/(ss.getD i (0,2)).2,markedRole p i)) := by
  rw [before_shift]
  simp only [posList,List.map_map]
  apply List.map_congr_left
  intro i hi
  simp [Function.comp_def,probAtB,dAtB,show 3+i-3=i by omega]

theorem markedShift_count (p k : ℕ) (r : Role) :
    (before (k+3)).countP (fun i=>decide (markedRole p (i-3)=r))=
      roleSuccess (markedRole p) r k (fun _=>1) := by
  rw [before_shift,List.countP_map,List.countP_eq_length_filter]
  simp only [Function.comp_def,Nat.add_sub_cancel_left]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),List.toFinset_filter,List.toFinset_range]
  classical
  simp [roleSuccess]

theorem marked_after_exchange (p k : ℕ) (hp : 2≤p) (hpk : p<k) (hk : k<bStages.length) :
    extraCharge bStages (.marked p) k≤extraCharge bStages (.marked 2) k := by
  let t := (bStages.getD k (0,2)).1
  let d := (bStages.getD k (0,2)).2
  let g := markedCost p k t d
  have hg : g=markedCost 2 k t d := by
    funext c b j
    simp [g,markedCost,markedCount,ne_of_lt hpk,show 2≠k by omega]
  unfold extraCharge
  change bexp ((List.range k).map fun i=>((2:ℝ)/(bStages.getD i (0,2)).2,markedRole p i)) g≤_
  rw [← markedShift_posList p bStages k]
  have h := canon_le (k:=k+3) (pivot:=5) (c:=1) (b:=0) (prob:=probAtB bStages) (g:=g)
    (by decide) (by decide) (by decide) (probAtB_mem bStages bStages_den)
    (fun m s hm hm6 hms hs=>bStages_topProb m s hm hm6 hms (by omega)) (fun i=>markedRole p (i-3)) ?_ ?_ ?_ ?_ ?_
  · have hcanon : posList (before (k+3)) (probAtB bStages) (canonRole 5 1 0)=
        posList (before (k+3)) (probAtB bStages) (fun i=>markedRole 2 (i-3)) := by
      unfold posList
      apply List.map_congr_left
      intro i hi
      have hlt := (mem_before.mp hi).1
      simp [canonRole,leafSlots,markedRole]
      split_ifs <;> simp_all <;> omega
    rw [hcanon,markedShift_posList 2 bStages k,hg] at h
    rw [hg]
    exact h
  · rw [markedShift_count,roleSuccess_marked_centre]
    simp [successes,hpk]
  · rw [markedShift_count,roleSuccess_marked_leaf]
  · intro i hi hmark
    have hh : i-3=p := by simpa [markedRole] using hmark
    omega
  · intro c' b' j _ hb'
    omega
  · right
    refine ⟨?_,?_⟩
    · intro c' b' j hc' hb'
      have hc0 : c'=0 := by omega
      subst c'
      unfold g markedCost markedCount
      simp [ne_of_lt hpk,pow_succ]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      unfold NDCS.pos
      apply max_le_max _ le_rfl
      nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤2) j]
    · intro c' b' j hc' hb'
      omega

theorem markedCost_ge_base (p k t d : ℕ) (v : ℕ → ℝ) :
    pointRowCost baseRows t d (successCount k v)≤
    markedCost p k t d (roleSuccess (markedRole p) .centre k v)
      (roleSuccess (markedRole p) .leaf k v) (roleSuccess (markedRole p) .ord k v) := by
  have hc := roleSuccess_marked_centre p k v
  have hl := roleSuccess_marked_leaf p k v
  have ht := roleSuccess_total (markedRole p) k v
  rw [hl,hc,add_zero] at ht
  unfold markedCost pointRowCost baseRows rowPhi
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.cast_one,one_mul,
    Nat.cast_zero,mul_zero,sub_zero]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold NDCS.pos
  apply max_le_max _ le_rfl
  rw [hc]
  by_cases hp : p∈successes k v
  · rw [if_pos hp] at ht ⊢
    have hpk : p≠k := by
      intro h; subst p; simp [successes] at hp
    rw [←ht,add_comm,pow_succ]
    simp [markedCount,hpk]
    nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤2) (roleSuccess (markedRole p) .ord k v)]
  · rw [if_neg hp,zero_add] at ht
    rw [if_neg hp,←ht]
    simp only [markedCount,if_pos rfl]
    split_ifs <;> simp_all <;> nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤2) (roleSuccess (markedRole p) .ord k v)]

theorem baseCharge_le_marked (ss : List Stage) (hq : GoodB ss) (p k M : ℕ)
    (hk : k<ss.length) (hM : k+1≤M) :
    rowsExactOn baseRows (ss.getD k (0,2)).1 (ss.getD k (0,2)).2
      (range M) (lawAfter (ss.take k) GridCert.delta0)≤ extraCharge ss (.marked p) k := by
  let a := fun i => (2:ℝ)/(ss.getD i (0,2)).2
  have ha : ∀ i,0≤a i ∧ a i≤1 := by
    intro i
    have h := probAtB_mem ss hq (i+3)
    simpa [a,probAtB,dAtB] using h
  unfold extraCharge
  change _≤bexp ((List.range k).map fun i=>(a i,markedRole p i)) (markedCost p k _ _)
  rw [← binaryEx_roles a (markedRole p) k _ (fun _=>0)]
  rw [← countLaw_eq_stages ss k hk.le,← rowsExact_extend _ _ _ _ _ hM _ (countLaw_support a k),
    rowsExactOn_point,← binaryEx_count a k _ (fun _=>0)]
  exact binaryEx_mono a ha _ _ (fun v _=>markedCost_ge_base p k _ _ v) k _ (fun _=>Or.inl rfl)

theorem marked_after_bound (p k : ℕ) (hp : 2≤p) (hk3 : 3≤k) (hkp : k≠p) (hk : k<bStages.length) :
    extraCharge bStages (.marked p) k≤extraCharge bStages (.marked 2) k := by
  rcases lt_or_gt_of_ne hkp with hlt|hlt
  · rw [markedCharge_before bStages p k (k+1) hk hlt (by omega)]
    exact baseCharge_le_marked bStages bStages_den 2 k (k+1) hk (by omega)
  · exact marked_after_exchange p k hp hlt hk

end NDCSGeneral
