import NDCSGeneral.MarkedBounds
import NDCSGeneral.LargeCentre11
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid BinaryRuleCheck
open NDCS.ListProg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] bStages LargeCentre11.gStages

theorem ord_role_success (k : ℕ) (v : ℕ → ℝ) :
    roleSuccess (fun _=>Role.ord) .centre k v=0 ∧
    roleSuccess (fun _=>Role.ord) .leaf k v=0 ∧
    roleSuccess (fun _=>Role.ord) .ord k v=successCount k v := by
  simp [roleSuccess,successCount]

theorem bexp_ord_stages (ss : List Stage) (f : Cost3) (M : ℕ) (hM : ss.length+1≤M) :
    bexp (ss.map fun s=>((2:ℝ)/s.2,Role.ord)) f =
      ∑ j∈range M,lawAfter ss GridCert.delta0 j*f 0 0 j := by
  let a := fun i=>(2:ℝ)/(ss.getD i (0,2)).2
  have he : ss.map (fun s=>((2:ℝ)/s.2,Role.ord))=
      (List.range ss.length).map (fun i=>(a i,Role.ord)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_map,List.getElem_range]
      have h : i<ss.length := by simpa using hi
      simp [a,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  rw [he,← binaryEx_roles a (fun _=>Role.ord) ss.length f (fun _=>0)]
  have hfun : (fun v=>f (roleSuccess (fun _=>Role.ord) .centre ss.length v)
      (roleSuccess (fun _=>Role.ord) .leaf ss.length v)
      (roleSuccess (fun _=>Role.ord) .ord ss.length v)) =
    fun v=>f 0 0 (successCount ss.length v) := by
    funext v
    obtain ⟨h1,h2,h3⟩ := ord_role_success ss.length v
    rw [h1,h2,h3]
  rw [hfun,binaryEx_count]
  have hLaw := countLaw_eq_stages ss ss.length le_rfl
  rw [List.take_length] at hLaw
  rw [← hLaw]
  apply sum_subset (range_mono hM)
  intro j hj hn
  rw [countLaw_support a ss.length j (by simpa using hn)]
  ring

theorem bStages_cons3 :
    bStages=(2,8)::(2,12)::(8,14)::LargeCentre11.gStages.tail.tail := by
  rw [bStages_eq_gStages,LargeCentreGe13.stage_relation]
  have h := LargeCentre11.stage_relation
  rw [Centre7No5.stages_cons] at h
  exact congrArg (fun l=> (2,8)::(2,12)::l) (List.cons.inj h).2

theorem marked_prefix_list (k : ℕ) (hk : k+3≤bStages.length) :
    (List.range (k+3)).map (fun i=>((2:ℝ)/(bStages.getD i (0,2)).2,markedRole 2 i)) =
    (1/4,Role.ord)::(1/6,Role.ord)::(1/7,Role.centre)::
      ((LargeCentre11.gStages.tail.tail.take k).map fun s=>((2:ℝ)/s.2,Role.ord)) := by
  rw [bStages_cons3]
  have hlen : k≤LargeCentre11.gStages.tail.tail.length := by
    rw [bStages_cons3] at hk
    simp only [List.length_cons] at hk
    omega
  rw [show k+3=(k+2)+1 by omega,List.range_succ_eq_map,List.map_cons,List.map_map]
  rw [show k+2=(k+1)+1 by omega,List.range_succ_eq_map,List.map_cons,List.map_map]
  rw [show k+1=k+1 by rfl,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [List.cons.injEq]
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [markedRole,List.getD]
  · norm_num [markedRole,List.getD]
  · norm_num [markedRole,List.getD]
  · apply List.ext_getElem
    · simp only [List.length_map,List.length_range,List.length_take,min_eq_left hlen]
    · intro j hj hj'
      simp only [List.getElem_map,List.getElem_range,Function.comp_def]
      have hjk : j<k := by simpa using hj
      have hlt : j<LargeCentre11.gStages.tail.tail.length := hjk.trans_le hlen
      rw [List.getElem_take]
      simp [markedRole,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt]


theorem marked_grid_stage (k M : ℕ) (hk : k+3<bStages.length) (hM : k+3≤M) :
    extraCharge bStages (.marked 2) (k+3)=
      rowsExactOn LargeCentre11.gridRows (LargeCentre11.gStages.getD (k+2) (0,2)).1
        (LargeCentre11.gStages.getD (k+2) (0,2)).2 (range M)
        (lawAfter (LargeCentre11.gStages.take (k+2)) GridCert.delta0)/7 := by
  let ks := LargeCentre11.gStages.tail.tail.take k
  let ts := (2,8)::(2,12)::ks
  let t := (bStages.getD (k+3) (0,2)).1
  let d := (bStages.getD (k+3) (0,2)).2
  have hts : LargeCentre11.gStages.take (k+2)=ts := by
    rw [LargeCentre11.gStage_cons]
    simp [ts,ks,List.take_cons]
  have hlt : k≤LargeCentre11.gStages.tail.tail.length := by
    rw [bStages_cons3] at hk
    simp only [List.length_cons] at hk
    omega
  have hlen : ts.length=k+2 := by simp only [ts,ks,List.length_cons,List.length_take,min_eq_left hlt]
  have hstage : bStages.getD (k+3) (0,2)=LargeCentre11.gStages.getD (k+2) (0,2) := by
    rw [bStages_cons3,LargeCentre11.gStage_cons]
    simp [List.getD]
  rw [← hstage,hts]
  unfold extraCharge
  change bexp ((List.range (k+3)).map (fun i=>((2:ℝ)/(bStages.getD i (0,2)).2,markedRole 2 i))) (markedCost 2 (k+3) t d)=_
  rw [marked_prefix_list k (by omega)]
  let l := ks.map fun s=>((2:ℝ)/s.2,Role.ord)
  change bexp ((1/4,Role.ord)::(1/6,Role.ord)::(1/7,Role.centre)::l) _=_
  rw [bexp_perm (show ((1/4,Role.ord)::(1/6,Role.ord)::(1/7,Role.centre)::l).Perm
    ((1/7,Role.centre)::(1/4,Role.ord)::(1/6,Role.ord)::l) from
      (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))]
  rw [bexp_cons]
  have hlist : (1/4,Role.ord)::(1/6,Role.ord)::l=ts.map fun s=>((2:ℝ)/s.2,Role.ord) := by
    norm_num [ts,l]
  rw [hlist,bexp_ord_stages _ _ M (by omega),bexp_ord_stages _ _ M (by omega)]
  unfold markedCost markedCount Role.shift
  simp only [show 2≠k+3 by omega,if_false,if_pos rfl,show (0+1:ℕ)≠0 by decide,
    Prod.fst,Prod.snd]
  unfold rowsExactOn LargeCentre11.gridRows rowPhi
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_zero,mul_zero,sub_zero,one_mul]
  norm_num [t,d]
  rw [mul_sum,mul_sum,← sum_add_distrib]
  symm
  rw [mul_sum,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro x hx
  rw [show (2:ℝ)*(5*2^x)=10*2^x by ring]
  ring

end NDCSGeneral
