import NDCSGeneral.Mixed7Count
import NDCSGeneral.MarkedGrid
import NDCSGeneral.Mixed7GridDefs
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
open NDCS.ListProg
set_option maxHeartbeats 0

noncomputable def mixed7Cost (k t d : ℕ) (bare : Bool) : Cost3 :=
  fun c _ j=>pos (2*(markedCount 1 k c j-
    (if k=1 then 3 else if c≠0 ∧ bare=false then 3 else 0))-t)/d

noncomputable def mixed7Charge (ss : List Stage) (bare : Bool) (k : ℕ) : ℝ :=
  bexp ((List.range k).map fun i=>((2:ℝ)/(ss.getD i (0,2)).2,markedRole 1 i))
    (mixed7Cost k (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 bare)

/-- A star contribution with its singleton removed, and an optional missing
    bare pair. All the charge is computed by the independent role law. -/
theorem tripled_mixed7_ex (a : ℕ→ℝ) (ha : ∀ i,0≤a i ∧ a i≤1)
    {ι : Type*} (B E : Finset ι) (need : ι→ℕ→Bool) (k t d : ℕ)
    (hB : Set.InjOn (previousKey need k) B)
    (hE : Set.InjOn (previousKey need k) E)
    (hstar : ∀ l∈E,1∈insert k (previousKey need k l))
    (hno : ∀ l∈E,k=1→previousKey need k l≠∅)
    (bare : Bool) (hbare : bare=false→∀ l∈E,previousKey need k l≠{1}) :
    Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k
      (fun v=>pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        3*(∑ l∈E,alignInd (binaryDepth need) l k v))-t)) (fun _=>0)/(d:ℝ) ≤
      bexp ((List.range k).map fun i=>(a i,markedRole 1 i)) (mixed7Cost k t d bare) := by
  let f := fun v=>pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        3*(∑ l∈E,alignInd (binaryDepth need) l k v))-t)
  let g := fun v=>pos (2*(markedCount 1 k (roleSuccess (markedRole 1) .centre k v)
    (roleSuccess (markedRole 1) .ord k v)-
    (if k=1 then 3 else if roleSuccess (markedRole 1) .centre k v≠0 ∧ bare=false then 3 else 0))-t)
  have he : Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k f (fun _=>0)≤
      Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k g (fun _=>0) := by
    apply binaryEx_mono a ha f g _ k _ (fun _=>Or.inl rfl)
    intro v hv
    unfold f g pos
    apply max_le_max _ le_rfl
    have h := aligned_star_missing_le B E need 1 k v hv hB hE hstar hno bare hbare
    have hh : (roleSuccess (markedRole 1) .centre k v≠0)↔1∈successes k v := by
      rw [roleSuccess_marked_centre]
      by_cases he : 1∈successes k v <;> simp [he]
    simp only [hh]
    linarith
  have hh := div_le_div_of_nonneg_right he (Nat.cast_nonneg d)
  refine hh.trans_eq ?_
  rw [div_eq_mul_inv,mul_comm,←binaryEx_smul]
  change Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k
      (fun v=>(d:ℝ)⁻¹*g v) (fun _=>0)=_
  have he' : (fun v=>(d:ℝ)⁻¹*g v)=fun v=>mixed7Cost k t d bare
    (roleSuccess (markedRole 1) .centre k v) (roleSuccess (markedRole 1) .leaf k v)
      (roleSuccess (markedRole 1) .ord k v) := by
    funext v; unfold g mixed7Cost; ring
  rw [he',binaryEx_roles]

theorem mixed7_full_charge_le (a : ℕ→ℝ) (ha : ∀ i,0≤a i ∧ a i≤1)
    {ι : Type*} (B E : Finset ι) (need : ι→ℕ→Bool) (k t d : ℕ)
    (hB : Set.InjOn (previousKey need k) B)
    (hE : Set.InjOn (previousKey need k) E)
    (hstar : ∀ l∈E,1∈insert k (previousKey need k l)) :
    Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k
      (fun v=>pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        3*(∑ l∈E,alignInd (binaryDepth need) l k v))-t)) (fun _=>0)/(d:ℝ) ≤
      bexp ((List.range k).map fun i=>(a i,markedRole 1 i)) (mixed7Cost k t d true)+
        (if k=1 then 6/(d:ℝ) else 0) := by
  have h := tripled_star_ex a ha B E need 1 k t d hB hE hstar
  apply h.trans
  by_cases hk : k=1
  · subst k
    norm_num [bexp,markedCost,mixed7Cost,markedCount,markedRole,Role.shift]
    have h1 : pos (8-(t:ℝ))≤pos (2-(t:ℝ))+6 := by
      convert pos_add_le_pos_add ((2:ℝ)-t) 6 (by norm_num) using 1 <;> ring
    have h2 : pos (16-(t:ℝ))≤pos (10-(t:ℝ))+6 := by
      convert pos_add_le_pos_add ((10:ℝ)-t) 6 (by norm_num) using 1 <;> ring
    have h3 : 0≤a 0 := (ha 0).1
    have h4 : 0≤1-a 0 := by linarith [(ha 0).2]
    have h5 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg d)) h4
    have h6 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (Nat.cast_nonneg d)) h3
    simp only [add_div,mul_add,sub_mul,one_mul] at h5 h6 ⊢
    linarith only [h5,h6]
  · have he : markedCost 1 k t d=mixed7Cost k t d true := by
      funext c b j; simp [markedCost,mixed7Cost,hk]
    rw [he]
    simp [hk]

/-- At later stages, the role for seven is independent of the remaining
    prefix. Its success probability is exactly 1/6. -/
theorem mixed7_grid_stage (zs : List Stage) (k M : ℕ) (hk : k<zs.length)
    (hM : k+2≤M) (bare : Bool) :
    mixed7Charge ((2,8)::(2,12)::zs) bare (k+2)=
      rowsExactOn (if bare then mixed7FullRows else mixed7BaseRows)
        (zs.getD k (0,2)).1 (zs.getD k (0,2)).2 (range M)
        (lawAfter ((2,8)::zs.take k) GridCert.delta0)/6 := by
  let ts := (2,8)::zs.take k
  let t := (zs.getD k (0,2)).1
  let d := (zs.getD k (0,2)).2
  have hl : ts.length=k+1 := by simp [ts,List.length_take,min_eq_left hk.le]
  unfold mixed7Charge
  change bexp ((List.range (k+2)).map fun i=>((2:ℝ)/(((2,8)::(2,12)::zs : List Stage).getD i (0,2)).2,markedRole 1 i))
    (mixed7Cost (k+2) t d bare)=_
  have he : (List.range (k+2)).map (fun i=>((2:ℝ)/(((2,8)::(2,12)::zs : List Stage).getD i (0,2)).2,markedRole 1 i))=
      (1/4,Role.ord)::(1/6,Role.centre)::((zs.take k).map fun s=>((2:ℝ)/s.2,Role.ord)) := by
    rw [show k+2=(k+1)+1 by omega,List.range_succ_eq_map,List.map_cons,List.map_map]
    rw [show k+1=k+1 by rfl,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [List.cons.injEq]
    refine ⟨?_,?_,?_⟩
    · norm_num [markedRole,List.getD]
    · norm_num [markedRole,List.getD]
    · apply List.ext_getElem
      · simp [List.length_take,min_eq_left hk.le]
      · intro j hj hj'
        simp only [List.getElem_map,List.getElem_range,Function.comp_def]
        have hjk : j<k := by simpa using hj
        have hlt : j<zs.length := hjk.trans hk
        rw [List.getElem_take]
        simp [markedRole,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt]
  rw [he]
  let l := (zs.take k).map fun s=>((2:ℝ)/s.2,Role.ord)
  change bexp ((1/4,Role.ord)::(1/6,Role.centre)::l) _=_
  rw [bexp_perm (List.Perm.swap _ _ _),bexp_cons]
  have hlist : (1/4,Role.ord)::l=ts.map fun s=>((2:ℝ)/s.2,Role.ord) := by norm_num [ts,l]
  rw [hlist,bexp_ord_stages _ _ M (by omega),bexp_ord_stages _ _ M (by omega)]
  unfold mixed7Cost markedCount Role.shift
  simp only [show 1≠k+2 by omega,show k+2≠1 by omega,if_false,if_pos rfl,show (0+1:ℕ)≠0 by decide,Prod.fst,Prod.snd]
  cases bare <;> unfold rowsExactOn mixed7FullRows mixed7BaseRows rowPhi <;>
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_zero,mul_zero,sub_zero,one_mul,Bool.false_eq_true,if_false,if_true,ne_eq,
      not_false_eq_true,and_self,and_true,false_and] <;>
    norm_num [t,d] <;>
    rw [mul_sum,mul_sum,←sum_add_distrib] <;>
    symm <;> rw [mul_sum,←sum_add_distrib,sum_div] <;>
    apply sum_congr rfl <;> intro j hj <;> dsimp [ts] <;> ring

theorem mixed7_early (zs : List Stage) (bare : Bool) :
    mixed7Charge ((2,8)::(2,12)::zs) bare 0=0 ∧
    mixed7Charge ((2,8)::(2,12)::zs) bare 1=1/6 := by
  constructor <;> norm_num [mixed7Charge,bexp,mixed7Cost,markedCount,markedRole,Role.shift,NDCS.pos,List.getD]

end NDCSGeneral
