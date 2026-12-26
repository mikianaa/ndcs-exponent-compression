/- Kernel-checkable block cost certificate. Round binomial masses and
   convolution upwards, then charge all block stages at the final law. -/
import NDCSGeneral.BlockChain
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
open NDCS.ListProg

def blockStep (W L : ℕ) (b : TailBlock) (u : List ℕ) : List ℕ :=
  convUpper W L (binMassUpper b.lo b.count W L) u

def blockRun (rows : List Row) (W L : ℕ) :
    List TailBlock → List ℕ → ℕ → List ℕ × ℕ
  | [],u,acc => (u,acc)
  | b::bs,u,acc =>
    forceList (blockStep W L b u) fun u' =>
    force (acc+b.count*rowsCost u' b.lo b.lo rows 0) fun acc' =>
    blockRun rows W L bs u' acc'

theorem blockStep_length (W L : ℕ) (b : TailBlock) (u : List ℕ) :
    (blockStep W L b u).length=L := by simp [blockStep,convUpper]

theorem blockStep_sound (W L : ℕ) (hW : 0<W) (b : TailBlock) (hlo : 2<b.lo)
    (u : List ℕ) (v : ℕ → ℝ) (hv : ∀ j,0≤v j)
    (hu : ∀ j<L,(W:ℝ)*v j≤u.getD j 0) (j : ℕ) (hj : j<L) :
    (W:ℝ)*lawAfter (List.replicate b.count (b.lo,b.lo)) v j≤(blockStep W L b u).getD j 0 := by
  rw [lawAfter_replicate_eq]
  apply convUpper_sound W L hW _ _ _ _ _ hv _ hu j hj
  · intro k
    have hl : (2:ℝ)≤b.lo := by exact_mod_cast hlo.le
    apply binLaw_nonneg
    · positivity
    · exact (div_le_one (by linarith : (0:ℝ)<b.lo)).2 hl
  · exact binMassUpper_sound b.lo b.count W L hlo

theorem blockRun_append (rows : List Row) (W L : ℕ) :
    ∀ (xs ys : List TailBlock) (u : List ℕ) (acc : ℕ),
      blockRun rows W L (xs++ys) u acc=
      blockRun rows W L ys (blockRun rows W L xs u acc).1 (blockRun rows W L xs u acc).2
  | [],_,_,_ => rfl
  | b::bs,ys,u,acc => by
    simp only [List.cons_append,blockRun,forceList_eq,force_eq,blockRun_append rows W L bs ys]

theorem block_count_length (bs : List TailBlock) : (blockStages bs).length=(bs.map TailBlock.count).sum := by
  induction bs with
  | nil => simp [blockStages]
  | cons b bs ih =>
    simp [blockStages,List.flatMap_cons,List.length_append,ih]

theorem blockRun_sound (rows : List Row) (W L M : ℕ) (hW : 0<W) (B : ℝ)
    (hB : 0≤B) : ∀ (bs : List TailBlock) (n : ℕ) (u : List ℕ) (acc : ℕ) (v : ℕ → ℝ),
      (∀ b∈bs,2<b.lo) →
      n+(blockStages bs).length+1≤M → L≤M →
      u.length=L → (∀ j,0≤v j) → (∀ j,n<j→v j=0) →
      (∀ j<L,(W:ℝ)*v j≤u.getD j 0) →
      moment 3 (n+(blockStages bs).length) (lawAfter (blockStages bs) v)≤B →
      (acc:ℝ)/(W:ℝ)+exactRun rows M (blockStages bs) v≤
      ((blockRun rows W L bs u acc).2:ℝ)/W+
        ((blockStages bs).length:ℝ)*(rowLinearMass rows:ℝ)*B/(4:ℝ)^L
  | [],_,_,_,_,_,_,_,_,_,_,_,_ => by simp [blockStages,blockRun,exactRun]
  | b::bs,n,u,acc,v,hlo,hM,hLM,hlen,hv,hs,hu,hm => by
    have hb := hlo b List.mem_cons_self
    have hbs : ∀ b'∈bs,2<b'.lo := fun b' h => hlo b' (List.mem_cons_of_mem _ h)
    let xs := List.replicate b.count (b.lo,b.lo)
    let v' := lawAfter xs v
    let u' := blockStep W L b u
    let acc' := acc+b.count*rowsCost u' b.lo b.lo rows 0
    have hlen' : u'.length=L := blockStep_length _ _ _ _
    have hx : ∀ s∈xs,2≤s.2 := by
      intro s h
      have h' := List.eq_of_mem_replicate h
      rw [h']; omega
    have hv' : ∀ j,0≤v' j := lawAfter_nonneg _ _ hx hv
    have hxs : xs.length=b.count := by simp [xs]
    have hs' : ∀ j,n+b.count<j→v' j=0 := by
      intro j hj
      apply lawAfter_support _ _ n hs
      simpa [hxs] using hj
    have hu' : ∀ j<L,(W:ℝ)*v' j≤u'.getD j 0 :=
      blockStep_sound W L hW b hb u v hv hu
    have hST : blockStages (b::bs)=xs++blockStages bs := rfl
    have hM' : n+b.count+(blockStages bs).length+1≤M := by rw [hST,List.length_append,hxs] at hM; omega
    have hm' : moment 3 (n+b.count+(blockStages bs).length) (lawAfter (blockStages bs) v')≤B := by
      rw [hST,List.length_append,hxs,lawAfter_append] at hm
      simpa only [v',Nat.add_assoc] using hm
    have ih := blockRun_sound rows W L M hW B hB bs (n+b.count) u' acc' v' hbs hM' hLM hlen' hv' hs' hu' hm'
    have hden : ∀ s∈blockStages bs,2≤s.2 := by
      intro s h
      unfold blockStages at h
      obtain ⟨b',hb',hm⟩ := List.mem_flatMap.mp h
      have he := List.eq_of_mem_replicate hm
      rw [he]; exact (hbs b' hb').le
    have hm0 : moment 3 (n+b.count) v'≤B :=
      (current_moment_le_final 3 _ (blockStages bs) v' hv' hs').trans hm'
    have hrepeat := exactRun_repeat_bound rows b.lo n b.count M hb.le (by omega) v hv hs
    have hrows := rowsCost_sound u' (fun j => (W:ℝ)*v' j)
      (by intro j hj; rw [hlen'] at hj; exact hu' j hj) b.lo b.lo (by omega) rows 0
    rw [hlen',rowsExactOn_smul] at hrows
    simp only [Nat.cast_zero,zero_add] at hrows
    have hWr : (0:ℝ)<W := by exact_mod_cast hW
    have hcost : rowsExactOn rows b.lo b.lo (range L) v'≤(rowsCost u' b.lo b.lo rows 0:ℝ)/W :=
      (le_div_iff₀ hWr).2 (by linarith)
    have hfull : expLaw (n+b.count) v' (pointRowCost rows b.lo b.lo)≤
        (rowsCost u' b.lo b.lo rows 0:ℝ)/W+(rowLinearMass rows:ℝ)*B/(4:ℝ)^L := by
      rw [expLaw_extend _ M (by omega) _ hs',← rowsExactOn_point]
      have hset : range L ∪ Ico L M=range M := by
        ext j; simp only [mem_range,mem_union,mem_Ico]; omega
      have hdisj : Disjoint (range L) (Ico L M) := disjoint_left.mpr
        (fun j hj hk => by have := mem_range.mp hj; have := (mem_Ico.mp hk).1; omega)
      rw [← hset,rowsExactOn_union _ _ _ _ _ hdisj]
      have h := rows_omitted_le L M (n+b.count) b.lo b.lo hb.le v' hv' hs' rows
      have h' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm0 (Nat.cast_nonneg (rowLinearMass rows))) (by positivity : (0:ℝ)≤4^L)
      linarith
    have hh := hrepeat.trans (mul_le_mul_of_nonneg_left hfull (Nat.cast_nonneg _))
    rw [hST,exactRun_append,List.length_append,hxs]
    simp only [blockRun,forceList_eq,force_eq]
    change (acc:ℝ)/W+(exactRun rows M xs v+exactRun rows M (blockStages bs) v')≤
      ((blockRun rows W L bs u' acc').2:ℝ)/W+
        ((b.count+(blockStages bs).length:ℕ):ℝ)*(rowLinearMass rows:ℝ)*B/(4:ℝ)^L
    have hacc : (acc':ℝ)/W=(acc:ℝ)/W+(b.count:ℝ)*rowsCost u' b.lo b.lo rows 0/W := by
      dsimp [acc']; push_cast; ring
    rw [hacc] at ih
    change exactRun rows M xs v≤_ at hh
    push_cast
    calc _ ≤ (acc:ℝ)/W+(b.count*((rowsCost u' b.lo b.lo rows 0:ℝ)/W+
              (rowLinearMass rows:ℝ)*B/(4:ℝ)^L)+exactRun rows M (blockStages bs) v') := by
                exact add_le_add le_rfl (add_le_add hh le_rfl)
      _ = ((acc:ℝ)/W+(b.count:ℝ)*rowsCost u' b.lo b.lo rows 0/W+
              exactRun rows M (blockStages bs) v')+
              (b.count:ℝ)*((rowLinearMass rows:ℝ)*B/(4:ℝ)^L) := by ring
      _ ≤ ((blockRun rows W L bs u' acc').2:ℝ)/W+
              ((blockStages bs).length:ℝ)*(rowLinearMass rows:ℝ)*B/(4:ℝ)^L+
              (b.count:ℝ)*((rowLinearMass rows:ℝ)*B/(4:ℝ)^L) := add_le_add ih le_rfl
      _ = _ := by ring

theorem blockRun_mass (rows : List Row) (W L : ℕ) (hW : 0<W) :
    ∀ (bs : List TailBlock) (u : List ℕ) (acc : ℕ) (v : ℕ → ℝ),
      (∀ b∈bs,2<b.lo) → (∀ j,0≤v j) → (∀ j<L,(W:ℝ)*v j≤u.getD j 0) →
      ∀ j<L,(W:ℝ)*lawAfter (blockStages bs) v j≤(blockRun rows W L bs u acc).1.getD j 0
  | [],_,_,_,_,_,hu,j,hj => hu j hj
  | b::bs,u,acc,v,hlo,hv,hu,j,hj => by
    have hb := hlo b List.mem_cons_self
    have hbs : ∀ b'∈bs,2<b'.lo := fun b' h => hlo b' (List.mem_cons_of_mem _ h)
    let xs := List.replicate b.count (b.lo,b.lo)
    let v' := lawAfter xs v
    let u' := blockStep W L b u
    have hx : ∀ s∈xs,2≤s.2 := by
      intro s h; have he := List.eq_of_mem_replicate h; rw [he]; omega
    have hv' := lawAfter_nonneg _ _ hx hv
    have hu' : ∀ j<L,(W:ℝ)*v' j≤u'.getD j 0 := blockStep_sound W L hW b hb u v hv hu
    have ih := blockRun_mass rows W L hW bs u' (acc+b.count*rowsCost u' b.lo b.lo rows 0) v' hbs hv' hu' j hj
    change (W:ℝ)*lawAfter (xs++blockStages bs) v j≤_
    rw [lawAfter_append]
    simpa [blockRun,forceList_eq,force_eq,u',v'] using ih

end NDCSGeneral
