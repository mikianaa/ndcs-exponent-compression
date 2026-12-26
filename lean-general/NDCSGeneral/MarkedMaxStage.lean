import NDCSGeneral.MarkedBounds
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid BinaryRuleCheck ShortUniform
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] bStages run

/-- Rounded maximum stage price after skipping a stated number of initial stages. -/
def maxStagePrice : List Stage → List ℕ → ℕ → ℕ
  | [],_,_=>0
  | (t,d)::ss,u,skip=>
    max (if skip=0 then rowsCost u t d uniformRuleRows 0 else 0)
      (maxStagePrice ss (strictList (step u 1 1 d 1)) (skip-1))

theorem maxStagePrice_sound :
    ∀ (ss : List Stage) (u : List ℕ) (skip : ℕ) (v : ℕ → ℝ),
      (∀ s∈ss,2≤s.2) → (∀ i<u.length,v i≤u.getD i 0) →
      ∀ k,skip≤k → k<ss.length →
      rowsExactOn uniformRuleRows (ss.getD k (0,2)).1 (ss.getD k (0,2)).2
        (range u.length) (lawAfter (ss.take k) v)≤maxStagePrice ss u skip
  | [],_,_,_,_,_,k,_,hk=>by simp at hk
  | (t,d)::ss,u,skip,v,hd,hv,0,hskip,_=>by
      have hzero : skip=0 := by omega
      subst skip
      have hd0 : 0<d := by have := hd (t,d) List.mem_cons_self; omega
      have hh := rowsCost_sound u v hv t d hd0 uniformRuleRows 0
      simp only [Nat.cast_zero,zero_add] at hh
      simpa [maxStagePrice] using hh.trans (Nat.cast_le.mpr (le_max_left _ _))
  | (t,d)::ss,u,skip,v,hd,hv,k+1,hskip,hk=>by
      have hd0 := hd (t,d) List.mem_cons_self
      let u' := strictList (step u 1 1 d 1)
      have hlen : u'.length=u.length := by simp [u',strictList_eq,step_length]
      have hv' : ∀ i<u'.length, conv (binPt ((2:ℝ)/d)) v i≤u'.getD i 0 := by
        intro i hi
        rw [hlen] at hi
        have h := step_one_dominates 1 1 d (by simpa using (show 0<d by omega)) (by simpa using hd0) u v hv i hi
        simpa [u',strictList_eq] using h
      have h := maxStagePrice_sound ss u' (skip-1) (conv (binPt ((2:ℝ)/d)) v)
        (fun s hs=>hd s (List.mem_cons_of_mem _ hs)) hv' k (by omega) (by simp at hk; omega)
      rw [hlen] at h
      exact h.trans (by rw [maxStagePrice]; exact Nat.cast_le.mpr (le_max_right _ _))

theorem maxStagePrice_pref1 :
    maxStagePrice pref1 (initial (10^40) 48) 2≤(297:ℕ)*10^37 := by decide +kernel

theorem marked_insertion_prefix_bound (k : ℕ) (hk2 : 2≤k) (hk : k<pref1.length) :
    extraCharge bStages (.marked k) k<(298:ℝ)/1000 := by
  have hkb : k<bStages.length := by rw [split1,List.length_append]; omega
  have hbound := markedCharge_uniform bStages bStages_den k k (max 48 (k+1)) hkb (le_max_right _ _)
  have hcut : bStages.take k=pref1.take k := by rw [split1,List.take_append_of_le_length (by omega)]
  have hstage : bStages.getD k (0,2)=pref1.getD k (0,2) := by
    rw [split1,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hk]
  let v := lawAfter (pref1.take k) delta0
  have hds : ∀ s∈pref1,2≤s.2 := fun s hs=>bStages_den s (split1 ▸ List.mem_append_left suff1 hs)
  have hv : ∀ j,0≤v j := lawAfter_nonneg _ _ (fun s hs=>hds s (List.mem_of_mem_take hs))
    (fun j=>by unfold delta0; split_ifs <;> norm_num)
  have hzero : ∀ j,k<j→v j=0 := by
    intro j hj
    have hh : (pref1.take k).length=k := by rw [List.length_take,min_eq_left hk.le]
    exact lawAfter_support _ _ 0 (fun j hj=>by simp [delta0,ne_of_gt hj]) j (by simpa [hh] using hj)
  have hM : moment 3 k v≤26000000 := by
    unfold v
    rw [←hcut,← countLaw_eq_stages bStages k hkb.le]
    unfold moment
    simp only [pow_mul,show (2:ℝ)^3=8 by norm_num]
    exact rulePrefixMoment k hkb.le
  have hinit : ∀ j<(initial (10^40) 48).length,(10^40:ℝ)*delta0 j≤(initial (10^40) 48).getD j 0 := by
    intro j hj
    cases j with
    | zero=>norm_num [initial,delta0]
    | succ j=>simp only [delta0,if_neg (Nat.succ_ne_zero j),mul_zero]; positivity
  have h := maxStagePrice_sound pref1 (initial (10^40) 48) 2 (fun j=>(10^40:ℝ)*delta0 j) hds hinit k hk2 hk
  rw [initial_length _ _ (by decide),lawAfter_smul,rowsExactOn_smul] at h
  change (10^40:ℝ)*rowsExactOn uniformRuleRows (pref1.getD k (0,2)).1 (pref1.getD k (0,2)).2 (range 48) v≤_ at h
  have hmax := maxStagePrice_pref1
  have hmaxR : (maxStagePrice pref1 (initial (10^40) 48) 2:ℝ)≤((297:ℕ)*10^37:ℕ) := by exact_mod_cast hmax
  rw [hstage,hcut] at hbound
  have hex : range (max 48 (k+1))=range 48∪Ico 48 (max 48 (k+1)) := by
    ext j
    simp only [mem_range,mem_union,mem_Ico]
    omega
  have hdis : Disjoint (range 48) (Ico 48 (max 48 (k+1))) := by
    rw [disjoint_left]
    intro j hj hj'
    exact (not_le_of_gt (mem_range.mp hj)) (mem_Ico.mp hj').1
  have hd : 2≤(pref1.getD k (0,2)).2 := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
    exact hds _ (List.getElem_mem hk)
  have ht := rows_omitted_le 48 (max 48 (k+1)) k (pref1.getD k (0,2)).1 (pref1.getD k (0,2)).2 hd v hv hzero uniformRuleRows
  rw [show rowLinearMass uniformRuleRows=4 by decide] at ht
  rw [hex,rowsExactOn_union _ _ _ _ _ hdis] at hbound
  change _≤rowsExactOn uniformRuleRows (pref1.getD k (0,2)).1 (pref1.getD k (0,2)).2 (range 48) v +
    rowsExactOn uniformRuleRows (pref1.getD k (0,2)).1 (pref1.getD k (0,2)).2 (Ico 48 (max 48 (k+1))) v at hbound
  simp only [List.getD_eq_getElem?_getD] at hbound h ht
  have hmaxR' : (maxStagePrice pref1 (initial 10000000000000000000000000000000000000000 48) 2:ℝ)≤2970000000000000000000000000000000000000 := by exact_mod_cast hmax
  norm_num at h ht ⊢
  linarith

end NDCSGeneral
