import NDCS.ListMixed7Schedule

namespace NDCS.ListInst
open Finset GridCase GridBridge CaseInst Slice SatInst GridSat
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem prod_ge_success (S : Finset ℕ) (v : ℕ→ℝ) (hv : ∀ i∈S,1≤v i) :
    (2:ℝ)^(∑ i∈S,if 2≤v i then 1 else 0)≤∏ i∈S,v i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi,pow_add]
    have hvS : ∀ j∈S,1≤v j := fun j hj=>hv j (mem_insert_of_mem hj)
    have hvi := hv i (mem_insert_self _ _)
    have hpow : (2:ℝ)^(if 2≤v i then 1 else 0 : ℕ)≤v i := by
      split_ifs with he
      · simpa using he
      · simpa using hvi
    exact mul_le_mul hpow (ih hvS) (by positivity) (by linarith)

theorem cntS_add (Q : ℕ→Bool) (k : ℕ) (v : ℕ→ℝ) :
    cntS Q (fun _=>2) true k v+cntS Q (fun _=>2) false k v=
      ∑ i∈range k,if 2≤v i then 1 else 0 := by
  unfold cntS
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases Q i <;> by_cases h : 2≤v i <;> simp [h]

theorem cntS_outside (Q : ℕ→Bool) (c k : ℕ) (hc : c<k) (v : ℕ→ℝ) (hvc : v c=1) :
    cntS Q (fun _=>2) false k v=
      ∑ i∈((range k).erase c).filter (fun i=>Q i=false),if 2≤v i then 1 else 0 := by
  classical
  unfold cntS
  rw [← sum_erase_add _ _ (mem_range.2 hc)]
  have hzero : (if Q c=false ∧ (2:ℝ)≤v c then 1 else 0 : ℕ)=0 := by simp [hvc]
  rw [hzero,add_zero,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hq : Q i=false <;> by_cases h : 2≤v i <;> simp [hq,h]

theorem satSeven_point (P t c k : ℕ) (hc : c<k) (hp : 1≤P) (ht : t≤P)
    (Q : ℕ→Bool) (w : Finset ℕ→ℕ)
    (hw : ∀ S⊆range k,w S≤1+3*(if c∈S then 1 else 0))
    (habs : Q k=false→∀ S,c∈S→S⊆insert c (((range k).erase c).filter (fun i=>Q i=false))→w S=0)
    (v : ℕ→ℝ) (hv : ∀ i<k,1≤v i) (hvc : v c=1∨v c=2) :
    phi P t (listPoly w (range k) v) ≤
      phi P t (capSevenEnv c k 0 v)-(v c-1)*
        (if Q k then 0 else cmin t 4
          (cntS Q (fun _=>2) true k (Function.update v c 1))
          (cntS Q (fun _=>2) false k (Function.update v c 1))/(2*(P:ℝ)-t)) := by
  classical
  have ho := tripled_envelope_ordinary w c k hc hw v hv
  rcases hvc with h1|h2
  · simp only [h1,sub_self,zero_mul,sub_zero,capSevenEnv]
    exact phi_mono _ _ (den_pos _ _ hp ht) (by simpa [h1] using ho)
  · cases hQ : Q k
    · let U := ((range k).erase c).filter (fun i=>Q i=false)
      let v' := Function.update v c 1
      have hU : U⊆range k := (filter_subset _ _).trans (erase_subset _ _)
      have hcU : c∉U := fun hi=>notMem_erase c (range k) (mem_filter.1 hi).1
      have hv' : ∀ i∈range k,1≤v' i := by
        intro i hi; by_cases hh : i=c
        · subst i; simp [v']
        · simpa [v',Function.update_of_ne hh] using hv i (mem_range.1 hi)
      have hvc' : v' c=1 := Function.update_self ..
      have hprod : ∏ i∈range k,v' i=∏ i∈(range k).erase c,v i := by
        rw [← mul_prod_erase (range k) v' (mem_range.2 hc),hvc',one_mul]
        apply prod_congr rfl
        intro i hi; exact Function.update_of_ne (ne_of_mem_erase hi) _ _
      have hprdU : ∏ i∈U,v' i=∏ i∈U,v i := by
        apply prod_congr rfl;intro i hi;exact Function.update_of_ne (fun h : i=c=>hcU (h ▸ hi)) _ _
      have hf := prod_ge_success (range k) v' hv'
      rw [← cntS_add Q k v',hprod] at hf
      have hd := prod_ge_success U v' (fun i hi=>hv' i (hU hi))
      rw [← cntS_outside Q c k hc v' hvc',hprdU] at hd
      have hbound := tripled_envelope_sat w c k hc U hU hcU hw (habs hQ) v hv
      rw [h2] at hbound
      simp only [h2,show (2:ℝ)-1=1 by norm_num,one_mul,capSevenEnv,zero_mul,sub_zero,hQ,Bool.false_eq_true,if_false]
      have hh := phi_sat_le P t (den_pos _ _ hp ht) 4 (cntS Q (fun _=>2) true k v')
        (cntS Q (fun _=>2) false k v') (listPoly w (range k) v) (5*∏ i∈(range k).erase c,v i)
        (by norm_num at hbound ⊢; linarith [hd]) (by norm_num; linarith [hf])
      norm_num at hh ⊢
      exact hh
    · simp only [hQ,if_true,mul_zero,sub_zero,capSevenEnv,zero_mul]
      exact phi_mono _ _ (den_pos _ _ hp ht) (by simpa using ho)

theorem omitX_skip_eq (q e : ℕ→ℕ) (a : ℕ→ℝ) (c k : ℕ)
    (f : (ℕ→ℝ)→ℝ) (v : ℕ→ℝ) :
    Ex (omitLaw (lawX (fun i=>tailU (a i) (q i) (e i))) c)
      (omitB (fun i=>e i+1) c) (fixVal (fun _ b=>1+(b:ℝ)) c 1) k f v=
    Ex (lawX (fun i=>tailU (a i) (q i) (skipR e c i)))
      (fun i=>skipR e c i+1) (fun _ b=>1+(b:ℝ)) k f v := by
  apply Ex_congr_active
  · intro i hi;by_cases h : i=c <;> simp [omitB,skipR,h]
  · intro i hi b hb
    by_cases h : i=c
    · subst i
      have h0 : b=0 := by simpa [omitB] using hb
      subst b
      simp [omitLaw,lawX,skipR,tailU]
    · simp [omitLaw,lawX,skipR,h]
  · intro i hi b hb
    by_cases h : i=c
    · subst i
      have h0 : b=0 := by simpa [omitB] using hb
      subst b; simp [fixVal]
    · simp [fixVal,h]

noncomputable def skipHist (q : ℕ→ℕ) (a : ℕ→ℝ) (Q : ℕ→Bool) (c : ℕ) : ℕ→List (ℝ×Bool)
  | 0 => []
  | k+1 => if k=c then skipHist q a Q c k else (a k,Q k)::skipHist q a Q c k

theorem pexp_skipHist (q e : ℕ→ℕ) (a : ℕ→ℝ) (Q : ℕ→Bool) (c : ℕ) (he : ∀ i,1≤e i) :
    ∀ k (G : ℕ→ℕ→ℝ),
    pexp G (posList (lawX (fun i=>tailU (a i) (q i) (skipR e c i)))
      (fun i=>skipR e c i+1) (fun _ b=>1+(b:ℝ)) (fun _=>2) Q k)=
      pexp G (skipHist q a Q c k)
  | 0,G => rfl
  | k+1,G => by
    rw [posList,skipHist,pexp_cons]
    by_cases hk : k=c
    · have hp : psucc (lawX (fun i=>tailU (a i) (q i) (skipR e c i)))
          (fun i=>skipR e c i+1) (fun _ b=>1+(b:ℝ)) (fun _=>2) k=0 := by
        simp [psucc,skipR,hk]
      rw [if_pos hk,hp]
      simp [pexp_skipHist q e a Q c he k G]
    · have hp : psucc (lawX (fun i=>tailU (a i) (q i) (skipR e c i)))
          (fun i=>skipR e c i+1) (fun _ b=>1+(b:ℝ)) (fun _=>2) k=a k := by
        unfold psucc lawX
        simp only [skipR,if_neg hk]
        exact lawX_tail_succ _ _ _ (he k)
      rw [if_neg hk,hp,pexp_cons,pexp_skipHist q e a Q c he k G,pexp_skipHist q e a Q c he k (sh (Q k) G)]

theorem seven_ded_expect (q e : ℕ→ℕ) (a : ℕ→ℝ) (Q : ℕ→Bool) (c k : ℕ)
    (hc : c<k) (he : ∀ i,1≤e i) (hec : e c=1) (G : ℕ→ℕ→ℝ) :
    Ex (lawX (fun i=>tailU (a i) (q i) (e i))) (fun i=>e i+1) (fun _ b=>1+(b:ℝ)) k
      (fun v=>(v c-1)*G (cntS Q (fun _=>2) true k (Function.update v c 1))
        (cntS Q (fun _=>2) false k (Function.update v c 1))) (fun _=>1)=
      a c*pexp G (skipHist q a Q c k) := by
  let π := lawX (fun i=>tailU (a i) (q i) (e i))
  let B := fun i=>e i+1
  let val := fun (_ : ℕ) (b : ℕ)=>1+(b:ℝ)
  let f := fun v=>(v c-1)*G (cntS Q (fun _=>2) true k (Function.update v c 1))
        (cntS Q (fun _=>2) false k (Function.update v c 1))
  change Ex π B val k f _=_
  rw [Ex_split_coord π B val c k hc]
  have hB : B c=2 := by simp [B,hec]
  rw [hB,sum_range_succ,sum_range_succ,sum_range_zero]
  have hterm : ∀ b,Ex (omitLaw π c) (omitB B c) (fixVal val c (val c b)) k f (fun _=>1)=
      (b:ℝ)*pexp G (skipHist q a Q c k) := by
    intro b
    rw [Ex_fix_congr π B val c k _ hc]
    have hf : (fun v=>f (Function.update v c (val c b)))=
        fun v=>(b:ℝ)*G (cntS Q (fun _=>2) true k (Function.update v c 1))
          (cntS Q (fun _=>2) false k (Function.update v c 1)) := by
      funext v; simp [f,val,Function.update_idem]
    rw [hf,Ex_smul]
    congr 1
    rw [← Ex_fix_congr π B val c k 1 hc (fun v=>G (cntS Q (fun _=>2) true k v) (cntS Q (fun _=>2) false k v)) (fun _=>1)]
    rw [omitX_skip_eq q e a c k]
    rw [Ex_cnt_pexp (lawX (fun i=>tailU (a i) (q i) (skipR e c i))) (fun i=>skipR e c i+1) (fun _ b=>1+(b:ℝ)) (fun _=>2) Q (fun i=>lawX_tail_total _ _ _),pexp_skipHist q e a Q c he]
  rw [hterm 0,hterm 1]
  norm_num [π,lawX,tailU,hec]


theorem seven_env_eq (c k : ℕ) (hc : c<k) (v : ℕ→ℝ) :
    listPoly (fun S=>1+3*(if c∈S then 1 else 0)) (range k) v=capSevenEnv c k 0 v := by
  unfold capSevenEnv
  rw [listPoly_add,listPoly_mul,listPoly_one,listPoly_contains c k v hc]
  rw [← mul_prod_erase (range k) v (mem_range.2 hc)]
  push_cast
  ring

noncomputable def sevenDed (q P t : ℕ→ℕ) (Q : ℕ→Bool) (c k : ℕ) : ℝ :=
  if k=c then 0 else if Q k then 0 else
    pexp (cmin (t k) 4) (skipHist q (aq q (deltaS P t)) Q c k)/(2*(P k:ℝ)-t k)

theorem satSeven_stage_bound (q e P t R : ℕ→ℕ) (c k : ℕ) (hc : c<k)
    (he : e c=1) (he1 : ∀ i,1≤e i) (ha : aq q (deltaS P t) c=1/6)
    (w : Finset ℕ→ℕ) (Q : ℕ→Bool)
    (hw : ∀ S⊆range k,w S≤1+3*(if c∈S then 1 else 0))
    (habs : Q k=false→∀ S,c∈S→S⊆insert c (((range k).erase c).filter (fun i=>Q i=false))→w S=0)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) (hR : ∀ i,e i+1≤2^R i) :
    hybridStageCost q e P t R (fun _=>true) w k ≤
      (5*affineCost q P t (skipR R c) 1 0 k+affineCost q P t (skipR R c) 5 0 k-sevenDed q P t Q c k)/6 := by
  let a := aq q (deltaS P t)
  let π := lawX (fun i=>tailU (a i) (q i) (e i))
  let B := fun i=>e i+1
  let val := fun (_ : ℕ) (b : ℕ)=>1+(b:ℝ)
  let G := fun i j=>if Q k then 0 else cmin (t k) 4 i j/(2*(P k:ℝ)-t k)
  have hπ : ∀ i b, b∈range (B i)→0≤π i b := by
    intro i b hb
    have h := aq_bound q P t i (hq i) (hp i) (ht i)
    exact sub_nonneg.2 (tailU_antitone _ h.1 h.2 _ _ (by have := hq i;omega) (Nat.le_succ b))
  have hstage : hybridStageCost q e P t R (fun _=>true) w k ≤
      Ex π B val k (fun v=>phi (P k) (t k) (capSevenEnv c k 0 v)-
        (v c-1)*G (cntS Q (fun _=>2) true k (Function.update v c 1))
          (cntS Q (fun _=>2) false k (Function.update v c 1))) (fun _=>1) := by
    change Ex π B val k (fun v=>phi (P k) (t k) (listPoly w (range k) v)) _ ≤ _
    apply Ex_mono_pt
    · exact hπ
    · intro β hβ
      let v := fillv val β k (fun _=>1)
      have hv : ∀ i<k,1≤v i := by
        intro i hi
        rw [show v i=1+(β i:ℝ) by exact fillv_lt _ _ _ _ hi]
        linarith [Nat.cast_nonneg (α:=ℝ) (β i)]
      have hvc : v c=1∨v c=2 := by
        have hh:=hβ c hc
        change β c<e c+1 at hh
        rw [he] at hh
        have hh' : β c=0∨β c=1 := by omega
        rcases hh' with hz|hz
        · left;rw [show v c=1+(β c:ℝ) by exact fillv_lt _ _ _ _ hc,hz];norm_num
        · right;rw [show v c=1+(β c:ℝ) by exact fillv_lt _ _ _ _ hc,hz];norm_num
      exact satSeven_point (P k) (t k) c k hc (hp k) (ht k) Q w hw habs v hv hvc
  rw [Ex_sub,seven_ded_expect q e a Q c k hc he1 he G] at hstage
  have hG : pexp G (skipHist q a Q c k)=sevenDed q P t Q c k := by
    unfold G sevenDed
    rw [if_neg (by omega)]
    cases hQ : Q k <;> simp [hQ,pexp_div,pexp_zero,a]
  rw [hG,show a c=1/6 from ha] at hstage
  have hfull := capSeven_stage_bound q e P t R c k hc he ha
    (fun S=>1+3*(if c∈S then 1 else 0)) true (fun _ _=>le_rfl) (by simp) hq hp ht hR
  change Ex π B val k (fun v=>phi (P k) (t k) (listPoly (fun S=>1+3*(if c∈S then 1 else 0)) (range k) v)) _≤_ at hfull
  simp_rw [seven_env_eq c k hc] at hfull
  simp only [if_true] at hfull
  linarith

end NDCS.ListInst




