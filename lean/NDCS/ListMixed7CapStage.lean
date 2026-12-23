import NDCS.ListMixed7Poly

namespace NDCS.ListInst
open Finset GridCase GridBridge CaseInst Slice
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

noncomputable def affineCost (q P t R : ℕ→ℕ) (h r : ℝ) (k : ℕ) : ℝ :=
  Ex (lawY q P t R) (fun i=>R i+1) (fun _ y=>(2:ℝ)^y) k
    (fun v=>phi (P k) (t k) (h*∏ i∈range k,v i-r)) (fun _=>1)

theorem omitAffine_eq (q P t R : ℕ→ℕ) (c k : ℕ) (hc : c<k) (h r : ℝ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) :
    Ex (omitLaw (lawY q P t R) c) (omitB (fun i=>R i+1) c) (fixVal (fun _ y=>(2:ℝ)^y) c 1)
      k (fun v=>phi (P k) (t k) (h*∏ i∈(range k).erase c,v i-r)) (fun _=>1) =
      affineCost q P t (skipR R c) h r k := by
  let R' := skipR R c
  let val := fun (_ : ℕ) (y : ℕ)=>(2:ℝ)^y
  have hB : ∀ i<k,omitB (fun i=>R i+1) c i=R' i+1 := by
    intro i hi; by_cases hic : i=c <;> simp [omitB,R',skipR,hic]
  rw [Ex_congr_active _ (lawY q P t R') _ (fun i=>R' i+1) _ val k hB]
  rotate_left
  · intro i hi b hb
    by_cases hic : i=c
    · subst i
      have hzero : b=0 := by simpa [omitB] using hb
      subst b
      simp [omitLaw,lawY,R',skipR,piY,uY]
    · simp [omitLaw,lawY,R',skipR,hic]
  · intro i hi b hb
    by_cases hic : i=c
    · subst i
      have hzero : b=0 := by simpa [omitB] using hb
      subst b
      simp [fixVal,val]
    · simp [fixVal,hic,val]
  unfold affineCost
  apply le_antisymm <;> apply Ex_mono_pt
  · intro i b hb
    have hh := lawT_lawY_nonneg q P t R' i (hp i) (ht i) (hq i) b
    simpa [lawT,show b≤R' i by have hh := mem_range.1 hb; change b<R' i+1 at hh; omega] using hh
  · intro β hβ
    have hz : β c=0 := by have hh := hβ c hc; simpa [R',skipR] using hh
    have hc1 : fillv val β k (fun _=>1) c=1 := by rw [fillv_lt _ _ _ _ hc,hz]; simp [val]
    have he := mul_prod_erase (range k) (fillv val β k (fun _=>1)) (mem_range.2 hc)
    rw [hc1,one_mul] at he
    rw [he]
  · intro i b hb
    have hh := lawT_lawY_nonneg q P t R' i (hp i) (ht i) (hq i) b
    simpa [lawT,show b≤R' i by have hh := mem_range.1 hb; change b<R' i+1 at hh; omega] using hh
  · intro β hβ
    have hz : β c=0 := by have hh := hβ c hc; simpa [R',skipR] using hh
    have hc1 : fillv val β k (fun _=>1) c=1 := by rw [fillv_lt _ _ _ _ hc,hz]; simp [val]
    have he := mul_prod_erase (range k) (fillv val β k (fun _=>1)) (mem_range.2 hc)
    rw [hc1,one_mul] at he
    rw [he]

noncomputable def capSevenEnv (c k : ℕ) (r : ℝ) (v : ℕ→ℝ) : ℝ :=
  (1+4*(v c-1))*∏ i∈(range k).erase c,v i-r*(v c-1)

theorem capSeven_binary_eq (q e P t R : ℕ→ℕ) (c k : ℕ) (hc : c<k) (he : e c=1) (r : ℝ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) :
    Ex (hybLaw q e R (aq q (deltaS P t)) (fun i=>decide (i=c))) (hybB e R (fun i=>decide (i=c)))
      (hybVal (fun i=>decide (i=c))) k (fun v=>phi (P k) (t k) (capSevenEnv c k r v)) (fun _=>1) =
        (1-aq q (deltaS P t) c)*affineCost q P t (skipR R c) 1 0 k+
          aq q (deltaS P t) c*affineCost q P t (skipR R c) 5 r k := by
  let keep := fun i : ℕ=>decide (i=c)
  let a := aq q (deltaS P t)
  let π := hybLaw q e R a keep
  let B := hybB e R keep
  let val := hybVal keep
  let X := fun b=>tailU (a c) (q c) (e c) b-tailU (a c) (q c) (e c) (b+1)
  change Ex π B val k _ _ = _
  rw [Ex_split_coord π B val c k hc]
  have hB : B c=e c+1 := by simp [B,hybB,keep]
  have hπ : π c=X := by funext b; simp [π,hybLaw,keep,lawX,X]
  have hval : ∀ b,val c b=1+(b:ℝ) := by intro b; simp [val,hybVal,keep]
  rw [hB,hπ]
  have hh : ∀ b,Ex (omitLaw π c) (omitB B c) (fixVal val c (val c b)) k
      (fun v=>phi (P k) (t k) (capSevenEnv c k r v)) (fun _=>1) =
      affineCost q P t (skipR R c) (1+4*(b:ℝ)) (r*b) k := by
    intro b
    rw [Ex_fix_congr π B val c k _ hc]
    have hfun : (fun v=>phi (P k) (t k) (capSevenEnv c k r (Function.update v c (val c b))))=
      (fun v=>phi (P k) (t k) ((1+4*(b:ℝ))*∏ i∈(range k).erase c,v i-r*b)) := by
      funext v
      congr 1
      unfold capSevenEnv
      rw [Function.update_self,hval]
      have hh : ∏ i∈(range k).erase c,Function.update v c (1+(b:ℝ)) i=∏ i∈(range k).erase c,v i :=
        prod_congr rfl (fun i hi=>Function.update_of_ne (ne_of_mem_erase hi) _ _)
      rw [hh]; ring
    rw [hfun,centre_keep_omit_eq q e P t R c k]
    exact omitAffine_eq q P t R c k hc _ _ hq hp ht
  simp_rw [hh]
  rw [he]
  norm_num [Finset.sum_range_succ, X,tailU,a,he]

theorem capSeven_stage_bound (q e P t R : ℕ→ℕ) (c k : ℕ) (hc : c<k) (he : e c=1)
    (ha : aq q (deltaS P t) c=1/6)
    (w : Finset ℕ→ℕ) (s : Bool) (hw : ∀ S⊆range k,w S≤1+3*(if c∈S then 1 else 0))
    (habs : s=false→w {c}=0)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) (hR : ∀ i,e i+1≤2^R i) :
    hybridStageCost q e P t R (fun _=>true) w k ≤
      (5/6)*affineCost q P t (skipR R c) 1 0 k+
        (1/6)*affineCost q P t (skipR R c) 5 (if s then 0 else 4) k := by
  refine (list_allX_le_hybrid q e P t R (fun i=>decide (i=c)) w k hq hp ht hR).trans ?_
  have hbound : hybridStageCost q e P t R (fun i=>decide (i=c)) w k≤
    Ex (hybLaw q e R (aq q (deltaS P t)) (fun i=>decide (i=c))) (hybB e R (fun i=>decide (i=c)))
      (hybVal (fun i=>decide (i=c))) k
      (fun v=>phi (P k) (t k) (capSevenEnv c k (if s then 0 else 4) v)) (fun _=>1) := by
    unfold hybridStageCost
    apply Ex_mono_pt
    · intro i b _; exact hybLaw_nonneg q e P t R _ hq hp ht i b
    · intro β _
      apply phi_mono _ _ (den_pos _ _ (hp k) (ht k))
      have hv : ∀ i<k,1≤fillv (hybVal (fun i=>decide (i=c))) β k (fun _=>1) i := by
        intro i hi
        rw [fillv_lt _ _ _ _ hi]
        unfold hybVal
        split_ifs
        · have : (0:ℝ)≤β i := Nat.cast_nonneg _
          linarith
        · exact one_le_pow₀ (by norm_num)
      unfold capSevenEnv
      cases s
      · simp only [Bool.false_eq_true,if_false]
        exact tripled_envelope_cap w c k hc hw (habs rfl) _ hv
      · simp only [if_true,zero_mul,sub_zero]
        exact tripled_envelope_ordinary w c k hc hw _ hv
  refine hbound.trans ?_
  rw [capSeven_binary_eq q e P t R c k hc he _ hq hp ht,ha]
  norm_num

end NDCS.ListInst

