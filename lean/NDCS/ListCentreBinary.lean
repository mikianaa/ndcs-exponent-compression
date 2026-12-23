import NDCS.ListSkipMoment

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

theorem Ex_congr_active (π π' : ℕ→ℕ→ℝ) (B B' : ℕ→ℕ) (val val' : ℕ→ℕ→ℝ) (k : ℕ)
    (hB : ∀ i<k,B i=B' i) (hπ : ∀ i<k,∀ b<B i,π i b=π' i b)
    (hv : ∀ i<k,∀ b<B i,val i b=val' i b) (F : (ℕ→ℝ)→ℝ) (v : ℕ→ℝ) :
    Ex π B val k F v=Ex π' B' val' k F v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [Ex]
    rw [← hB k (by omega)]
    apply sum_congr rfl
    intro b hb
    rw [hπ k (by omega) b (mem_range.1 hb),hv k (by omega) b (mem_range.1 hb),
      ih (fun i hi=>hB i (by omega)) (fun i hi=>hπ i (by omega)) (fun i hi=>hv i (by omega))]

theorem omitOrd_eq (q P t R : ℕ→ℕ) (c k : ℕ) (hc : c<k) (h : ℝ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) :
    Ex (omitLaw (lawY q P t R) c) (omitB (fun i=>R i+1) c) (fixVal (fun _ y=>(2:ℝ)^y) c 1)
      k (fun v=>phi (P k) (t k) (h*∏ i∈(range k).erase c,v i)) (fun _=>1) =
      ordCost q P t (skipR R c) h k := by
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
  unfold ordCost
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

theorem centre_after_bin_eq (q e P t R : ℕ→ℕ) (c k : ℕ) (hc : c<k) (he : e c=1)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) :
    Ex (hybLaw q e R (aq q (deltaS P t)) (fun i=>decide (i=c))) (hybB e R (fun i=>decide (i=c)))
      (hybVal (fun i=>decide (i=c))) k (fun v=>phi (P k) (t k) (centreEnv c k v)) (fun _=>1) =
        (1-aq q (deltaS P t) c)*ordCost q P t (skipR R c) 1 k+
          aq q (deltaS P t) c*ordCost q P t (skipR R c) 5 k := by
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
      (fun v=>phi (P k) (t k) (centreEnv c k v)) (fun _=>1) =
      ordCost q P t (skipR R c) (1+4*(b:ℝ)) k := by
    intro b
    rw [Ex_fix_congr π B val c k _ hc]
    have hfun : (fun v=>phi (P k) (t k) (centreEnv c k (Function.update v c (val c b))))=
        (fun v=>phi (P k) (t k) ((1+4*(b:ℝ))*∏ i∈(range k).erase c,v i)) := by
      funext v
      congr 1
      unfold centreEnv
      rw [if_neg (by omega : ¬k<c),if_neg (by omega : k≠c),Function.update_self,hval]
      have hh : ∏ i∈(range k).erase c,Function.update v c (1+(b:ℝ)) i=∏ i∈(range k).erase c,v i :=
        prod_congr rfl (fun i hi=>Function.update_of_ne (ne_of_mem_erase hi) _ _)
      rw [hh]; ring
    rw [hfun,centre_keep_omit_eq q e P t R c k]
    exact omitOrd_eq q P t R c k hc _ hq hp ht
  simp_rw [hh]
  rw [he]
  norm_num [Finset.sum_range_succ, X,tailU,a,he]

end NDCS.ListInst

