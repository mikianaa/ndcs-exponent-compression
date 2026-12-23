import NDCS.ListSkipGeom

namespace NDCS.ListInst
open Finset GridCase GridBridge Slice CaseInst Mixed
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

noncomputable def oneThreeCost (q e P t R : ℕ→ℕ) (d : ℕ) (h : ℝ) (k : ℕ) : ℝ :=
  Ex (hybLaw q e R (aq q (deltaS P t)) (fun i=>decide (i=d)))
    (hybB e R (fun i=>decide (i=d))) (hybVal (fun i=>decide (i=d))) k
    (fun v=>phi (P k) (t k) (h*∏ i∈range k,(if i=d then 1+2*(v i-1) else v i))) (fun _=>1)

theorem oneThree_before (q e P t R : ℕ→ℕ) (d k : ℕ) (h : ℝ) (hk : k≤d) :
    oneThreeCost q e P t R d h k=ordCost q P t R h k := by
  unfold oneThreeCost ordCost
  have he : (fun v : ℕ→ℝ=>phi (P k) (t k) (h*∏ i∈range k,(if i=d then 1+2*(v i-1) else v i))) =
      (fun v=>phi (P k) (t k) (h*∏ i∈range k,v i)) := by
    funext v
    congr 2
    apply prod_congr rfl
    intro i hi
    have : i≠d := by have := mem_range.1 hi;omega
    simp [this]
  rw [he]
  apply Ex_congr_below
  · intro i hi; funext b; simp [hybLaw,lawY,show i≠d by omega]
  · intro i hi; simp [hybB,show i≠d by omega]
  · intro i hi; funext b; simp [hybVal,show i≠d by omega]

theorem two_before (q e P t R : ℕ→ℕ) (c d k : ℕ) (hcd : c<d) (hk : k≤c) :
    twoCost q e P t R c d k=ordCost q P t R (if c=k then 2 else 1) k := by
  unfold twoCost ordCost
  have he : (fun v : ℕ→ℝ=>phi (P k) (t k) (twoEnv c d k v)) =
      fun v=>phi (P k) (t k) ((if c=k then 2 else 1)*∏ i∈range k,v i) := by
    funext v
    unfold twoEnv
    rw [if_neg (by omega : d≠k),mul_one]
    congr 2
    apply prod_congr rfl
    intro i hi
    have hlt := mem_range.1 hi
    simp [show i≠c by omega,show i≠d by omega]
  rw [he]
  apply Ex_congr_below
  · intro i hi; funext b; simp [hybLaw,lawY,show i≠c by omega,show i≠d by omega]
  · intro i hi; simp [hybB,show i≠c by omega,show i≠d by omega]
  · intro i hi; funext b; simp [hybVal,show i≠c by omega,show i≠d by omega]

theorem omit_hyb_two (q e P t R : ℕ→ℕ) (c d k : ℕ) (hcd : c≠d)
    (F : (ℕ→ℝ)→ℝ) (v : ℕ→ℝ) :
    Ex (omitLaw (hybLaw q e R (aq q (deltaS P t)) (fun i=>decide (i=c∨i=d))) c)
      (omitB (hybB e R (fun i=>decide (i=c∨i=d))) c)
      (fixVal (hybVal (fun i=>decide (i=c∨i=d))) c 1) k F v =
      Ex (hybLaw q e (skipR R c) (aq q (deltaS P t)) (fun i=>decide (i=d)))
      (hybB e (skipR R c) (fun i=>decide (i=d))) (hybVal (fun i=>decide (i=d))) k F v := by
  apply Ex_congr_active
  · intro i hi
    by_cases hic : i=c
    · subst i; simp [omitB,hybB,skipR,hcd]
    · simp [omitB,hybB,skipR,hic]
  · intro i hi b hb
    by_cases hic : i=c
    · subst i
      have hb0 : b=0 := by simpa [omitB] using hb
      subst b
      simp [omitLaw,hybLaw,skipR,hcd,piY,uY]
    · simp [omitLaw,hybLaw,skipR,hic]
  · intro i hi b hb
    by_cases hic : i=c
    · subst i
      have hb0 : b=0 := by simpa [omitB] using hb
      subst b
      simp [fixVal,hybVal,hcd]
    · simp [fixVal,hybVal,hic]

theorem oneThree_erase (q e P t R : ℕ→ℕ) (c d k : ℕ) (hcd : c≠d) (hc : c<k) (h : ℝ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) :
    Ex (hybLaw q e (skipR R c) (aq q (deltaS P t)) (fun i=>decide (i=d)))
      (hybB e (skipR R c) (fun i=>decide (i=d))) (hybVal (fun i=>decide (i=d))) k
      (fun v=>phi (P k) (t k) (h*∏ i∈(range k).erase c,(if i=d then 1+2*(v i-1) else v i))) (fun _=>1) =
      oneThreeCost q e P t (skipR R c) d h k := by
  unfold oneThreeCost
  let val := hybVal (fun i=>decide (i=d))
  apply le_antisymm <;> apply Ex_mono_pt
  · intro i b _; exact hybLaw_nonneg q e P t _ _ hq hp ht i b
  · intro β hβ
    have hb := hβ c hc
    have hz : β c=0 := by simpa [hybB,skipR,hcd] using hb
    have hc1 : fillv val β k (fun _=>1) c=1 := by rw [fillv_lt _ _ _ _ hc,hz]; simp [val,hybVal,hcd]
    have he := mul_prod_erase (range k) (fun i=>if i=d then 1+2*(fillv val β k (fun _=>1) i-1) else fillv val β k (fun _=>1) i) (mem_range.2 hc)
    simp only [if_neg hcd,hc1,one_mul] at he
    rw [he]
  · intro i b _; exact hybLaw_nonneg q e P t _ _ hq hp ht i b
  · intro β hβ
    have hb := hβ c hc
    have hz : β c=0 := by simpa [hybB,skipR,hcd] using hb
    have hc1 : fillv val β k (fun _=>1) c=1 := by rw [fillv_lt _ _ _ _ hc,hz]; simp [val,hybVal,hcd]
    have he := mul_prod_erase (range k) (fun i=>if i=d then 1+2*(fillv val β k (fun _=>1) i-1) else fillv val β k (fun _=>1) i) (mem_range.2 hc)
    simp only [if_neg hcd,hc1,one_mul] at he
    rw [he]

theorem two_after_small_eq (q e P t R : ℕ→ℕ) (c d k : ℕ) (hcd : c<d) (hc : c<k) (he : e c=1)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) :
    twoCost q e P t R c d k =
      (1-aq q (deltaS P t) c)*oneThreeCost q e P t (skipR R c) d (if d=k then 2 else 1) k+
      aq q (deltaS P t) c*oneThreeCost q e P t (skipR R c) d (if d=k then 6 else 3) k := by
  unfold twoCost
  let keep := fun i : ℕ=>decide (i=c∨i=d)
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
      (fun v=>phi (P k) (t k) (twoEnv c d k v)) (fun _=>1) =
      oneThreeCost q e P t (skipR R c) d ((if d=k then 2 else 1)*(1+2*(b:ℝ))) k := by
    intro b
    rw [Ex_fix_congr π B val c k _ hc]
    have hf : (fun v=>phi (P k) (t k) (twoEnv c d k (Function.update v c (val c b))))=
        (fun v=>phi (P k) (t k) (((if d=k then 2 else 1)*(1+2*(b:ℝ)))*∏ i∈(range k).erase c,(if i=d then 1+2*(v i-1) else v i))) := by
      funext v
      unfold twoEnv
      rw [if_neg (by omega : c≠k),one_mul]
      congr 1
      have hm := mul_prod_erase (range k) (fun i=>if i=c∨i=d then 1+2*(Function.update v c (val c b) i-1) else Function.update v c (val c b) i) (mem_range.2 hc)
      rw [← hm]
      simp only [true_or,if_true,Function.update_self]
      have hprod : ∏ i∈(range k).erase c,(if i=c∨i=d then 1+2*(Function.update v c (val c b) i-1) else Function.update v c (val c b) i)=
          ∏ i∈(range k).erase c,(if i=d then 1+2*(v i-1) else v i) := by
        apply prod_congr rfl
        intro i hi
        have hne := ne_of_mem_erase hi
        simp [hne,Function.update_of_ne hne]
      rw [hprod,hval]
      ring
    rw [hf]
    rw [show Ex (omitLaw π c) (omitB B c) (fixVal val c 1) k _ (fun _=>1)=_ from
      omit_hyb_two q e P t R c d k (by omega) _ _]
    exact oneThree_erase q e P t R c d k (by omega) hc _ hq hp ht
  simp_rw [hh]
  rw [he]
  by_cases hdk : d=k <;> norm_num [sum_range_succ,X,tailU,a,he,hdk]

end NDCS.ListInst

