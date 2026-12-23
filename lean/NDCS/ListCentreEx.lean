import NDCS.GridExSplit

namespace NDCS.ListInst
open Finset GridCase GridBridge Slice CaseInst
set_option maxHeartbeats 3000000

theorem centre_keep_omit_eq (q e P t R : ℕ→ℕ) (c k : ℕ)
    (f : (ℕ→ℝ)→ℝ) (v : ℕ→ℝ) :
    Ex (omitLaw (hybLaw q e R (aq q (deltaS P t)) (fun i=>decide (i=c))) c)
      (omitB (hybB e R (fun i=>decide (i=c))) c)
      (fixVal (hybVal (fun i=>decide (i=c))) c 1) k f v =
    Ex (omitLaw (lawY q P t R) c) (omitB (fun i=>R i+1) c)
      (fixVal (fun _ y=>(2:ℝ)^y) c 1) k f v := by
  apply Ex_congr_below
  · intro i hi; funext b; by_cases h : i=c <;> simp [omitLaw,hybLaw,lawY,h]
  · intro i hi; by_cases h : i=c <;> simp [omitB,hybB,h]
  · intro i hi; funext b; by_cases h : i=c <;> simp [fixVal,hybVal,h]

theorem Ex_omit_erase_eq (π : ℕ→ℕ→ℝ) (B : ℕ→ℕ) (val : ℕ→ℕ→ℝ) (c k : ℕ) (hc : c<k)
    (hsum : ∑ b∈range (B c),π c b=1) (F : ℝ→ℝ) (v : ℕ→ℝ) :
    Ex (omitLaw π c) (omitB B c) (fixVal val c 1) k (fun v=>F (∏ i∈(range k).erase c,v i)) v =
      Ex π B val k (fun v=>F (∏ i∈(range k).erase c,v i)) v := by
  rw [Ex_split_coord π B val c k hc]
  have h : ∀ b, Ex (omitLaw π c) (omitB B c) (fixVal val c (val c b)) k
      (fun v=>F (∏ i∈(range k).erase c,v i)) v =
    Ex (omitLaw π c) (omitB B c) (fixVal val c 1) k
      (fun v=>F (∏ i∈(range k).erase c,v i)) v := by
    intro b
    rw [Ex_fix_congr π B val c k _ hc]
    congr 1
    funext z
    congr 1
    exact prod_congr rfl (fun i hi=>Function.update_of_ne (ne_of_mem_erase hi) _ _)
  simp_rw [h]
  rw [← sum_mul,hsum,one_mul]

theorem centre_hybrid_ex_le (q e P t R : ℕ→ℕ) (c k : ℕ) (hc : c<k)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) :
    Ex (hybLaw q e R (aq q (deltaS P t)) (fun i=>decide (i=c))) (hybB e R (fun i=>decide (i=c)))
      (hybVal (fun i=>decide (i=c))) k (fun v=>phi (P k) (t k) (centreEnv c k v)) (fun _=>1) ≤
    Ex (lawY q P t R) (fun i=>R i+1) (fun _ y=>(2:ℝ)^y) k
      (fun v=>∑ b∈range (e c+1),
        (tailU (aq q (deltaS P t) c) (q c) (e c) b-tailU (aq q (deltaS P t) c) (q c) (e c) (b+1))*
        phi (P k) (t k) ((1+4*(b:ℝ))*∏ i∈range k,v i)) (fun _=>1) := by
  let keep := fun i : ℕ=>decide (i=c)
  let a := aq q (deltaS P t)
  let π := hybLaw q e R a keep
  let B := hybB e R keep
  let val := hybVal keep
  let π' := lawY q P t R
  let B' := fun i=>R i+1
  let val' := fun (_ : ℕ) (y : ℕ)=>(2:ℝ)^y
  let X := fun b=>tailU (a c) (q c) (e c) b-tailU (a c) (q c) (e c) (b+1)
  change Ex π B val k _ _ ≤ Ex π' B' val' k (fun v=>∑ b∈range (e c+1),X b*_) _
  rw [Ex_split_coord π B val c k hc]
  have hB : B c=e c+1 := by simp [B,hybB,keep]
  have hπ : π c=X := by funext b; simp [π,hybLaw,keep,lawX,X]
  have hval : ∀ b,val c b=1+(b:ℝ) := by intro b; simp [val,hybVal,keep]
  rw [hB,hπ,Ex_sum]
  apply sum_le_sum
  intro b hb
  have hX : 0≤X b := by
    have h := aq_bound q P t c (hq c) (hp c) (ht c)
    exact sub_nonneg.2 ((tailU_antitone _ h.1 h.2 _ _ (by have := hq c; omega)) (Nat.le_succ b))
  apply mul_le_mul_of_nonneg_left _ hX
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
  have hsum : ∑ b∈range (B' c),π' c b=1 := by
    unfold π' B' lawY
    exact piY_sum _ _ _
  rw [Ex_omit_erase_eq (lawY q P t R) (fun i=>R i+1) (fun _ y=>(2:ℝ)^y) c k hc hsum
    (fun x=>phi (P k) (t k) ((1+4*(b:ℝ))*x)) (fun _=>1)]
  apply Ex_mono_pt
  · intro i y hy
    have h := lawT_lawY_nonneg q P t R i (hp i) (ht i) (hq i) y
    simpa [π',lawT,show y≤R i by have := mem_range.1 hy; omega] using h
  · intro β hβ
    apply phi_mono _ _ (den_pos _ _ (hp k) (ht k))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he := mul_prod_erase (range k) (fillv val' β k (fun _=>1)) (mem_range.2 hc)
    rw [← he]
    have hc1 : 1≤fillv val' β k (fun _=>1) c := by rw [fillv_lt _ _ _ _ hc]; exact one_le_pow₀ (by norm_num)
    have h0 : 0≤∏ i∈(range k).erase c,fillv val' β k (fun _=>1) i := by
      apply prod_nonneg; intro i hi
      rw [fillv_lt _ _ _ _ (mem_range.1 (mem_of_mem_erase hi))]; positivity
    nlinarith

end NDCS.ListInst

