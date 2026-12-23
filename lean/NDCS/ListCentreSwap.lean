import NDCS.ListCentreBinary

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

theorem ordCost_binary_split (q P t R : ℕ→ℕ) (c k : ℕ) (h : ℝ) (hc : c<k) (hR : R c=1)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) :
    ordCost q P t R h k =
      (1-aq q (deltaS P t) c)*ordCost q P t (skipR R c) h k+
        aq q (deltaS P t) c*ordCost q P t (skipR R c) (2*h) k := by
  unfold ordCost at *
  let π := lawY q P t R
  let B := fun i=>R i+1
  let val := fun (_ : ℕ) (y : ℕ)=>(2:ℝ)^y
  rw [Ex_split_coord π B val c k hc]
  have hh : ∀ b,Ex (omitLaw π c) (omitB B c) (fixVal val c (val c b)) k
      (fun v=>phi (P k) (t k) (h*∏ i∈range k,v i)) (fun _=>1) =
      ordCost q P t (skipR R c) ((2:ℝ)^b*h) k := by
    intro b
    rw [Ex_fix_congr π B val c k _ hc]
    have hf : (fun v=>phi (P k) (t k) (h*∏ i∈range k,Function.update v c (val c b) i))=
        (fun v=>phi (P k) (t k) ((2:ℝ)^b*h*∏ i∈(range k).erase c,v i)) := by
      funext v
      congr 1
      have he := mul_prod_erase (range k) (Function.update v c (val c b)) (mem_range.2 hc)
      rw [← he,Function.update_self]
      have hprod : ∏ i∈(range k).erase c,Function.update v c (val c b) i=∏ i∈(range k).erase c,v i :=
        prod_congr rfl (fun i hi=>Function.update_of_ne (ne_of_mem_erase hi) _ _)
      rw [hprod]
      simp only [val]
      ring
    rw [hf]
    exact omitOrd_eq q P t R c k hc _ hq hp ht
  simp_rw [hh]
  change ∑ b∈range (R c+1),lawY q P t R c b*ordCost q P t (skipR R c) ((2:ℝ)^b*h) k=_
  rw [hR]
  simp [sum_range_succ,lawY,hR,piY,uY,ordCost]

theorem skipR_comm (R : ℕ→ℕ) (c d : ℕ) : skipR (skipR R c) d=skipR (skipR R d) c := by
  funext i
  unfold skipR
  by_cases h : i=c <;> by_cases h' : i=d <;> simp [h,h']

theorem ordCost_mono_h (q P t R : ℕ→ℕ) (k : ℕ) (h h' : ℝ) (hle : h≤h')
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) :
    ordCost q P t R h k≤ordCost q P t R h' k := by
  unfold ordCost
  apply Ex_mono_pt
  · intro i b hb
    have hh := lawT_lawY_nonneg q P t R i (hp i) (ht i) (hq i) b
    simpa [lawT,show b≤R i by have := mem_range.1 hb;omega] using hh
  · intro β _
    apply phi_mono _ _ (den_pos _ _ (hp k) (ht k))
    apply mul_le_mul_of_nonneg_right hle
    apply prod_nonneg
    intro i hi
    rw [fillv_lt _ _ _ _ (mem_range.1 hi)]
    positivity

theorem centre_binary_swap (q P t R : ℕ→ℕ) (c d k : ℕ) (hc : c<k) (hd : d<k) (hcd : c≠d)
    (hRc : R c=1) (hRd : R d=1)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i)
    (ha : aq q (deltaS P t) d≤aq q (deltaS P t) c) :
    (1-aq q (deltaS P t) d)*ordCost q P t (skipR R d) 1 k+
       aq q (deltaS P t) d*ordCost q P t (skipR R d) 5 k ≤
    (1-aq q (deltaS P t) c)*ordCost q P t (skipR R c) 1 k+
       aq q (deltaS P t) c*ordCost q P t (skipR R c) 5 k := by
  have hR1 : skipR R d c=1 := by simp [skipR,hcd,hRc]
  have hR2 : skipR R c d=1 := by simp [skipR,Ne.symm hcd,hRd]
  rw [ordCost_binary_split q P t (skipR R d) c k 1 hc hR1 hq hp ht,
      ordCost_binary_split q P t (skipR R d) c k 5 hc hR1 hq hp ht,
      ordCost_binary_split q P t (skipR R c) d k 1 hd hR2 hq hp ht,
      ordCost_binary_split q P t (skipR R c) d k 5 hd hR2 hq hp ht,
      skipR_comm R d c]
  have hmono := ordCost_mono_h q P t (skipR (skipR R c) d) k 2 5 (by norm_num) hq hp ht
  norm_num
  nlinarith only [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hmono)]

end NDCS.ListInst

