import NDCS.ListCentreSwap

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun Assembly
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

theorem small_env_reg_stage (q P t R : ℕ→ℕ) (c k : ℕ)
    (hq2 : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i)
    (hR1 : ∀ i,q i=P i→R i=1)
    (hc23 : c=2∨c=3) (hRc : R c=1) (hR2 : R 2=1) (hR3 : R 3=1)
    (ha2 : aq q (deltaS P t) 2=1/9) (ha3 : aq q (deltaS P t) 3≤1/9)
    (μ : ℝ) (hμ : 0≤μ) (hm : ∀ M,∑ j∈range M,iterConv (fullLaw q P t) k j*8^j≤μ) :
    Ex (hybLaw q R R (aq q (deltaS P t)) (fun i=>decide (i=c))) (hybB R R (fun i=>decide (i=c)))
      (hybVal (fun i=>decide (i=c))) k (fun v=>phi (P k) (t k) (centreEnv c k v)) (fun _=>1) ≤
      (let v := iterConv (fullLaw q P t) k
       let w := iterConv (skipLaw q P t 2) k
       let D := 2*P k-t k
       if k<c then cst 45 (t k) D 1 v else if k=c then cst 45 (t k) D 4 v
       else (1-1/9)*cst 45 (t k) D 1 w+1/9*cst 45 (t k) D 5 w)+20*μ/4^45 := by
  let a := aq q (deltaS P t)
  dsimp only
  by_cases hkc : k≤c
  · rw [centre_before_eq q R P t R c k hkc]
    by_cases hlt : k<c
    · rw [if_pos hlt,if_pos hlt]
      have hb := ordCost_moment_bound q P t R k 1 hq2 hp ht hR1 μ hm
      norm_num at hb ⊢
      linarith
    · have he : k=c := by omega
      rw [if_neg hlt,if_neg hlt,if_pos he]
      have hb := ordCost_moment_bound q P t R k 4 hq2 hp ht hR1 μ hm
      norm_num at hb ⊢
      linarith
  · have hck : c<k := by omega
    rw [if_neg (by omega),if_neg (by omega),centre_after_bin_eq q R P t R c k hck hRc hq2 hp ht]
    have hmix : (1-a c)*ordCost q P t (skipR R c) 1 k+
        a c*ordCost q P t (skipR R c) 5 k≤
        (1-1/9)*ordCost q P t (skipR R 2) 1 k+1/9*ordCost q P t (skipR R 2) 5 k := by
      rcases hc23 with he|he
      · rw [he]
        change a 2=1/9 at ha2
        rw [ha2]
      · rw [he]
        change a 2=1/9 at ha2
        rw [← ha2]
        exact centre_binary_swap q P t R 2 3 k (by omega) (by omega) (by decide) hR2 hR3 hq2 hp ht
          (by change a 3≤a 2; rw [ha2]; exact ha3)
    refine hmix.trans ?_
    have hb1 := skipOrdCost_moment q P t R 2 k 1 hq2 hp ht hR1 μ hm
    have hb5 := skipOrdCost_moment q P t R 2 k 5 hq2 hp ht hR1 μ hm
    norm_num at hb1 hb5 ⊢
    linarith

end NDCS.ListInst

