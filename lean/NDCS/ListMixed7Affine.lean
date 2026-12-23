import NDCS.ListMixed7CapStage
import NDCS.ListMixed7CapNum

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem rowPhi_affine (t P r h j : ℕ) (ht : t≤2*P) :
    rowPhi t (2*P-t) r h j=phi P t ((h:ℝ)*2^j-r) := by
  unfold rowPhi phi
  push_cast [Nat.cast_sub ht]
  congr 1
  ring_nf

theorem skipAffine_partial (q P t R : ℕ→ℕ) (c k h r N M : ℕ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) (hR1 : ∀ i,q i=P i→R i=1)
    (hN : ∑ i∈range k,skipR R c i<N) (hM : N≤M) :
    affineCost q P t (skipR R c) h r k≤
      ∑ j∈range M,iterConv (skipLaw q P t c) k j*rowPhi (t k) (2*P k-t k) r h j+
      surv (iterConv (skipLaw q P t c) k) M*phi (P k) (t k) ((h:ℝ)*2^N-r) := by
  unfold affineCost
  rw [Ex_pow_mass _ _ k N hN (fun x=>phi (P k) (t k) ((h:ℝ)*x-r)),massY_eq_iterConv']
  have hpt : ∀ i<k,∀ y,0≤lawT (lawY q P t (skipR R c)) (skipR R c) i y :=
    fun i _ y=>lawT_lawY_nonneg q P t _ i (hp i) (ht i) (hq i) y
  have hpf : ∀ i<k,∀ y,0≤skipLaw q P t c i y := fun i _=>skipLaw_nonneg q P t c hq hp ht i
  have hst : ∀ i<k,∀ y,0≤surv (lawT (lawY q P t (skipR R c)) (skipR R c) i) y :=
    fun i _ y=>surv_lawT_lawY_nonneg q P t _ i (hp i) (ht i) (hq i) y
  have hh := expect_le _ (iterConv (skipLaw q P t c) k) (fun j=>phi (P k) (t k) ((h:ℝ)*2^j-r))
    (iterConv_nonneg _ k hpf k le_rfl)
    (surv_iterConv_le _ _ k hpt hpf (fun i _ j=>skip_lawT_dom q P t R c i j hq hp ht hR1) k le_rfl)
    (fun a b hab=>phi_mono _ _ (den_pos _ _ (hp k) (ht k)) (sub_le_sub_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hab) (by positivity)) _))
    (fun _=>phi_nonneg _ _ (den_pos _ _ (hp k) (ht k)) _) N (surv_iterConv_nonneg _ k hpt hst k le_rfl N) M hM
  simp_rw [rowPhi_affine (t k) (P k) r h _ (by have := ht k;omega)]
  exact hh

theorem sevenRows_eq :
    ctables [6] [4] [some 4]=[⟨5,1,0,[0]⟩,⟨1,5,4,[4]⟩] := by decide

theorem sevenRows_pay (P t M : ℕ) (ht : t≤P) (s : Bool) (v : ℕ→ℝ) :
    rowsExactOn ((ctables [6] [4] [some 4]).map CRow.toRow) t (2*P-t) (range M) v+
      (if s then partIncr (ctables [6] [4] [some 4]) t (2*P-t) 0 (range M) v else 0) =
    5*(∑ j∈range M,v j*rowPhi t (2*P-t) 0 1 j)+
      ∑ j∈range M,v j*rowPhi t (2*P-t) (if s then 0 else 4) 5 j := by
  rw [sevenRows_eq]
  cases s
  · simp [rowsExactOn,CRow.toRow]
  · simp only [rowsExactOn,CRow.toRow,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero,Nat.cast_ofNat,one_mul,if_true,partIncr,rowIncr,List.getD_cons_zero]
    have hcap : ∀ j,GridRun.capPhi t (2*P-t) 4 5 j=
      rowPhi t (2*P-t) 0 5 j-rowPhi t (2*P-t) 4 5 j := by
      intro j
      rw [GridRun.capPhi_eq t P 4 5 j (by omega),rowPhi_affine t P 0 5 j (by omega),rowPhi_affine t P 4 5 j (by omega)]
      norm_num
    simp_rw [hcap]
    simp_rw [mul_sub]
    rw [sum_sub_distrib]
    ring

end NDCS.ListInst



