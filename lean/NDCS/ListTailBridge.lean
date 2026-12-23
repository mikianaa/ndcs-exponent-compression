import NDCS.ListUniformExact

namespace NDCS.ListInst
open Finset GridCase GridBridge GridRun GridCert CertStep ListProg ListProg.Run ListMath
set_option maxHeartbeats 3000000

theorem tailK_le_uniform (q P t R : ℕ→ℕ) (qs0 T : List ℕ) (H k : ℕ)
    (hH : 2≤H) (hR : ∀ i,R i≤H)
    (hq2 : ∀ i≤k,2≤q i) (hP : ∀ i≤k,1≤P i) (ht : ∀ i≤k,t i≤P i)
    (hqa : ∀ i≤k,q i=qAt qs0 (i+3)) (hPa : ∀ i≤k,P i=PAt qs0 (i+3))
    (hta : ∀ i≤k,t i=tAt qs0 T (i+3)) (hRe : ∀ i≤k,R i=if q i=P i then 1 else H)
    (hgood : Good qs0) (L : ℕ) :
    tailK (piTr qs0 T H) (H+1) L qs0 T (k+3) ≤ unifStage q P t R L k := by
  unfold unifStage tailK
  have hπ : ∀ i<k, lawT (lawY q P t R) R i = piTr qs0 T H (i+3) := fun i hi =>
    lawT_eq_piTr qs0 T q P t R H i hH (hq2 i hi.le) (hP i hi.le) (ht i hi.le)
      (hqa i hi.le) (hPa i hi.le) (hta i hi.le) (hRe i hi.le)
  have he := ex_eq_EY_shift (lawY q P t R) R (piTr qs0 T H) H hR k hπ
    (fun v=>unifPay (P k) (t k) L (∏ i∈range k,v i)) (fun _=>0)
  simp only [pow_zero] at he
  rw [he]
  have hperm : (before (k+3)).Perm (revPos 3 k) := by simpa using before_perm (k+3)
  rw [EY_perm _ _ hperm (before_nodup _)]
  apply EY_mono _ _ (lawOK_trunc qs0 T hgood 1 H (by omega) (by omega)).nonneg
  intro z
  have hprod : (∏ i∈range k,(2:ℝ)^z (i+3)) = (2:ℝ)^jSum (Pf (k+3)) z := by
    rw [jSum,Pf_shift,prod_pow_eq_pow_sum,sum_image (fun i _ j _ he=>by omega)]
  rw [hprod,unifPay_pow _ _ _ _ (ht k le_rfl) ]
  rw [show dAt qs0 T (k+3)=2*P k-t k by simp [dAt,← hPa k le_rfl,← hta k le_rfl], ← hta k le_rfl]
  split_ifs with h
  · rw [rowPhi_zero _ _ _ _ (by have := ht k le_rfl; omega)]
    change _ ≤ phi (P k) (t k) ((4:ℝ)*2^jSum (Pf (k+3)) z)
    have hcast : (4:ℝ)*2^jSum (Pf (k+3)) z = ((4*2^jSum (Pf (k+3)) z : ℕ):ℝ) := by push_cast; rfl
    rw [hcast,phi_eq_cR _ _ _ (ht k le_rfl)]
    unfold psi w0 cR
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (show 8*2^jSum (Pf (k+3)) z-6-t k≤2*(4*2^jSum (Pf (k+3)) z)-t k by omega)
  · rfl

end NDCS.ListInst

