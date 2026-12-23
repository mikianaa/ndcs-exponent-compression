import NDCS.ListFamilyContra

namespace NDCS.ListInst
open Finset GridCase GridBridge GridRun GridCert CertStep ListProg ListProg.Run ListMath CaseInst InstOne ContRun
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

/-- A single tripled singleton-free list obeying the program hypotheses has total cost below one. -/
theorem free_rule_bound (l₃ : List ℕ) (h₃ : L3OK l₃) (H : ℕ) (hH : 45≤H)
    (A : Finset ℕ) (hA : A.card≤4) (M b : ℕ→Finset ℕ→ℕ) (r : Rule ℕ)
    (hl : ListHyp qsAll A M b r)
    (w : ℕ→Finset ℕ→ℕ)
    (hw : ∀ k,∀ S⊆range k,w k S≤4)
    (hwpre : ∀ k<2498,∀ S⊆range k,w k S=M (k+3) (S.image fun i=>i+3)+3*b (k+3) (S.image fun i=>i+3)) :
    ∑ k∈range (qsOf l₃).length,
      listStageCost (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) (rSch (qsOf l₃) H) (w k) k < 998/1000 := by
  classical
  let qs := qsOf l₃
  let K := qs.length
  let q := qSch qs
  let P := pSch qs
  let t := tSch qs
  let R := rSch qs H
  let π := piTr qsAll schedNs H
  have hK : 2498≤K := list_qs_length l₃
  have hqp : ∀ i,(q i).Prime := qSch_prime qs (fun p hp=>(qsOf_prime h₃ p hp).1)
  have hq2 : ∀ i,2≤q i := fun i=>(hqp i).two_le
  have hP : ∀ i,P i=q i∨P i+1=q i := fun i=>(CaseInst.stageP_eq (q i) (hq2 i)).1
  have hP1 : ∀ i,1≤P i := by intro i; have := hq2 i; rcases hP i with he|he <;> omega
  have ht : ∀ i,t i≤P i := fun i=>stageT_le _ _ _
  have hR : ∀ i,R i≤H := by intro i; change (if q i=P i then 1 else H)≤H; split_ifs <;> omega
  have hRe : ∀ i,R i=if q i=P i then 1 else H := fun i=>rfl
  have hqa : ∀ i<2498,q i=qAt qsAll (i+3) := qSch_prefix l₃
  have hPa : ∀ i<2498,P i=PAt qsAll (i+3) := fun i hi=>by change stageP (q i)=stageP (qAt qsAll (i+3)); rw [hqa i hi]
  have hta : ∀ i<2498,t i=tAt qsAll schedNs (i+3) := fun i hi=>by unfold t tSch tAt; rw [← hPa i hi]
  have hstage : ∀ k<2498,listStageCost q P t R (w k) k =
      fullK π (H+1) qsAll schedNs (fun S=>M (k+3) S+3*b (k+3) S) (k+3) := by
    intro k hk
    exact listStage_fullK q P t R qsAll schedNs H k (by omega) hR
      (fun i _=>hq2 i) (fun i _=>hP1 i) (fun i _=>ht i)
      (fun i hi=>hqa i (by omega)) (fun i hi=>hPa i (by omega)) (fun i hi=>hta i (by omega))
      (fun i _=>hRe i) (w k) _ (hwpre k hk)
  have hfirst : ∑ k∈range 2498,listStageCost q P t R (w k) k =
      ∑ k∈Ico 3 (3+qsAll.length),fullK π (H+1) qsAll schedNs (fun S=>M k S+3*b k S) k := by
    rw [qsAll_length,← sum_shift_three]
    exact sum_congr rfl (fun i hi=>hstage i (mem_range.1 hi))
  have hlast : ∑ k∈Ico 2498 K,listStageCost q P t R (w k) k ≤ ∑ k∈Ico 2498 K,unifStage q P t R 0 k :=
    sum_le_sum fun k _=>listStage_le_unif q P t R k (w k) (hw k) hP1 ht hq2
  have htail : ∑ k∈Ico 3 (3+qsAll.length),tailK π (H+1) 45 qsAll schedNs k ≤
        ∑ k∈range 2498,unifStage q P t R 45 k := by
    rw [qsAll_length,← sum_shift_three]
    apply sum_le_sum
    intro k hk
    have hk' := mem_range.1 hk
    exact tailK_le_uniform q P t R qsAll schedNs H k (by omega) hR
      (fun i _=>hq2 i) (fun i _=>hP1 i) (fun i _=>ht i)
      (fun i hi=>hqa i (by omega)) (fun i hi=>hPa i (by omega)) (fun i hi=>hta i (by omega))
      (fun i _=>hRe i) good_qsAll 45
  have hrem := scheduled_remainder l₃ h₃ H hH
  change (∑ k∈range 2498,unifStage q P t R 45 k)+
       ∑ k∈Ico 2498 K,unifStage q P t R 0 k≤_ at hrem
  rw [Wsc_eq] at hrem
  have hprog := list_program (lawOK_trunc qsAll schedNs good_qsAll 45 H (by omega) hH) good_qsAll
    qsAll_ne (10^42) probCheck_full hl.routed.r hl.routed.distinct hl.routed.pivot hl.routed.cutF hl.routed.adm A hA
    probAt_three (fun k S=>M k S+3*b k S) hl.routed.hwk
  change ((10^42:ℕ):ℝ)*_≤hl.routed.value schedNs (10^42) 45+_ at hprog
  rw [hl.value_eq] at hprog
  have hW : (0:ℝ)<((10^42:ℕ):ℝ) := by norm_num
  have hh := div_le_div_of_nonneg_right hprog hW.le
  rw [mul_div_cancel_left₀ _ hW.ne',add_div,mul_div_cancel_left₀ _ hW.ne'] at hh
  have hc := (div_lt_div_iff_of_pos_right hW).2 (label_total_lt (Assembly.keyOf r))
  rw [add_div,add_div,mul_div_cancel_right₀ _ hW.ne'] at hc
  change ∑ k∈range K,listStageCost q P t R (w k) k < _
  rw [sum_range_split _ 2498 K hK,hfirst]
  push_cast at hrem
  linarith

end NDCS.ListInst

