import NDCS.ListTailExact
import NDCS.ListSchedule

namespace NDCS.ListInst
open Finset GridCase GridBridge GridRun GridCert CertStep ListProg ListProg.Run ListMath CaseInst InstOne ContRun GridChain
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem scheduled_remainder (l₃ : List ℕ) (h₃ : L3OK l₃) (H : ℕ) (hH : 45≤H) :
    let qs := qsOf l₃
    let q := qSch qs
    let P := pSch qs
    let t := tSch qs
    let R := rSch qs H
    (∑ k∈range 2498,unifStage q P t R 45 k) +
      ∑ k∈Ico 2498 qs.length,unifStage q P t R 0 k ≤
    ((ContRun.contTail 4 massesN momentN + 10^33 : ℕ):ℝ) / Wsc := by
  dsimp only
  let qs := qsOf l₃
  let q := qSch qs
  let P := pSch qs
  let t := tSch qs
  let R := rSch qs H
  have hqp : ∀ i,(q i).Prime := qSch_prime qs (fun p hp=>(qsOf_prime h₃ p hp).1)
  have hq : ∀ i,2≤q i := fun i=>(hqp i).two_le
  have hP : ∀ i,1≤P i := by
    intro i
    have hh := (CaseInst.stageP_eq (q i) (hq i)).1
    change P i=q i ∨ P i+1=q i at hh
    have hh2 := hq i
    rcases hh with he|he <;> omega
  have ht : ∀ i,t i≤P i := fun i=>stageT_le _ _ _
  have hR1 : ∀ i,q i=P i→R i=1 := fun i h=>if_pos h
  have hqs : qs=qsAll++(stagesN++(stagesJ++l₃)) := by rw [qsAll_eq]; rfl
  have hW : (0:ℝ)<Wsc := by exact_mod_cast Wsc_pos
  let A := (truncGo 8 45 Wsc [] schedNs qsAll 3 Wsc 0).2
  let B := postBound 4 massesN momentN
  have hfirst := unif_sum_bound q P t R (range 2498) 45 hP ht hq hR1 (A/(Wsc:ℝ)) 45 (by
    intro M hM
    have hE := exact_to_uniform schedNs qsAll q P t
      (fun i hi=>by
        have hi' : i<2498 := by rwa [qsAll_length] at hi
        change qSch (qsOf l₃) i = qsAll.getD i 0
        rw [qSch_prefix l₃ i hi']
        unfold qAt; rw [show i+3-3=i by omega])
      (by intros; rfl)
      (fun i hi=>by change stageT schedNs (i+3) (P i)=stageT schedNs (3+i) (P i); rw [Nat.add_comm])
      (fun i _=>ht i) 45 M
    rw [qsAll_length] at hE
    rw [← hE,le_div_iff₀ hW,mul_comm]
    exact exact_first_trunc_bound M)
  have hpost := unif_sum_bound q P t R (Ico 2498 qs.length) 0 hP ht hq hR1 (B/(Wsc:ℝ)) 45 (by
    intro M hM
    have hE := exact_suffix_eq qsAll (stagesN++(stagesJ++l₃)) schedNs q P t
      (fun i hi=>by rw [← hqs] at hi ⊢; exact qSch_eq qs i hi)
      (by intros; rfl)
      (fun i hi=>by change stageT schedNs (i+3) (P i)=stageT schedNs (3+i) (P i); rw [Nat.add_comm])
      (fun i _=>ht i) M
    rw [qsAll_length,← hqs] at hE
    rw [← hE,le_div_iff₀ hW,mul_comm]
    exact exact_post_bound l₃ h₃ M hM)
  change (∑ k∈range 2498,unifStage q P t R 45 k) +
      ∑ k∈Ico 2498 qs.length,unifStage q P t R 0 k ≤ _
  have hn := list_eps_numeric
  have hNat : A+B≤ContRun.contTail 4 massesN momentN+10^33 := by
    dsimp [A,B]
    rw [Wsc_eq]
    omega
  have hR : (A:ℝ)+B ≤ ((ContRun.contTail 4 massesN momentN+10^33:ℕ):ℝ) := by exact_mod_cast hNat
  have hh := div_le_div_of_nonneg_right hR hW.le
  rw [add_div] at hh
  linarith

end NDCS.ListInst

