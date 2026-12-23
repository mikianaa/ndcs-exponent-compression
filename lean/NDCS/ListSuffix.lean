import NDCS.ListRemainder

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert ListProg ListProg.Run InstOne ContRun
set_option maxHeartbeats 1000000

theorem unifStage_nonneg (q P t R : ℕ→ℕ) (L k : ℕ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) :
    0≤unifStage q P t R L k := by
  unfold unifStage
  have h0 : Ex (lawY q P t R) (fun i=>R i+1) (fun _ y=>(2:ℝ)^y) k (fun _=>0) (fun _=>1)=0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      -- The zero function has zero expectation at every starting vector.
      have hh : ∀ k v,Ex (lawY q P t R) (fun i=>R i+1) (fun _ y=>(2:ℝ)^y) k (fun _=>0) v=0 := by
        intro n
        induction n with
        | zero => intro v; rfl
        | succ n ih => intro v; simp only [Ex,ih,mul_zero,sum_const_zero]
      exact hh _ _
  rw [← h0]
  apply Ex_mono_pt
  · intro i b hb
    have h := lawT_lawY_nonneg q P t R i (hp i) (ht i) (hq i) b
    simpa [lawT,show b≤R i by have := mem_range.1 hb; omega] using h
  · intro β hβ
    exact unifPay_nonneg _ _ _ (ht k) (hp k) _

theorem scheduled_suffix_bound (l₃ : List ℕ) (h₃ : L3OK l₃) (H : ℕ) (hH : 45≤H) :
    ∑ k∈Ico 2498 (qsOf l₃).length,unifStage (qSch (qsOf l₃)) (pSch (qsOf l₃))
      (tSch (qsOf l₃)) (rSch (qsOf l₃) H) 0 k ≤
      ((ContRun.contTail 4 massesN momentN + 10^33:ℕ):ℝ)/Wsc := by
  have h := scheduled_remainder l₃ h₃ H hH
  dsimp only at h
  have hq : ∀ i,2≤qSch (qsOf l₃) i := fun i=>(qSch_prime _ (fun p hp=>(qsOf_prime h₃ p hp).1) i).two_le
  have hp : ∀ i,1≤pSch (qsOf l₃) i := by
    intro i
    have hh := (CaseInst.stageP_eq _ (hq i)).1
    change pSch (qsOf l₃) i=qSch (qsOf l₃) i∨pSch (qsOf l₃) i+1=qSch (qsOf l₃) i at hh
    have := hq i
    rcases hh <;> omega
  have ht : ∀ i,tSch (qsOf l₃) i≤pSch (qsOf l₃) i := fun i=>stageT_le _ _ _
  have hz : 0≤∑ k∈range 2498,unifStage (qSch (qsOf l₃)) (pSch (qsOf l₃))
    (tSch (qsOf l₃)) (rSch (qsOf l₃) H) 45 k :=
    sum_nonneg fun k _=>unifStage_nonneg _ _ _ _ _ _ hq hp ht
  linarith

end NDCS.ListInst

