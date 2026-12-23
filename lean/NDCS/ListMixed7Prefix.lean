import NDCS.ListMixed7Schedule

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

noncomputable def sevenCostSch (l₃ : List ℕ) (H : ℕ) (s : ℕ→Bool) (i : ℕ) : ℝ :=
  let q := qSch (qsOf l₃)
  let P := pSch (qsOf l₃)
  let t := tSch (qsOf l₃)
  let R := skipR (rSch (qsOf l₃) H) 1
  if i=1 then 0 else 5*affineCost q P t R 1 0 i+
    affineCost q P t R 5 (if s (q i) then 0 else 4) i

theorem seven_prefix_from_rows (l₃ : List ℕ) (h₃ : L3OK l₃) (H : ℕ) (s : ℕ→Bool)
    (B D : ℝ) (hnum : ∀ M≥45,∑ i∈range 2498,sevenStageSch l₃ s M i≤6*B+D) :
    (∑ i∈range 2498,sevenCostSch l₃ H s i)-D≤6*B := by
  let qs := qsOf l₃
  let q := qSch qs
  let P := pSch qs
  let t := tSch qs
  let R := rSch qs H
  let N := fun i=>1+∑ j∈range i,skipR R 1 j
  let r := fun i=>if s (q i) then 0 else 4
  let E := fun i=>if i=1 then 0 else
    5*phi (P i) (t i) (1*2^(N i)-(0:ℝ))+
      phi (P i) (t i) (5*2^(N i)-(r i:ℝ))
  let v := fun i=>iterConv (skipLaw q P t 1) i
  have hqp : ∀ i,(q i).Prime := qSch_prime qs (fun p hp=>(qsOf_prime h₃ p hp).1)
  have hq2 : ∀ i,2≤q i := fun i=>(hqp i).two_le
  have hp : ∀ i,1≤P i := by
    intro i
    have hh := (CaseInst.stageP_eq (q i) (hq2 i)).1
    change P i=q i∨P i+1=q i at hh
    have := hq2 i;omega
  have ht : ∀ i,t i≤P i := fun i=>stageT_le _ _ _
  have hR1 : ∀ i,q i=P i→R i=1 := by intro i hi; simp [R,rSch,q,P,hi]
  have hE : ∀ i,0≤E i := by
    intro i
    unfold E
    split_ifs
    · exact le_rfl
    · exact add_nonneg (mul_nonneg (by norm_num) (phi_nonneg _ _ (den_pos _ _ (hp i) (ht i)) _))
        (phi_nonneg _ _ (den_pos _ _ (hp i) (ht i)) _)
  let M₀ := max 45 ((range 2498).sup N)
  apply le_of_vanish _ _ 1 (fun M=>∑ i∈range 2498,surv (v i) M*E i) (by norm_num)
    (vanish_sum 2498 (fun i=>surv (v i)) E hE (fun i _=>skipLaw_vanish q P t 1 i hq2 hp ht)) M₀
  intro M hM
  have hM45 : 45≤M := (le_max_left _ _).trans hM
  have hMN : ∀ i∈range 2498,N i≤M := fun i hi=>(Finset.le_sup hi).trans ((le_max_right _ _).trans hM)
  have hstage : ∀ i∈range 2498,sevenCostSch l₃ H s i≤sevenStageSch l₃ s M i+surv (v i) M*E i := by
    intro i hi
    by_cases hc : i=1
    · simp [sevenCostSch,sevenStageSch,E,hc]
    · have hN : ∑ j∈range i,skipR R 1 j<N i := by unfold N;omega
      have h0 := skipAffine_partial q P t R 1 i 1 0 (N i) M hq2 hp ht hR1 hN (hMN i hi)
      have h5 := skipAffine_partial q P t R 1 i 5 (r i) (N i) M hq2 hp ht hR1 hN (hMN i hi)
      simp only [sevenCostSch,sevenStageSch,E,hc,if_false]
      have hr : (r i:ℝ)=(if s (q i) then 0 else 4) := by unfold r;split_ifs <;> norm_num
      rw [← hr]
      change 5*affineCost q P t (skipR R 1) 1 0 i+affineCost q P t (skipR R 1) 5 (r i) i≤
        5*(∑ j∈range M,v i j*rowPhi (t i) (2*P i-t i) 0 1 j)+
        (∑ j∈range M,v i j*rowPhi (t i) (2*P i-t i) (r i) 5 j)+surv (v i) M*_
      change _≤(∑ j∈range M,v i j*rowPhi (t i) (2*P i-t i) 0 1 j)+surv (v i) M*_ at h0
      change _≤(∑ j∈range M,v i j*rowPhi (t i) (2*P i-t i) (r i) 5 j)+surv (v i) M*_ at h5
      norm_num at h0 h5 ⊢
      linarith
  have hs := sum_le_sum hstage
  rw [sum_add_distrib] at hs
  have hn := hnum M hM45
  linarith

theorem seven_cap_prefix (l₃ : List ℕ) (h₃ : L3OK l₃) (H : ℕ) (Q : Finset ℕ) (hQ : Q.card≤4) :
    ∑ i∈range 2498,sevenCostSch l₃ H (fun q=>decide (q∈Q)) i≤6*(723/1000) := by
  have h := seven_prefix_from_rows l₃ h₃ H (fun q=>decide (q∈Q)) (723/1000) 0 (by
    intro M hM
    have hh := mixed7_cap_numerical Q hQ M hM
    rw [capSeven_schedule l₃ h₃ Q M] at hh
    linarith)
  simpa using h

end NDCS.ListInst



