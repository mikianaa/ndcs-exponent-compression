import NDCS.ListTwoPhaseStage
import NDCS.ListTwoPhaseSchedule

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run ListMath InstOne CaseInst ContRun Assembly Slice Mixed
set_option maxHeartbeats 1500000
set_option maxRecDepth 50000

theorem two_prefix_bound (l₃ : List ℕ) (h₃ : L3OK l₃) (H : ℕ)
    (A c d : ℕ) (hAc : (A=4∧c=0)∨(A=6∧c=1))
    (hd : d<(qsOf l₃).length) (hq17 : 17≤qSch (qsOf l₃) d)
    (hnum : phaseEx A (c+3) (d+3) 24 GridRun.stagePrimes 3 GridCert.delta0≤(14*A:ℝ)*(95/100)) :
    ∑ k∈range 2498,twoCost (qSch (qsOf l₃)) (rSch (qsOf l₃) H) (pSch (qsOf l₃)) (tSch (qsOf l₃))
      (rSch (qsOf l₃) H) c d k≤95/100+2498*40*((momentN:ℝ)/Wsc)/4^24 := by
  let qs := qsOf l₃
  let K := qs.length
  let q := qSch qs
  let P := pSch qs
  let t := tSch qs
  let R := rSch qs H
  let μ : ℝ := (momentN:ℝ)/Wsc
  let C : ℝ := 14*A
  let cost := fun k=>twoCost q R P t R c d k
  have hW : (0:ℝ)<Wsc := by exact_mod_cast Wsc_pos
  have hμ : 0≤μ := div_nonneg (Nat.cast_nonneg _) hW.le
  have hK : 2498≤K := list_qs_length l₃
  have hqp : ∀ i,(q i).Prime := qSch_prime qs (fun p hp=>(qsOf_prime h₃ p hp).1)
  have hq2 : ∀ i,2≤q i := fun i=>(hqp i).two_le
  have hp : ∀ i,1≤P i := by
    intro i
    have hh := (CaseInst.stageP_eq (q i) (hq2 i)).1
    change P i=q i∨P i+1=q i at hh
    have := hq2 i
    omega
  have ht : ∀ i,t i≤P i := fun i=>stageT_le _ _ _
  have hR1 : ∀ i,q i=P i→R i=1 := by intro i hi; simp [R,rSch,q,P,hi]
  have hA : A=4∨A=6 := hAc.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)
  have hc01 : c=0∨c=1 := hAc.elim (fun h=>Or.inl h.2) (fun h=>Or.inr h.2)
  have hApos : 0<A := by omega
  have hC : 0<C := by unfold C; positivity
  have ⟨h0,h1⟩ := schedule_first_two l₃
  have ⟨_,h13⟩ := schedule_small_indices l₃
  have hd4 : 4≤d := by
    by_contra h
    have hqD : q d≤q 3 := by
      rcases lt_or_eq_of_le (show d≤3 by omega) with hlt|he
      · exact (qSch_lt qs (qsOf_sorted h₃) d 3 hd (by omega) hlt).le
      · rw [he]
    change q 3=13 at h13
    change 17≤q d at hq17
    omega
  have hcd : c<d := by omega
  have ⟨hr0,hr1,ha0,ha1⟩ := schedule_first_two_params l₃ H
  have he : R c=1 := by
    rcases hc01 with he|he
    · rw [he]; exact hr0
    · rw [he]; exact hr1
  have ha : aq q (deltaS P t) c=1/(A:ℝ) := by
    rcases hAc with ⟨hA,hc⟩|⟨hA,hc⟩
    · rw [hA,hc]; simpa using ha0
    · rw [hA,hc]; simpa using ha1
  have had := schedule_centre_prob l₃ h₃ d hd hq17
  have hfirst : ∀ k<2498,C*cost k≤phaseStageSch l₃ A c d 24 k+C*40*μ/4^24 := by
    intro k hk
    have hm : ∀ M,∑ j∈range M,iterConv (fullLaw q P t) k j*8^j≤μ := by
      intro M
      change _≤(momentN:ℝ)/Wsc
      rw [schedule_full_law l₃ k hk.le,le_div_iff₀ hW,mul_comm]
      exact prefix_full_moment k M hk.le
    exact two_stage_phase_bound q R P t R A c d k hA hcd he ha hq17 had hq2 hp ht hR1 μ hμ hm
  have hsum := sum_le_sum (s:=range 2498) (fun k hk=>hfirst k (mem_range.1 hk))
  rw [← mul_sum,sum_add_distrib,← phaseEx_schedule l₃ A c d 24] at hsum
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  have hnum' : phaseEx A (c+3) (d+3) 24 GridRun.stagePrimes 3 GridCert.delta0≤C*(95/100) := hnum
  change ∑ k∈range 2498,cost k≤_
  have herr : 2498*(C*40*μ/4^24)=C*(2498*40*μ/4^24) := by ring
  rw [herr] at hsum
  have hmul : C*(∑ k∈range 2498,cost k)≤C*(95/100+2498*40*μ/4^24) := by
    rw [mul_add]
    exact hsum.trans (add_le_add hnum' le_rfl)
  exact le_of_mul_le_mul_left hmul hC

end NDCS.ListInst

