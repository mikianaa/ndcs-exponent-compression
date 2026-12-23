import NDCS.ListTwoMoment

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

/-- The pointwise finite row bound, using only the third moment of the ordinary law. -/
theorem two_stage_phase_bound (q e P t R : ℕ→ℕ) (A c d k : ℕ)
    (hA : A=4∨A=6) (hcd : c<d) (he : e c=1)
    (ha : aq q (deltaS P t) c=1/(A:ℝ)) (hd : 17≤q d) (had : aq q (deltaS P t) d≤1/14)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i)
    (hR1 : ∀ i,q i=P i→R i=1) (μ : ℝ) (hμ : 0≤μ)
    (hm : ∀ M,∑ j∈range M,iterConv (fullLaw q P t) k j*8^j≤μ) :
    (14*A:ℝ)*twoCost q e P t R c d k ≤
      mrowsEx (phaseRows A (c+3) (d+3) (k+3)) 24 (t k) (2*P k-t k) (iterConv (skipLaw q P t c) k)+
      (14*A:ℝ)*40*μ/4^24 := by
  let v := iterConv (skipLaw q P t c) k
  let D := 2*P k-t k
  have h1 := skipOrdCost_moment_L q P t R c k 1 24 hq hp ht hR1 μ hm
  have h2 := skipOrdCost_moment_L q P t R c k 2 24 hq hp ht hR1 μ hm
  have h3 := skipOrdCost_moment_L q P t R c k 3 24 hq hp ht hR1 μ hm
  have h6 := skipOrdCost_moment_L q P t R c k 6 24 hq hp ht hR1 μ hm
  by_cases hkc : k≤c
  · rw [two_before q e P t R c d k hcd hkc,ordCost_skip_before q P t R c k _ hkc]
    unfold phaseRows phaseBeforeRows
    rw [if_pos (by omega : k+3<d+3)]
    by_cases hlt : k<c
    · rw [if_neg (by omega : c≠k),if_pos (by omega : k+3<c+3)]
      rcases hA with rfl|rfl <;> norm_num [mrowsEx,shiftN] at ⊢ h1 <;> linarith
    · have heq : c=k := by omega
      rw [if_pos heq,if_neg (by omega : ¬k+3<c+3),if_pos (by omega : k+3=c+3)]
      rcases hA with rfl|rfl <;> norm_num [mrowsEx,shiftN] at ⊢ h2 <;> linarith
  · have hck : c<k := by omega
    rw [two_after_small_eq q e P t R c d k hcd hck he hq hp ht,ha]
    unfold phaseRows
    by_cases hkd : k<d
    · rw [if_pos (by omega : k+3<d+3),if_neg (by omega : d≠k),if_neg (by omega : d≠k),
        oneThree_before q e P t _ d k 1 hkd.le,oneThree_before q e P t _ d k 3 hkd.le]
      unfold phaseBeforeRows
      rw [if_neg (by omega : ¬k+3<c+3),if_neg (by omega : k+3≠c+3)]
      rcases hA with rfl|rfl <;> norm_num [mrowsEx,shiftN] at ⊢ h1 h3 <;> linarith
    · by_cases hke : k=d
      · rw [if_neg (by omega : ¬k+3<d+3),if_pos (by omega : k+3=d+3),if_pos hke.symm,if_pos hke.symm,
          oneThree_before q e P t _ d k 2 (by omega),oneThree_before q e P t _ d k 6 (by omega)]
        rcases hA with rfl|rfl <;> norm_num [phaseAtRows,mrowsEx,shiftN] at ⊢ h2 h6 <;> linarith
      · have hdk : d<k := by omega
        rw [if_neg (by omega : ¬k+3<d+3),if_neg (by omega : k+3≠d+3),if_neg (by omega : d≠k),if_neg (by omega : d≠k)]
        have h₁ := oneThree_after_cst q e P t R c d k 1 24 hdk hq hp ht hR1 hd had μ hμ hm
        have h₃ := oneThree_after_cst q e P t R c d k 3 24 hdk hq hp ht hR1 hd had μ hμ hm
        rcases hA with rfl|rfl <;> norm_num [phaseAfterRows,mrowsEx,shiftN] at ⊢ h₁ h₃ <;> linarith

end NDCS.ListInst

