import NDCS.ListCentreStage
import NDCS.ListHeavyNumeric
import NDCS.ListSuffix
import NDCS.ListFamilyContra
import NDCS.ListHybridActual

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

theorem cst_rect_le (t d h G M : ℕ) (v : ℕ→ℝ) (hv : ∀ j,0≤v j) :
    ∑ g∈range G,geom g * ∑ j∈range M,v j*rowPhi t d 0 h (g+j) ≤
    cst (G+M) t d h (conv geom v) := by
  unfold cst
  rw [GridCase.conv_sum]
  have houter : ∑ g∈range G,geom g * ∑ j∈range M,v j*rowPhi t d 0 h (g+j) ≤
      ∑ g∈range G,geom g * ∑ j∈range (G+M-g),v j*rowPhi t d 0 h (g+j) := by
    apply sum_le_sum
    intro g hg
    apply mul_le_mul_of_nonneg_left _ (geom_nonneg _)
    apply sum_le_sum_of_subset_of_nonneg
    · apply range_mono; have := mem_range.1 hg; omega
    · intro j _ _; exact mul_nonneg (hv _) (rowPhi_nonneg _ _ _ _ _)
  refine houter.trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · apply range_mono; omega
  · intro g _ _
    exact mul_nonneg (geom_nonneg _) (sum_nonneg fun j _=>mul_nonneg (hv _) (rowPhi_nonneg _ _ _ _ _))

theorem schedule_full_law (l₃ : List ℕ) :
    ∀ k≤2498, iterConv (fullLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃))) k =
      fLaw qsAll schedNs 3 k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [iterConv,fLaw,ih (by omega)]
    congr 1
    have hq := qSch_prefix l₃ k (by omega)
    unfold fullLaw tSch pSch dAt tAt
    rw [hq,show k+3=3+k by omega]
    rfl

theorem ordCost_nonneg (q P t R : ℕ→ℕ) (h : ℝ) (k : ℕ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) :
    0≤ordCost q P t R h k := by
  unfold ordCost
  have hzero : ∀ n v,Ex (lawY q P t R) (fun i=>R i+1) (fun _ y=>(2:ℝ)^y) n (fun _=>0) v=0 := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih => intro v; simp only [Ex,ih,mul_zero,sum_const_zero]
  rw [← hzero k (fun _=>1)]
  apply Ex_mono_pt
  · intro i b hb
    have hh := lawT_lawY_nonneg q P t R i (hp i) (ht i) (hq i) b
    simpa [lawT,show b≤R i by have := mem_range.1 hb; omega] using hh
  · intro β _
    exact phi_nonneg _ _ (den_pos _ _ (hp k) (ht k)) _

theorem centreGeom_vanish : Vanish (fun G=>surv (centreMass (1/14)) (G+1)) := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨N,fun j hj=>?_⟩
  change surv (centreMass (1/14)) (j+1)≤ε
  rw [centreMass_surv,if_neg (by omega),Nat.add_sub_cancel]
  have hjR : (N:ℝ)≤j := by exact_mod_cast hj
  have hpow : (j:ℝ)+1≤17^j := by
    have hh : j+1≤17^j := (Nat.lt_two_pow_self (n:=j)).trans_le (Nat.pow_le_pow_left (by decide) _)
    exact_mod_cast hh
  have hpos : (0:ℝ)<17^j := by positivity
  rw [div_le_iff₀ hpos]
  have hN' : 1<ε*N := by have hh := (div_lt_iff₀ hε).1 hN; linarith [show (N:ℝ)*ε=ε*N by ring]
  nlinarith [mul_le_mul_of_nonneg_left hjR hε.le,mul_le_mul_of_nonneg_left hpow hε.le]

end NDCS.ListInst

