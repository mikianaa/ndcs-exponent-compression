import NDCS.ListCriterionActual
import NDCS.GridBridgeDom
import NDCS.ListMathLaw

namespace NDCS.ListInst
open Finset GridCase GridBridge ListMath ListProg CertStep
set_option maxHeartbeats 2500000

theorem lawT_eq_piTr (qs0 T : List ℕ) (q P t R : ℕ → ℕ) (H i : ℕ)
    (hH : 2 ≤ H) (hq : 2 ≤ q i) (hP : 1 ≤ P i) (ht : t i ≤ P i)
    (hqa : q i = qAt qs0 (i+3)) (hPa : P i = PAt qs0 (i+3))
    (hta : t i = tAt qs0 T (i+3))
    (hR : R i = if q i = P i then 1 else H) :
    lawT (lawY q P t R) R i = piTr qs0 T H (i+3) := by
  funext b
  have hd : dAt qs0 T (i+3) = 2 * P i - t i := by simp [dAt, ← hPa, ← hta]
  have hsurv : ∀ j, surv (lawT (lawY q P t R) R i) j =
      if j ≤ H then surv (lawPt (q i) (P i) (2 * P i - t i)) j else 0 := by
    intro j
    rw [surv_lawT_lawY q P t R i hP ht (by omega), surv_lawPt, hR]
    by_cases h : q i = P i
    · simp only [if_pos h]
      by_cases hj : j ≤ 1
      · simp [hj,show j ≤ H by omega]
      · simp [hj]
    · simp [h]
  rw [mass_eq (lawT (lawY q P t R) R i) b, hsurv, hsurv]
  unfold piTr
  rw [← hqa, ← hPa, hd]
  by_cases hb : b < H
  · rw [if_pos hb, if_pos (by omega : b ≤ H), if_pos (by omega : b+1 ≤ H), ← mass_eq]
  · rw [if_neg hb]
    by_cases he : b = H
    · subst b
      rw [if_pos rfl, if_pos le_rfl, if_neg (by omega : ¬ H+1 ≤ H),sub_zero]
      rfl
    · rw [if_neg he, if_neg (by omega : ¬ b ≤ H), if_neg (by omega : ¬ b+1 ≤ H)]
      ring

theorem ex_eq_EY_shift (π : ℕ → ℕ → ℝ) (R : ℕ → ℕ) (π' : ℕ → ℕ → ℝ)
    (H : ℕ) (hR : ∀ i, R i ≤ H)
     :
    ∀ k (hπ : ∀ i < k, lawT π R i = π' (i+3)) (f : (ℕ → ℝ) → ℝ) (z : ℕ → ℕ),
      Ex π (fun i => R i + 1) (fun _ y => (2:ℝ)^y) k f (fun i => (2:ℝ)^z (i+3)) =
      EY π' (H+1) (revPos 3 k) (fun y => f (fun i => (2:ℝ)^y (i+3))) z := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro hπ f z
    have hRk := hR k
    have hπk := hπ k (Nat.lt_succ_self _)
    rw [revPos_succ, EY_cons]
    simp only [Ex]
    have hsum : (∑ b ∈ range (R k+1), π' (3+k) b * EY π' (H+1) (revPos 3 k) (fun y => f (fun i => (2:ℝ)^y (i+3))) (Function.update z (3+k) b)) =
        ∑ b ∈ range (H+1), π' (3+k) b * EY π' (H+1) (revPos 3 k) (fun y => f (fun i => (2:ℝ)^y (i+3))) (Function.update z (3+k) b) := by
      apply sum_subset (range_subset_range.2 (by omega : R k+1 ≤ H+1))
      intro b hb hbr
      have hbR : ¬ b ≤ R k := by simp at hbr; omega
      have hh := congrFun hπk b
      have hz : π' (3+k) b=0 := by simpa [lawT,hbR,Nat.add_comm] using hh.symm
      simp [hz]
    rw [← hsum]
    · apply sum_congr rfl
      intro b hb
      have hbR := mem_range.1 hb
      have eqp : π' (3+k) b = π k b := by
        have hh := congrFun hπk b
        simpa [lawT,show b≤R k by omega,Nat.add_comm] using hh.symm
      rw [eqp]
      congr 1
      rw [← ih (fun i hi => hπ i (by omega))]
      congr 1
      funext j
      by_cases hj : j=k
      · subst j; rw [Function.update_self]; rw [show k+3=3+k by omega, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne (by omega : j+3 ≠ 3+k)]

end NDCS.ListInst

