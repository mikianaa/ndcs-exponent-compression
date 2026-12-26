/- Adapted from upstream NDCS.GridCert, copyright (c) 2026 Yu Hashimoto (MIT).
   Unlike the upstream prime-power schedule this program uses the exact binary law
   at every stage. The input is explicit (2t, 2(q-t)) pairs, so skipped primes are
   removed before evaluation and never enter the law. -/
import NDCS.GridCert

namespace NDCSGeneral
namespace SquarefreeGrid

open NDCS CertStep GridCert Finset

/-- One explicit binary stage: (twice threshold, twice q minus threshold). -/
abbrev Stage := ℕ × ℕ

def run (rows : List Row) : List Stage → List ℕ → ℕ → List ℕ × ℕ
  | [], u, a => (u,a)
  | (t,d)::ss, u, a =>
    force (rowsCost u t d rows a) fun b =>
      run rows ss (strictList (step u 1 1 d 1)) b

/-- Exact truncated charge, with masses on the same retained indices. -/
noncomputable def exactRun (rows : List Row) (L : ℕ) :
    List Stage → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | (t,d)::ss, v =>
    rowsExactOn rows t d (range L) v +
      exactRun rows L ss (conv (binPt ((2 : ℝ) / d)) v)

/-- Every binary stage has denominator at least 2, so it is a probability
    distribution. The integer program dominates the exact truncated sum. -/
theorem run_sound (rows : List Row) :
    ∀ (ss : List Stage) (u : List ℕ) (acc : ℕ) (v : ℕ → ℝ),
      (∀ s ∈ ss, 2 ≤ s.2) →
      (∀ i < u.length, v i ≤ u.getD i 0) →
      (acc : ℝ) + exactRun rows u.length ss v ≤ ((run rows ss u acc).2 : ℝ)
  | [], _, _, _, _, _ => by simp [run, exactRun]
  | (t,d)::ss, u, acc, v, hs, hv => by
    have hd : 2 ≤ d := hs (t,d) List.mem_cons_self
    have hd0 : 0 < d := by omega
    have hss : ∀ s ∈ ss, 2 ≤ s.2 := fun s h => hs s (List.mem_cons_of_mem _ h)
    simp only [run, exactRun, force_eq]
    set u' := strictList (step u 1 1 d 1)
    have hlen : u'.length = u.length := by simp [u', strictList_eq, step_length]
    have hv' : ∀ i < u'.length, conv (binPt ((2 : ℝ) / d)) v i ≤ u'.getD i 0 := by
      intro i hi
      rw [hlen] at hi
      have h := step_one_dominates 1 1 d (by simpa using hd0) (by simpa using hd) u v hv i hi
      simpa [u', strictList_eq] using h
    have ih := run_sound rows ss u' (rowsCost u t d rows acc) _ hss hv'
    have hc := rowsCost_sound u v hv t d hd0 rows acc
    rw [hlen] at ih
    linarith

theorem exactRun_smul (rows : List Row) (L : ℕ) (c : ℝ) :
    ∀ (ss : List Stage) (v : ℕ → ℝ),
      exactRun rows L ss (fun j => c * v j) = c * exactRun rows L ss v
  | [], _ => by simp [exactRun]
  | (t,d)::ss, v => by
    simp only [exactRun, rowsExactOn_smul]
    have h : conv (binPt ((2 : ℝ) / d)) (fun j => c * v j) =
        fun j => c * conv (binPt ((2 : ℝ) / d)) v j := by
      funext j
      exact conv_smul _ _ _ _
    rw [h, exactRun_smul rows L c ss]
    ring

/-- Soundness for a positive scale and a point mass at zero, before tail
    addition and division by the total row weight. -/
theorem initial_sound (rows : List Row) (W L : ℕ) (hL : 1 ≤ L)
    (ss : List Stage) (hs : ∀ s ∈ ss, 2 ≤ s.2) :
    (W : ℝ) * exactRun rows L ss delta0 ≤ ((run rows ss (initial W L) 0).2 : ℝ) := by
  have h := run_sound rows ss (initial W L) 0 (fun j => (W : ℝ) * delta0 j) hs
    (by
      intro i hi
      cases i with
      | zero => simp [initial, delta0]
      | succ i =>
        simp only [delta0, if_neg (Nat.succ_ne_zero i), mul_zero]
        exact Nat.cast_nonneg _)
  rw [initial_length W L hL, exactRun_smul] at h
  simpa using h

/-- Concatenation enables kernel-checked chunks without reevaluation of
    already checked prefixes. -/
theorem run_append (rows : List Row) :
    ∀ (xs ys : List Stage) (u : List ℕ) (a : ℕ),
      run rows (xs ++ ys) u a = run rows ys (run rows xs u a).1 (run rows xs u a).2
  | [], _, _, _ => rfl
  | (t,d)::xs, ys, u, a => by
    simp only [List.cons_append, run, force_eq]
    exact run_append rows xs ys _ _

end SquarefreeGrid
end NDCSGeneral
