import NDCS.ListRunTotal
import NDCS.GridChain

namespace NDCS.ListInst
open Finset GridRun GridChain ListProg ListProg.Run ContRun GridCert CertStep
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000
set_option autoImplicit false

/-- The moment update in the truncation program does not depend on the accumulated cost. -/
theorem truncGo_first_indep (S S' L L' W : ℕ) (skip T : List ℕ) :
    ∀ (qs : List ℕ) (k m a a' : ℕ),
      (truncGo S L W skip T qs k m a).1=(truncGo S' L' W skip T qs k m a').1
  | [], _, _, _, _ => rfl
  | q::qs,k,m,a,a' => by
    simp only [truncGo]
    split_ifs with h
    · exact truncGo_first_indep S S' L L' W skip T qs (k+1) m a a'
    · simp only [force_eq]
      exact truncGo_first_indep S S' L L' W skip T qs (k+1) _ _ _

theorem list_moment_full (M : ℕ) :
    ((10^42:ℕ):ℝ) * ∑ j ∈ range M, fLaw qsAll schedNs 3 2498 j * 8^j ≤ momentN := by
  have hq3 : ∀ q∈qsAll,3≤q := by rw [qsAll_eq]; exact stagePrimes_ge
  have h := truncGo_moment qsAll schedNs good_qsAll hq3 (10^42) M (by norm_num) qsAll 3
    (10^42) 0 le_rfl rfl (by
      by_cases hM : M=0
      · simp [hM]
      · rw [show 3-3=0 from rfl,fLaw,sum_eq_single 0 (fun j _ hj=>by simp [ListProg.delta0,hj])
          (by simp; omega)]
        simp [ListProg.delta0])
  rw [qsAll_length,show 3-3+2498=2498 from rfl] at h
  -- The stage list is qsAll, definitionally the same list as the numerical run.
  have hm : (((GridRun.truncGo 0 45 (10^42) [] schedNs qsAll 3 (10^42) 0).1 : ℕ) : ℝ) = (momentN : ℝ) := congrArg (fun n : ℕ => (n : ℝ)) momentN_eq
  have hh := truncGo_first_indep 0 0 M 45 (10^42) [] schedNs qsAll 3 (10^42) 0 0
  exact h.trans (le_of_eq ((congrArg (fun n : ℕ => (n : ℝ)) hh).trans hm))

/-- The extra cutoff and continuation loss fits the published EPS. -/
theorem list_eps_numeric :
    (GridRun.truncGo 8 45 (10^42) [] schedNs qsAll 3 (10^42) 0).2 +
      GridChain.postBound 4 massesN momentN - ContRun.contTail 4 massesN momentN ≤ 10^33 := by
  decide +kernel

end NDCS.ListInst

