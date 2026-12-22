/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the full list certificate `list_star5` (label `star5` (star centred at at least 11))

This file assembles the kernel run (`N = 2500`, schedule `ns`, `W = 10^42`, `L = 45`) of the list
program for the label `dpRun .star 5` (Python label `list_star5` of `no_singleton` in
`verification/experiments/verify_general.py`):

* `value`: `dpValue .star 5 qsAll schedNs (10^42) 45 = 679998167896486790470908596196639261831591`
  (`max(dp.values())` of `no_singleton`), chaining the segments `NDCS/ListRunStar50.lean`, …,
  `ListRunStar54.lean` (each a chain of kernel-checked chunks of five stages) and the stores
  `NDCS/ListRunStore*.lean`;
* `finite_bound`: the rule bound of `NDCS/ListProgEvalCorr.lean` (`rule_bound_delta0`) on all stages
  `3 ≤ k ≤ 2500`, with the calculation check `probCheck_full` and the corrections of
  `NDCS/ListRunCorrDelta.lean`/`ListRunCorrFifth.lean`: for every admissible assignment, `W` times the
  paper's displayed sum of Section 6.2 over the stages `k ≤ N` is at most
  `842307990791609593293539842701005930180658` (`= max(dp) + extra`);
* `certificate_eq`: adding the certificate's continuation term `tails['ns']['4']` and `EPS = 10^33`
  gives exactly the certificate value `list_star5 = 860971263812874810092768096032952820286823` of `general17_certificate.json`;
* with the kernel-checked continuation term `contTail 4 massesN momentN = 18054594631681247151333818441952034795137` of
  `NDCS/ListRunTail.lean` (which bounds the cost beyond `N` by `list_tail_bound`) in place of
  `tails['ns']['4']`, the sum is still at most the certificate value (`NDCS/ListRunTotal.lean`).

What is not proved here: that the paper's list cost of Section 6.2 splits into the displayed finite
sum plus the continuation at `4 · 2^{J'}` plus the truncation at `J' ≥ 45` (the mathematical part of
gap 6 and gap 3 of `lean/ROADMAP.md`); this file provides the numeric ingredients.
-/
import NDCS.ListRunStar50
import NDCS.ListRunStar51
import NDCS.ListRunStar52
import NDCS.ListRunStar53
import NDCS.ListRunStar54
import NDCS.ListRunProb
import NDCS.ListRunCorrDelta
import NDCS.ListProgEvalCorr

namespace NDCS

namespace ListProg

namespace Run

namespace ValueStar5

open Finset GridCert Eval

/-- **The value of the list program for `list_star5` on all stages `3 ≤ k ≤ 2500`.** -/
theorem value : dpValue .star 5 qsAll schedNs (10 ^ 42) 45 = 679998167896486790470908596196639261831591 := by
  unfold dpValue
  rw [numTab_star, dpGo_eq_run, run_from_zero, Stores.S0_eq,
    show ([((0, 0, 0), 0)] : States) = decStates 1 0 by decide +kernel]
  rw [Star50.seg, Star51.seg, Star52.seg, Star53.seg, Star54.seg, qsAll_drop_end]
  decide +kernel

/-- **The finite part of `list_star5`** (`max(dp) + extra`): binary costs plus `Δ_0`. -/
theorem finite_bound (ρ : ℕ → Role) (cutF : ℕ → ℕ) (hA : Admissible .star 5 (2 + qsAll.length) ρ cutF) :
    ((10 ^ 42 : ℕ) : ℝ) * (binSum qsAll schedNs 45 .star ρ cutF +
      ∑ k ∈ Ico 3 (3 + qsAll.length), deltaK qsAll schedNs 45 w0 k) ≤ (842307990791609593293539842701005930180658 : ℝ) := by
  have h := rule_bound_delta0 qsAll schedNs (10 ^ 42) 45 good_qsAll (by norm_num) probCheck_full .star 5
    ρ cutF hA
  rw [value, Delta.deltaRun_full] at h
  exact h.trans (le_of_eq (by norm_num))

/-- The finite part plus `tails['ns']['4']` and `EPS` is the certificate value `list_star5`. -/
theorem certificate_eq : (842307990791609593293539842701005930180658 : ℕ) + 18663272021265216799228253331946890106165 + 10 ^ 33 = 860971263812874810092768096032952820286823 := by
  norm_num

end ValueStar5

end Run

end ListProg

end NDCS
