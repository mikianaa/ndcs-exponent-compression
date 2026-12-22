/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the full list certificate `list_fork3` (label `fork`)

This file assembles the kernel run (`N = 2500`, schedule `ns`, `W = 10^42`, `L = 45`) of the list
program for the label `dpRun .fork 3` (Python label `list_fork3` of `no_singleton` in
`verification/experiments/verify_general.py`):

* `value`: `dpValue .fork 3 qsAll schedNs (10^42) 45 = 780591152245252694642220526436719535489649`
  (`max(dp.values())` of `no_singleton`), chaining the segments `NDCS/ListRunFork0.lean`, …,
  `ListRunFork4.lean` (each a chain of kernel-checked chunks of five stages) and the stores
  `NDCS/ListRunStore*.lean`;
* `finite_bound`: the rule bound of `NDCS/ListProgEvalCorr.lean` (`rule_bound_delta0`) on all stages
  `3 ≤ k ≤ 2500`, with the calculation check `probCheck_full` and the corrections of
  `NDCS/ListRunCorrDelta.lean`/`ListRunCorrFifth.lean`: for every admissible assignment, `W` times the
  paper's displayed sum of Section 6.2 over the stages `k ≤ N` is at most
  `942900975140375497464851772941086203838716` (`= max(dp) + extra`);
* `certificate_eq`: adding the certificate's continuation term `tails['ns']['4']` and `EPS = 10^33`
  gives exactly the certificate value `list_fork3 = 961564248161640714264080026273033093944881` of `general17_certificate.json`;
* with the kernel-checked continuation term `contTail 4 massesN momentN = 18054594631681247151333818441952034795137` of
  `NDCS/ListRunTail.lean` (which bounds the cost beyond `N` by `list_tail_bound`) in place of
  `tails['ns']['4']`, the sum is still at most the certificate value (`NDCS/ListRunTotal.lean`).

What is not proved here: that the paper's list cost of Section 6.2 splits into the displayed finite
sum plus the continuation at `4 · 2^{J'}` plus the truncation at `J' ≥ 45` (the mathematical part of
gap 6 and gap 3 of `lean/ROADMAP.md`); this file provides the numeric ingredients.
-/
import NDCS.ListRunFork0
import NDCS.ListRunFork1
import NDCS.ListRunFork2
import NDCS.ListRunFork3
import NDCS.ListRunFork4
import NDCS.ListRunProb
import NDCS.ListRunCorrDelta
import NDCS.ListProgEvalCorr

namespace NDCS

namespace ListProg

namespace Run

namespace ValueFork

open Finset GridCert Eval

/-- **The value of the list program for `list_fork3` on all stages `3 ≤ k ≤ 2500`.** -/
theorem value : dpValue .fork 3 qsAll schedNs (10 ^ 42) 45 = 780591152245252694642220526436719535489649 := by
  unfold dpValue
  rw [numTab_fork, dpGo_eq_run, run_from_zero, Stores.S0_eq,
    show ([((0, 0, 0), 0)] : States) = decStates 1 0 by decide +kernel]
  rw [Fork0.seg, Fork1.seg, Fork2.seg, Fork3.seg, Fork4.seg, qsAll_drop_end]
  decide +kernel

/-- **The finite part of `list_fork3`** (`max(dp) + extra`): binary costs plus `Δ_0`. -/
theorem finite_bound (ρ : ℕ → Role) (cutF : ℕ → ℕ) (hA : Admissible .fork 3 (2 + qsAll.length) ρ cutF) :
    ((10 ^ 42 : ℕ) : ℝ) * (binSum qsAll schedNs 45 .fork ρ cutF +
      ∑ k ∈ Ico 3 (3 + qsAll.length), deltaK qsAll schedNs 45 w0 k) ≤ (942900975140375497464851772941086203838716 : ℝ) := by
  have h := rule_bound_delta0 qsAll schedNs (10 ^ 42) 45 good_qsAll (by norm_num) probCheck_full .fork 3
    ρ cutF hA
  rw [value, Delta.deltaRun_full] at h
  exact h.trans (le_of_eq (by norm_num))

/-- The finite part plus `tails['ns']['4']` and `EPS` is the certificate value `list_fork3`. -/
theorem certificate_eq : (942900975140375497464851772941086203838716 : ℕ) + 18663272021265216799228253331946890106165 + 10 ^ 33 = 961564248161640714264080026273033093944881 := by
  norm_num

end ValueFork

end Run

end ListProg

end NDCS
