/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the full list certificate `list_triangle3` (label `triangle`)

This file assembles the kernel run (`N = 2500`, schedule `ns`, `W = 10^42`, `L = 45`) of the list
program for the label `dpRun .triangle 3` (Python label `list_triangle3` of `no_singleton` in
`verification/experiments/verify_general.py`):

* `value`: `dpValue .triangle 3 qsAll schedNs (10^42) 45 = 652045767104203566228503427411726032532428`
  (`max(dp.values())` of `no_singleton`), chaining the segments `NDCS/ListRunTriangle0.lean`, …,
  `ListRunTriangle4.lean` (each a chain of kernel-checked chunks of five stages) and the stores
  `NDCS/ListRunStore*.lean`;
* `finite_bound`: the rule bound of `NDCS/ListProgEvalCorr.lean` (`rule_bound_delta0`) on all stages
  `3 ≤ k ≤ 2500`, with the calculation check `probCheck_full` and the corrections of
  `NDCS/ListRunCorrDelta.lean`/`ListRunCorrFifth.lean`: for every admissible assignment, `W` times the
  paper's displayed sum of Section 6.2 over the stages `k ≤ N` is at most
  `814355589999326369051134673916092700881495` (`= max(dp) + extra`);
* `certificate_eq`: adding the certificate's continuation term `tails['ns']['4']` and `EPS = 10^33`
  gives exactly the certificate value `list_triangle3 = 833018863020591585850362927248039590987660` of `general17_certificate.json`;
* with the kernel-checked continuation term `contTail 4 massesN momentN = 18054594631681247151333818441952034795137` of
  `NDCS/ListRunTail.lean` (which bounds the cost beyond `N` by `list_tail_bound`) in place of
  `tails['ns']['4']`, the sum is still at most the certificate value (`NDCS/ListRunTotal.lean`).

What is not proved here: that the paper's list cost of Section 6.2 splits into the displayed finite
sum plus the continuation at `4 · 2^{J'}` plus the truncation at `J' ≥ 45` (the mathematical part of
gap 6 and gap 3 of `lean/ROADMAP.md`); this file provides the numeric ingredients.
-/
import NDCS.ListRunTriangle0
import NDCS.ListRunTriangle1
import NDCS.ListRunTriangle2
import NDCS.ListRunTriangle3
import NDCS.ListRunTriangle4
import NDCS.ListRunProb
import NDCS.ListRunCorrDelta
import NDCS.ListProgEvalCorr

namespace NDCS

namespace ListProg

namespace Run

namespace ValueTriangle

open Finset GridCert Eval

/-- **The value of the list program for `list_triangle3` on all stages `3 ≤ k ≤ 2500`.** -/
theorem value : dpValue .triangle 3 qsAll schedNs (10 ^ 42) 45 = 652045767104203566228503427411726032532428 := by
  unfold dpValue
  rw [numTab_triangle, dpGo_eq_run, run_from_zero, Stores.S0_eq,
    show ([((0, 0, 0), 0)] : States) = decStates 1 0 by decide +kernel]
  rw [Triangle0.seg, Triangle1.seg, Triangle2.seg, Triangle3.seg, Triangle4.seg, qsAll_drop_end]
  decide +kernel

/-- **The finite part of `list_triangle3`** (`max(dp) + extra`): binary costs plus `Δ_0`. -/
theorem finite_bound (ρ : ℕ → Role) (cutF : ℕ → ℕ) (hA : Admissible .triangle 3 (2 + qsAll.length) ρ cutF) :
    ((10 ^ 42 : ℕ) : ℝ) * (binSum qsAll schedNs 45 .triangle ρ cutF +
      ∑ k ∈ Ico 3 (3 + qsAll.length), deltaK qsAll schedNs 45 w0 k) ≤ (814355589999326369051134673916092700881495 : ℝ) := by
  have h := rule_bound_delta0 qsAll schedNs (10 ^ 42) 45 good_qsAll (by norm_num) probCheck_full .triangle 3
    ρ cutF hA
  rw [value, Delta.deltaRun_full] at h
  exact h.trans (le_of_eq (by norm_num))

/-- The finite part plus `tails['ns']['4']` and `EPS` is the certificate value `list_triangle3`. -/
theorem certificate_eq : (814355589999326369051134673916092700881495 : ℕ) + 18663272021265216799228253331946890106165 + 10 ^ 33 = 833018863020591585850362927248039590987660 := by
  norm_num

end ValueTriangle

end Run

end ListProg

end NDCS
