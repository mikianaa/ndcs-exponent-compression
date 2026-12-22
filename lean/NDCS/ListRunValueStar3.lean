/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the full list certificate `list_star3` (label `star3` (star centred at 5))

This file assembles the kernel run (`N = 2500`, schedule `ns`, `W = 10^42`, `L = 45`) of the list
program for the label `dpRun .star 3` (Python label `list_star3` of `no_singleton` in
`verification/experiments/verify_general.py`):

* `value`: `dpValue .star 3 qsAll schedNs (10^42) 45 = 823407276459556373094690209761121559324987`
  (`max(dp.values())` of `no_singleton`), chaining the segments `NDCS/ListRunStar30.lean`, …,
  `ListRunStar34.lean` (each a chain of kernel-checked chunks of five stages) and the stores
  `NDCS/ListRunStore*.lean`;
* `finite_bound`: the rule bound of `NDCS/ListProgEvalCorr.lean` (`rule_bound_star5`) on all stages
  `3 ≤ k ≤ 2500`, with the calculation check `probCheck_full` and the corrections of
  `NDCS/ListRunCorrDelta.lean`/`ListRunCorrFifth.lean`: for every admissible assignment, `W` times the
  paper's displayed sum of Section 6.2 over the stages `k ≤ N` is at most
  `971021413551790680813521910213374429191002` (`= max(dp) + extra - star5gain`);
* `certificate_eq`: adding the certificate's continuation term `tails['ns']['4']` and `EPS = 10^33`
  gives exactly the certificate value `list_star3 = 989684686573055897612750163545321319297167` of `general17_certificate.json`;
* with the kernel-checked continuation term `contTail 4 massesN momentN = 18054594631681247151333818441952034795137` of
  `NDCS/ListRunTail.lean` (which bounds the cost beyond `N` by `list_tail_bound`) in place of
  `tails['ns']['4']`, the sum is still at most the certificate value (`NDCS/ListRunTotal.lean`).

What is not proved here: that the paper's list cost of Section 6.2 splits into the displayed finite
sum plus the continuation at `4 · 2^{J'}` plus the truncation at `J' ≥ 45` (the mathematical part of
gap 6 and gap 3 of `lean/ROADMAP.md`); this file provides the numeric ingredients.
-/
import NDCS.ListRunStar30
import NDCS.ListRunStar31
import NDCS.ListRunStar32
import NDCS.ListRunStar33
import NDCS.ListRunStar34
import NDCS.ListRunProb
import NDCS.ListRunCorrDelta
import NDCS.ListProgEvalCorr
import NDCS.ListRunCorrFifth

namespace NDCS

namespace ListProg

namespace Run

namespace ValueStar3

open Finset GridCert Eval

/-- **The value of the list program for `list_star3` on all stages `3 ≤ k ≤ 2500`.** -/
theorem value : dpValue .star 3 qsAll schedNs (10 ^ 42) 45 = 823407276459556373094690209761121559324987 := by
  unfold dpValue
  rw [numTab_star, dpGo_eq_run, run_from_zero, Stores.S0_eq,
    show ([((0, 0, 0), 0)] : States) = decStates 1 0 by decide +kernel]
  rw [Star30.seg, Star31.seg, Star32.seg, Star33.seg, Star34.seg, qsAll_drop_end]
  decide +kernel

/-- **The finite part of `list_star3`** (`max(dp) + extra - star5gain`). -/
theorem finite_bound (ρ : ℕ → Role) (cutF : ℕ → ℕ) (hA : Admissible .star 3 (2 + qsAll.length) ρ cutF) :
    ((10 ^ 42 : ℕ) : ℝ) * (binSum qsAll schedNs 45 .star ρ cutF +
      ∑ k ∈ Ico 3 (3 + qsAll.length), deltaK qsAll schedNs 45 w0 k -
      ∑ k ∈ Ico 4 (3 + qsAll.length), g5K qsAll schedNs 45 k) ≤ (971021413551790680813521910213374429191002 : ℝ) := by
  have h := rule_bound_star5 qsAll schedNs (10 ^ 42) 45 good_qsAll qsAll_ne (by norm_num) probCheck_full 3
    ρ cutF hA
  rw [value, Delta.deltaRun_full, Fifth.star5gain_full] at h
  exact h.trans (le_of_eq (by norm_num))

/-- The finite part plus `tails['ns']['4']` and `EPS` is the certificate value `list_star3`. -/
theorem certificate_eq : (971021413551790680813521910213374429191002 : ℕ) + 18663272021265216799228253331946890106165 + 10 ^ 33 = 989684686573055897612750163545321319297167 := by
  norm_num

end ValueStar3

end Run

end ListProg

end NDCS
