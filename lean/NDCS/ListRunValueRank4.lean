/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the full list certificate `list_rank43` (label `rank4`)

This file assembles the kernel run (`N = 2500`, schedule `ns`, `W = 10^42`, `L = 45`) of the list
program for the label `dpRun .rank4 3` (Python label `list_rank43` of `no_singleton` in
`verification/experiments/verify_general.py`):

* `value`: `dpValue .rank4 3 qsAll schedNs (10^42) 45 = 596332410016268538399852073636952093206110`
  (`max(dp.values())` of `no_singleton`), chaining the segments `NDCS/ListRunRank40.lean`, …,
  `ListRunRank44.lean` (each a chain of kernel-checked chunks of five stages) and the stores
  `NDCS/ListRunStore*.lean`;
* `finite_bound`: the rule bound of `NDCS/ListProgEvalCorr.lean` (`rule_bound_delta1`) on all stages
  `3 ≤ k ≤ 2500`, with the calculation check `probCheck_full` and the corrections of
  `NDCS/ListRunCorrDelta.lean`/`ListRunCorrFifth.lean`: for every admissible assignment, `W` times the
  paper's displayed sum of Section 6.2 over the stages `k ≤ N` is at most
  `725386857493172892291457873398473252508080` (`= max(dp) + other - savings`);
* `certificate_eq`: adding the certificate's continuation term `tails['ns']['4']` and `EPS = 10^33`
  gives exactly the certificate value `list_rank43 = 744050130514438109090686126730420142614245` of `general17_certificate.json`;
* with the kernel-checked continuation term `contTail 4 massesN momentN = 18054594631681247151333818441952034795137` of
  `NDCS/ListRunTail.lean` (which bounds the cost beyond `N` by `list_tail_bound`) in place of
  `tails['ns']['4']`, the sum is still at most the certificate value (`NDCS/ListRunTotal.lean`).

What is not proved here: that the paper's list cost of Section 6.2 splits into the displayed finite
sum plus the continuation at `4 · 2^{J'}` plus the truncation at `J' ≥ 45` (the mathematical part of
gap 6 and gap 3 of `lean/ROADMAP.md`); this file provides the numeric ingredients.
-/
import NDCS.ListRunRank40
import NDCS.ListRunRank41
import NDCS.ListRunRank42
import NDCS.ListRunRank43
import NDCS.ListRunRank44
import NDCS.ListRunProb
import NDCS.ListRunCorrDelta
import NDCS.ListProgEvalCorr
import NDCS.ListRunCorrFifth

namespace NDCS

namespace ListProg

namespace Run

namespace ValueRank4

open Finset GridCert Eval

/-- **The value of the list program for `list_rank43` on all stages `3 ≤ k ≤ 2500`.** -/
theorem value : dpValue .rank4 3 qsAll schedNs (10 ^ 42) 45 = 596332410016268538399852073636952093206110 := by
  unfold dpValue
  rw [numTab_rank4, dpGo_eq_run, run_from_zero, Stores.S0_eq,
    show ([((0, 0, 0), 0)] : States) = decStates 1 0 by decide +kernel]
  rw [Rank40.seg, Rank41.seg, Rank42.seg, Rank43.seg, Rank44.seg, qsAll_drop_end]
  decide +kernel

/-- **The finite part of `list_rank43`** (`max(dp) + other - savings`), for every set `I` of at most
four stages. -/
theorem finite_bound (ρ : ℕ → Role) (cutF : ℕ → ℕ) (hA : Admissible .rank4 3 (2 + qsAll.length) ρ cutF)
    (I : Finset ℕ) (hI : I.card ≤ 4) :
    ((10 ^ 42 : ℕ) : ℝ) * (binSum qsAll schedNs 45 .rank4 ρ cutF +
      ∑ k ∈ Ico 3 (3 + qsAll.length), deltaK qsAll schedNs 45 w1 k -
      ∑ k ∈ (Ico 4 (3 + qsAll.length)).filter (· ∉ I), sK qsAll schedNs 45 k) ≤ (725386857493172892291457873398473252508080 : ℝ) := by
  have h := rule_bound_delta1 qsAll schedNs (10 ^ 42) 45 good_qsAll qsAll_ne (by norm_num) probCheck_full
    .rank4 3 ρ cutF hA I hI
  rw [value, Delta.deltaRun_full, Fifth.savings_full] at h
  exact h.trans (le_of_eq (by norm_num))

/-- The finite part plus `tails['ns']['4']` and `EPS` is the certificate value `list_rank43`. -/
theorem certificate_eq : (725386857493172892291457873398473252508080 : ℕ) + 18663272021265216799228253331946890106165 + 10 ^ 33 = 744050130514438109090686126730420142614245 := by
  norm_num

end ValueRank4

end Run

end ListProg

end NDCS
