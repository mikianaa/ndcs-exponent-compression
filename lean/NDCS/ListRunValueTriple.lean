/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the full list certificate `list_triple3` (label `triple`)

This file assembles the kernel run (`N = 2500`, schedule `ns`, `W = 10^42`, `L = 45`) of the list
program for the label `dpRun .triple 3` (Python label `list_triple3` of `no_singleton` in
`verification/experiments/verify_general.py`):

* `value`: `dpValue .triple 3 qsAll schedNs (10^42) 45 = 835797051487268203899063766109082936201182`
  (`max(dp.values())` of `no_singleton`), chaining the segments `NDCS/ListRunTriple0.lean`, …,
  `ListRunTriple4.lean` (each a chain of kernel-checked chunks of five stages) and the stores
  `NDCS/ListRunStore*.lean`;
* `finite_bound`: the rule bound of `NDCS/ListProgEvalCorr.lean` (`rule_bound_delta1`) on all stages
  `3 ≤ k ≤ 2500`, with the calculation check `probCheck_full` and the corrections of
  `NDCS/ListRunCorrDelta.lean`/`ListRunCorrFifth.lean`: for every admissible assignment, `W` times the
  paper's displayed sum of Section 6.2 over the stages `k ≤ N` is at most
  `964851498964172557790669565870604095503152` (`= max(dp) + other - savings`);
* `certificate_eq`: adding the certificate's continuation term `tails['ns']['4']` and `EPS = 10^33`
  gives exactly the certificate value `list_triple3 = 983514771985437774589897819202550985609317` of `general17_certificate.json`;
* with the kernel-checked continuation term `contTail 4 massesN momentN = 18054594631681247151333818441952034795137` of
  `NDCS/ListRunTail.lean` (which bounds the cost beyond `N` by `list_tail_bound`) in place of
  `tails['ns']['4']`, the sum is still at most the certificate value (`NDCS/ListRunTotal.lean`).

What is not proved here: that the paper's list cost of Section 6.2 splits into the displayed finite
sum plus the continuation at `4 · 2^{J'}` plus the truncation at `J' ≥ 45` (the mathematical part of
gap 6 and gap 3 of `lean/ROADMAP.md`); this file provides the numeric ingredients.
-/
import NDCS.ListRunTriple0
import NDCS.ListRunTriple1
import NDCS.ListRunTriple2
import NDCS.ListRunTriple3
import NDCS.ListRunTriple4
import NDCS.ListRunProb
import NDCS.ListRunCorrDelta
import NDCS.ListProgEvalCorr
import NDCS.ListRunCorrFifth

namespace NDCS

namespace ListProg

namespace Run

namespace ValueTriple

open Finset GridCert Eval

/-- **The value of the list program for `list_triple3` on all stages `3 ≤ k ≤ 2500`.** -/
theorem value : dpValue .triple 3 qsAll schedNs (10 ^ 42) 45 = 835797051487268203899063766109082936201182 := by
  unfold dpValue
  rw [numTab_triple, dpGo_eq_run, run_from_zero, Stores.S0_eq,
    show ([((0, 0, 0), 0)] : States) = decStates 1 0 by decide +kernel]
  rw [Triple0.seg, Triple1.seg, Triple2.seg, Triple3.seg, Triple4.seg, qsAll_drop_end]
  decide +kernel

/-- **The finite part of `list_triple3`** (`max(dp) + other - savings`), for every set `I` of at most
four stages. -/
theorem finite_bound (ρ : ℕ → Role) (cutF : ℕ → ℕ) (hA : Admissible .triple 3 (2 + qsAll.length) ρ cutF)
    (I : Finset ℕ) (hI : I.card ≤ 4) :
    ((10 ^ 42 : ℕ) : ℝ) * (binSum qsAll schedNs 45 .triple ρ cutF +
      ∑ k ∈ Ico 3 (3 + qsAll.length), deltaK qsAll schedNs 45 w1 k -
      ∑ k ∈ (Ico 4 (3 + qsAll.length)).filter (· ∉ I), sK qsAll schedNs 45 k) ≤ (964851498964172557790669565870604095503152 : ℝ) := by
  have h := rule_bound_delta1 qsAll schedNs (10 ^ 42) 45 good_qsAll qsAll_ne (by norm_num) probCheck_full
    .triple 3 ρ cutF hA I hI
  rw [value, Delta.deltaRun_full, Fifth.savings_full] at h
  exact h.trans (le_of_eq (by norm_num))

/-- The finite part plus `tails['ns']['4']` and `EPS` is the certificate value `list_triple3`. -/
theorem certificate_eq : (964851498964172557790669565870604095503152 : ℕ) + 18663272021265216799228253331946890106165 + 10 ^ 33 = 983514771985437774589897819202550985609317 := by
  norm_num

end ValueTriple

end Run

end ListProg

end NDCS
