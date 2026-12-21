/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 8, running the continuation: kernel chunks 28–41 of `kernel()`

Part 3 of the kernel run of `kernel()` of `verification/experiments/verify_general.py` over the
stages `N < k ≤ J` (`N = 2500`, `J = 200000`). For each segment `seg1 i` (`28 ≤ i < 42`, the primes
of `[lo1 i, lo1 i + wd1 i)`, see `NDCS/ContRunDefs.lean`), one declaration checks by
`decide +kernel` that the fast program `krunF` maps the table `T1 (i + 1)` to `T1 i`
(`NDCS/ContRunData.lean`); the sieve segment is evaluated inside the same check.
`krun_chunks_28_42` restates them for `krun` of `NDCS/Continuation.lean` (`krunF_eq`); it is
chained in `NDCS/ContRun.lean` by `krun_chain` into `krun W l1 0 = T1 0`.
-/
import NDCS.ContRunData
import Mathlib.Tactic.IntervalCases

namespace NDCS

namespace ContRun

set_option Elab.async false

/-- Segment 28: checked by the kernel. -/
theorem kchunk28 : krunF Wsc (seg1 28) (T1 (28 + 1)) = T1 28 := by
  decide +kernel

/-- Segment 29: checked by the kernel. -/
theorem kchunk29 : krunF Wsc (seg1 29) (T1 (29 + 1)) = T1 29 := by
  decide +kernel

/-- Segment 30: checked by the kernel. -/
theorem kchunk30 : krunF Wsc (seg1 30) (T1 (30 + 1)) = T1 30 := by
  decide +kernel

/-- Segment 31: checked by the kernel. -/
theorem kchunk31 : krunF Wsc (seg1 31) (T1 (31 + 1)) = T1 31 := by
  decide +kernel

/-- Segment 32: checked by the kernel. -/
theorem kchunk32 : krunF Wsc (seg1 32) (T1 (32 + 1)) = T1 32 := by
  decide +kernel

/-- Segment 33: checked by the kernel. -/
theorem kchunk33 : krunF Wsc (seg1 33) (T1 (33 + 1)) = T1 33 := by
  decide +kernel

/-- Segment 34: checked by the kernel. -/
theorem kchunk34 : krunF Wsc (seg1 34) (T1 (34 + 1)) = T1 34 := by
  decide +kernel

/-- Segment 35: checked by the kernel. -/
theorem kchunk35 : krunF Wsc (seg1 35) (T1 (35 + 1)) = T1 35 := by
  decide +kernel

/-- Segment 36: checked by the kernel. -/
theorem kchunk36 : krunF Wsc (seg1 36) (T1 (36 + 1)) = T1 36 := by
  decide +kernel

/-- Segment 37: checked by the kernel. -/
theorem kchunk37 : krunF Wsc (seg1 37) (T1 (37 + 1)) = T1 37 := by
  decide +kernel

/-- Segment 38: checked by the kernel. -/
theorem kchunk38 : krunF Wsc (seg1 38) (T1 (38 + 1)) = T1 38 := by
  decide +kernel

/-- Segment 39: checked by the kernel. -/
theorem kchunk39 : krunF Wsc (seg1 39) (T1 (39 + 1)) = T1 39 := by
  decide +kernel

/-- Segment 40: checked by the kernel. -/
theorem kchunk40 : krunF Wsc (seg1 40) (T1 (40 + 1)) = T1 40 := by
  decide +kernel

/-- Segment 41: checked by the kernel. -/
theorem kchunk41 : krunF Wsc (seg1 41) (T1 (41 + 1)) = T1 41 := by
  decide +kernel

/-- The segments `28 ≤ i < 42` of the backward kernel run. -/
theorem krun_chunks_28_42 (i : ℕ) (h1 : 28 ≤ i) (h2 : i < 42) :
    Continuation.krun Wsc (seg1 i) (T1 (i + 1)) = T1 i := by
  rw [← krunF_eq]
  interval_cases i
  exacts [kchunk28, kchunk29, kchunk30, kchunk31, kchunk32, kchunk33, kchunk34, kchunk35, kchunk36, kchunk37, kchunk38, kchunk39, kchunk40, kchunk41]

end ContRun

end NDCS
