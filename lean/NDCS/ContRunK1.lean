/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 8, running the continuation: kernel chunks 0–13 of `kernel()`

Part 1 of the kernel run of `kernel()` of `verification/experiments/verify_general.py` over the
stages `N < k ≤ J` (`N = 2500`, `J = 200000`). For each segment `seg1 i` (`0 ≤ i < 14`, the primes
of `[lo1 i, lo1 i + wd1 i)`, see `NDCS/ContRunDefs.lean`), one declaration checks by
`decide +kernel` that the fast program `krunF` maps the table `T1 (i + 1)` to `T1 i`
(`NDCS/ContRunData.lean`); the sieve segment is evaluated inside the same check.
`krun_chunks_0_14` restates them for `krun` of `NDCS/Continuation.lean` (`krunF_eq`); it is
chained in `NDCS/ContRun.lean` by `krun_chain` into `krun W l1 0 = T1 0`.
-/
import NDCS.ContRunData
import Mathlib.Tactic.IntervalCases

namespace NDCS

namespace ContRun

set_option Elab.async false

/-- Segment 0: checked by the kernel. -/
theorem kchunk0 : krunF Wsc (seg1 0) (T1 (0 + 1)) = T1 0 := by
  decide +kernel

/-- Segment 1: checked by the kernel. -/
theorem kchunk1 : krunF Wsc (seg1 1) (T1 (1 + 1)) = T1 1 := by
  decide +kernel

/-- Segment 2: checked by the kernel. -/
theorem kchunk2 : krunF Wsc (seg1 2) (T1 (2 + 1)) = T1 2 := by
  decide +kernel

/-- Segment 3: checked by the kernel. -/
theorem kchunk3 : krunF Wsc (seg1 3) (T1 (3 + 1)) = T1 3 := by
  decide +kernel

/-- Segment 4: checked by the kernel. -/
theorem kchunk4 : krunF Wsc (seg1 4) (T1 (4 + 1)) = T1 4 := by
  decide +kernel

/-- Segment 5: checked by the kernel. -/
theorem kchunk5 : krunF Wsc (seg1 5) (T1 (5 + 1)) = T1 5 := by
  decide +kernel

/-- Segment 6: checked by the kernel. -/
theorem kchunk6 : krunF Wsc (seg1 6) (T1 (6 + 1)) = T1 6 := by
  decide +kernel

/-- Segment 7: checked by the kernel. -/
theorem kchunk7 : krunF Wsc (seg1 7) (T1 (7 + 1)) = T1 7 := by
  decide +kernel

/-- Segment 8: checked by the kernel. -/
theorem kchunk8 : krunF Wsc (seg1 8) (T1 (8 + 1)) = T1 8 := by
  decide +kernel

/-- Segment 9: checked by the kernel. -/
theorem kchunk9 : krunF Wsc (seg1 9) (T1 (9 + 1)) = T1 9 := by
  decide +kernel

/-- Segment 10: checked by the kernel. -/
theorem kchunk10 : krunF Wsc (seg1 10) (T1 (10 + 1)) = T1 10 := by
  decide +kernel

/-- Segment 11: checked by the kernel. -/
theorem kchunk11 : krunF Wsc (seg1 11) (T1 (11 + 1)) = T1 11 := by
  decide +kernel

/-- Segment 12: checked by the kernel. -/
theorem kchunk12 : krunF Wsc (seg1 12) (T1 (12 + 1)) = T1 12 := by
  decide +kernel

/-- Segment 13: checked by the kernel. -/
theorem kchunk13 : krunF Wsc (seg1 13) (T1 (13 + 1)) = T1 13 := by
  decide +kernel

/-- The segments `0 ≤ i < 14` of the backward kernel run. -/
theorem krun_chunks_0_14 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 14) :
    Continuation.krun Wsc (seg1 i) (T1 (i + 1)) = T1 i := by
  rw [← krunF_eq]
  interval_cases i
  exacts [kchunk0, kchunk1, kchunk2, kchunk3, kchunk4, kchunk5, kchunk6, kchunk7, kchunk8, kchunk9, kchunk10, kchunk11, kchunk12, kchunk13]

end ContRun

end NDCS
