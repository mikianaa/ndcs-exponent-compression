/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 8, running the continuation: kernel chunks 14–27 of `kernel()`

Part 2 of the kernel run of `kernel()` of `verification/experiments/verify_general.py` over the
stages `N < k ≤ J` (`N = 2500`, `J = 200000`). For each segment `seg1 i` (`14 ≤ i < 28`, the primes
of `[lo1 i, lo1 i + wd1 i)`, see `NDCS/ContRunDefs.lean`), one declaration checks by
`decide +kernel` that the fast program `krunF` maps the table `T1 (i + 1)` to `T1 i`
(`NDCS/ContRunData.lean`); the sieve segment is evaluated inside the same check.
`krun_chunks_14_28` restates them for `krun` of `NDCS/Continuation.lean` (`krunF_eq`); it is
chained in `NDCS/ContRun.lean` by `krun_chain` into `krun W l1 0 = T1 0`.
-/
import NDCS.ContRunData
import Mathlib.Tactic.IntervalCases

namespace NDCS

namespace ContRun

set_option Elab.async false

/-- Segment 14: checked by the kernel. -/
theorem kchunk14 : krunF Wsc (seg1 14) (T1 (14 + 1)) = T1 14 := by
  decide +kernel

/-- Segment 15: checked by the kernel. -/
theorem kchunk15 : krunF Wsc (seg1 15) (T1 (15 + 1)) = T1 15 := by
  decide +kernel

/-- Segment 16: checked by the kernel. -/
theorem kchunk16 : krunF Wsc (seg1 16) (T1 (16 + 1)) = T1 16 := by
  decide +kernel

/-- Segment 17: checked by the kernel. -/
theorem kchunk17 : krunF Wsc (seg1 17) (T1 (17 + 1)) = T1 17 := by
  decide +kernel

/-- Segment 18: checked by the kernel. -/
theorem kchunk18 : krunF Wsc (seg1 18) (T1 (18 + 1)) = T1 18 := by
  decide +kernel

/-- Segment 19: checked by the kernel. -/
theorem kchunk19 : krunF Wsc (seg1 19) (T1 (19 + 1)) = T1 19 := by
  decide +kernel

/-- Segment 20: checked by the kernel. -/
theorem kchunk20 : krunF Wsc (seg1 20) (T1 (20 + 1)) = T1 20 := by
  decide +kernel

/-- Segment 21: checked by the kernel. -/
theorem kchunk21 : krunF Wsc (seg1 21) (T1 (21 + 1)) = T1 21 := by
  decide +kernel

/-- Segment 22: checked by the kernel. -/
theorem kchunk22 : krunF Wsc (seg1 22) (T1 (22 + 1)) = T1 22 := by
  decide +kernel

/-- Segment 23: checked by the kernel. -/
theorem kchunk23 : krunF Wsc (seg1 23) (T1 (23 + 1)) = T1 23 := by
  decide +kernel

/-- Segment 24: checked by the kernel. -/
theorem kchunk24 : krunF Wsc (seg1 24) (T1 (24 + 1)) = T1 24 := by
  decide +kernel

/-- Segment 25: checked by the kernel. -/
theorem kchunk25 : krunF Wsc (seg1 25) (T1 (25 + 1)) = T1 25 := by
  decide +kernel

/-- Segment 26: checked by the kernel. -/
theorem kchunk26 : krunF Wsc (seg1 26) (T1 (26 + 1)) = T1 26 := by
  decide +kernel

/-- Segment 27: checked by the kernel. -/
theorem kchunk27 : krunF Wsc (seg1 27) (T1 (27 + 1)) = T1 27 := by
  decide +kernel

/-- The segments `14 ≤ i < 28` of the backward kernel run. -/
theorem krun_chunks_14_28 (i : ℕ) (h1 : 14 ≤ i) (h2 : i < 28) :
    Continuation.krun Wsc (seg1 i) (T1 (i + 1)) = T1 i := by
  rw [← krunF_eq]
  interval_cases i
  exacts [kchunk14, kchunk15, kchunk16, kchunk17, kchunk18, kchunk19, kchunk20, kchunk21, kchunk22, kchunk23, kchunk24, kchunk25, kchunk26, kchunk27]

end ContRun

end NDCS
