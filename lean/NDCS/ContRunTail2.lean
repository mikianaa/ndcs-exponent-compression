/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 8, running the continuation: the third-moment tail on `(p_J, 2^25)`, part 2

For each segment `seg2 i` (`15 ≤ i < 30`, the primes of `[lo2 i, lo2 i + wd2 i)`, see
`NDCS/ContRunDefs.lean`), one declaration checks by `decide +kernel` that the fast program
`tailRunF` (equal to `tailRun` of `NDCS/Continuation.lean`, `tailRunF_eq`) maps the state `ms i`
to `ms (i + 1)` (`NDCS/ContRunData.lean`). The program adds `⌈32 m / (27 (q-1)^3)⌉` to `s` and
updates the moment `m` at each prime `q`: this is the exact third-moment accumulation that replaces
the paper's term `m3/(1000 J²)` up to `2^25`. `tailRun_chunks_15_30` is chained in
`NDCS/ContRun.lean` by `tailRun_chain`.
-/
import NDCS.ContRunData
import Mathlib.Tactic.IntervalCases

namespace NDCS

namespace ContRun

set_option Elab.async false

/-- Segment 15: checked by the kernel. -/
theorem tchunk15 : tailRunF Wsc (seg2 15) (ms 15).1 (ms 15).2 = ms (15 + 1) := by
  decide +kernel

/-- Segment 16: checked by the kernel. -/
theorem tchunk16 : tailRunF Wsc (seg2 16) (ms 16).1 (ms 16).2 = ms (16 + 1) := by
  decide +kernel

/-- Segment 17: checked by the kernel. -/
theorem tchunk17 : tailRunF Wsc (seg2 17) (ms 17).1 (ms 17).2 = ms (17 + 1) := by
  decide +kernel

/-- Segment 18: checked by the kernel. -/
theorem tchunk18 : tailRunF Wsc (seg2 18) (ms 18).1 (ms 18).2 = ms (18 + 1) := by
  decide +kernel

/-- Segment 19: checked by the kernel. -/
theorem tchunk19 : tailRunF Wsc (seg2 19) (ms 19).1 (ms 19).2 = ms (19 + 1) := by
  decide +kernel

/-- Segment 20: checked by the kernel. -/
theorem tchunk20 : tailRunF Wsc (seg2 20) (ms 20).1 (ms 20).2 = ms (20 + 1) := by
  decide +kernel

/-- Segment 21: checked by the kernel. -/
theorem tchunk21 : tailRunF Wsc (seg2 21) (ms 21).1 (ms 21).2 = ms (21 + 1) := by
  decide +kernel

/-- Segment 22: checked by the kernel. -/
theorem tchunk22 : tailRunF Wsc (seg2 22) (ms 22).1 (ms 22).2 = ms (22 + 1) := by
  decide +kernel

/-- Segment 23: checked by the kernel. -/
theorem tchunk23 : tailRunF Wsc (seg2 23) (ms 23).1 (ms 23).2 = ms (23 + 1) := by
  decide +kernel

/-- Segment 24: checked by the kernel. -/
theorem tchunk24 : tailRunF Wsc (seg2 24) (ms 24).1 (ms 24).2 = ms (24 + 1) := by
  decide +kernel

/-- Segment 25: checked by the kernel. -/
theorem tchunk25 : tailRunF Wsc (seg2 25) (ms 25).1 (ms 25).2 = ms (25 + 1) := by
  decide +kernel

/-- Segment 26: checked by the kernel. -/
theorem tchunk26 : tailRunF Wsc (seg2 26) (ms 26).1 (ms 26).2 = ms (26 + 1) := by
  decide +kernel

/-- Segment 27: checked by the kernel. -/
theorem tchunk27 : tailRunF Wsc (seg2 27) (ms 27).1 (ms 27).2 = ms (27 + 1) := by
  decide +kernel

/-- Segment 28: checked by the kernel. -/
theorem tchunk28 : tailRunF Wsc (seg2 28) (ms 28).1 (ms 28).2 = ms (28 + 1) := by
  decide +kernel

/-- Segment 29: checked by the kernel. -/
theorem tchunk29 : tailRunF Wsc (seg2 29) (ms 29).1 (ms 29).2 = ms (29 + 1) := by
  decide +kernel

/-- The segments `15 ≤ i < 30` of the third-moment tail. -/
theorem tailRun_chunks_15_30 (i : ℕ) (h1 : 15 ≤ i) (h2 : i < 30) :
    Continuation.tailRun Wsc (seg2 i) (ms i).1 (ms i).2 = ms (i + 1) := by
  rw [← tailRunF_eq]
  interval_cases i
  exacts [tchunk15, tchunk16, tchunk17, tchunk18, tchunk19, tchunk20, tchunk21, tchunk22, tchunk23, tchunk24, tchunk25, tchunk26, tchunk27, tchunk28, tchunk29]

end ContRun

end NDCS
