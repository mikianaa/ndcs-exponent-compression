/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 8, running the continuation: the third-moment tail on `(p_J, 2^25)`, part 1

For each segment `seg2 i` (`0 ≤ i < 15`, the primes of `[lo2 i, lo2 i + wd2 i)`, see
`NDCS/ContRunDefs.lean`), one declaration checks by `decide +kernel` that the fast program
`tailRunF` (equal to `tailRun` of `NDCS/Continuation.lean`, `tailRunF_eq`) maps the state `ms i`
to `ms (i + 1)` (`NDCS/ContRunData.lean`). The program adds `⌈32 m / (27 (q-1)^3)⌉` to `s` and
updates the moment `m` at each prime `q`: this is the exact third-moment accumulation that replaces
the paper's term `m3/(1000 J²)` up to `2^25`. `tailRun_chunks_0_15` is chained in
`NDCS/ContRun.lean` by `tailRun_chain`.
-/
import NDCS.ContRunData
import Mathlib.Tactic.IntervalCases

namespace NDCS

namespace ContRun

set_option Elab.async false

/-- Segment 0: checked by the kernel. -/
theorem tchunk0 : tailRunF Wsc (seg2 0) (ms 0).1 (ms 0).2 = ms (0 + 1) := by
  decide +kernel

/-- Segment 1: checked by the kernel. -/
theorem tchunk1 : tailRunF Wsc (seg2 1) (ms 1).1 (ms 1).2 = ms (1 + 1) := by
  decide +kernel

/-- Segment 2: checked by the kernel. -/
theorem tchunk2 : tailRunF Wsc (seg2 2) (ms 2).1 (ms 2).2 = ms (2 + 1) := by
  decide +kernel

/-- Segment 3: checked by the kernel. -/
theorem tchunk3 : tailRunF Wsc (seg2 3) (ms 3).1 (ms 3).2 = ms (3 + 1) := by
  decide +kernel

/-- Segment 4: checked by the kernel. -/
theorem tchunk4 : tailRunF Wsc (seg2 4) (ms 4).1 (ms 4).2 = ms (4 + 1) := by
  decide +kernel

/-- Segment 5: checked by the kernel. -/
theorem tchunk5 : tailRunF Wsc (seg2 5) (ms 5).1 (ms 5).2 = ms (5 + 1) := by
  decide +kernel

/-- Segment 6: checked by the kernel. -/
theorem tchunk6 : tailRunF Wsc (seg2 6) (ms 6).1 (ms 6).2 = ms (6 + 1) := by
  decide +kernel

/-- Segment 7: checked by the kernel. -/
theorem tchunk7 : tailRunF Wsc (seg2 7) (ms 7).1 (ms 7).2 = ms (7 + 1) := by
  decide +kernel

/-- Segment 8: checked by the kernel. -/
theorem tchunk8 : tailRunF Wsc (seg2 8) (ms 8).1 (ms 8).2 = ms (8 + 1) := by
  decide +kernel

/-- Segment 9: checked by the kernel. -/
theorem tchunk9 : tailRunF Wsc (seg2 9) (ms 9).1 (ms 9).2 = ms (9 + 1) := by
  decide +kernel

/-- Segment 10: checked by the kernel. -/
theorem tchunk10 : tailRunF Wsc (seg2 10) (ms 10).1 (ms 10).2 = ms (10 + 1) := by
  decide +kernel

/-- Segment 11: checked by the kernel. -/
theorem tchunk11 : tailRunF Wsc (seg2 11) (ms 11).1 (ms 11).2 = ms (11 + 1) := by
  decide +kernel

/-- Segment 12: checked by the kernel. -/
theorem tchunk12 : tailRunF Wsc (seg2 12) (ms 12).1 (ms 12).2 = ms (12 + 1) := by
  decide +kernel

/-- Segment 13: checked by the kernel. -/
theorem tchunk13 : tailRunF Wsc (seg2 13) (ms 13).1 (ms 13).2 = ms (13 + 1) := by
  decide +kernel

/-- Segment 14: checked by the kernel. -/
theorem tchunk14 : tailRunF Wsc (seg2 14) (ms 14).1 (ms 14).2 = ms (14 + 1) := by
  decide +kernel

/-- The segments `0 ≤ i < 15` of the third-moment tail. -/
theorem tailRun_chunks_0_15 (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 15) :
    Continuation.tailRun Wsc (seg2 i) (ms i).1 (ms i).2 = ms (i + 1) := by
  rw [← tailRunF_eq]
  interval_cases i
  exacts [tchunk0, tchunk1, tchunk2, tchunk3, tchunk4, tchunk5, tchunk6, tchunk7, tchunk8, tchunk9, tchunk10, tchunk11, tchunk12, tchunk13, tchunk14]

end ContRun

end NDCS
