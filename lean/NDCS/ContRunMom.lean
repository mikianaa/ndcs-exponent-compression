/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 8, running the continuation: the third moment along the kernel stages

For each segment `seg1 i` (`i < 42`) of the kernel stages `p_{2501}, …, p_{200000}`, one declaration
checks by `decide +kernel` that the fast program `momRunF` (equal to `momRun` of
`NDCS/Continuation.lean`, `momRunF_eq`) maps the scaled moment `mu i` to `mu (i + 1)`
(`NDCS/ContRunData.lean`). This is the update `m3 ← ⌈m3 · mass(q, q-1, q-1)[3] / W⌉` of `tail(s)` in
`verify_general.py` for `N < k ≤ J`, run here from the unit moment `mu 0 = W`, so that
`mu 42 ≥ W ∏_{N<k≤J} E 8^{Y_{p_k}}` (`momRun_sound`). `momRun_chunks` is chained in
`NDCS/ContRun.lean` by `momRun_chain`.
-/
import NDCS.ContRunData
import Mathlib.Tactic.IntervalCases

namespace NDCS

namespace ContRun

set_option Elab.async false

/-- Segment 0: checked by the kernel. -/
theorem mchunk0 : momRunF Wsc (seg1 0) (mu 0) = mu (0 + 1) := by
  decide +kernel

/-- Segment 1: checked by the kernel. -/
theorem mchunk1 : momRunF Wsc (seg1 1) (mu 1) = mu (1 + 1) := by
  decide +kernel

/-- Segment 2: checked by the kernel. -/
theorem mchunk2 : momRunF Wsc (seg1 2) (mu 2) = mu (2 + 1) := by
  decide +kernel

/-- Segment 3: checked by the kernel. -/
theorem mchunk3 : momRunF Wsc (seg1 3) (mu 3) = mu (3 + 1) := by
  decide +kernel

/-- Segment 4: checked by the kernel. -/
theorem mchunk4 : momRunF Wsc (seg1 4) (mu 4) = mu (4 + 1) := by
  decide +kernel

/-- Segment 5: checked by the kernel. -/
theorem mchunk5 : momRunF Wsc (seg1 5) (mu 5) = mu (5 + 1) := by
  decide +kernel

/-- Segment 6: checked by the kernel. -/
theorem mchunk6 : momRunF Wsc (seg1 6) (mu 6) = mu (6 + 1) := by
  decide +kernel

/-- Segment 7: checked by the kernel. -/
theorem mchunk7 : momRunF Wsc (seg1 7) (mu 7) = mu (7 + 1) := by
  decide +kernel

/-- Segment 8: checked by the kernel. -/
theorem mchunk8 : momRunF Wsc (seg1 8) (mu 8) = mu (8 + 1) := by
  decide +kernel

/-- Segment 9: checked by the kernel. -/
theorem mchunk9 : momRunF Wsc (seg1 9) (mu 9) = mu (9 + 1) := by
  decide +kernel

/-- Segment 10: checked by the kernel. -/
theorem mchunk10 : momRunF Wsc (seg1 10) (mu 10) = mu (10 + 1) := by
  decide +kernel

/-- Segment 11: checked by the kernel. -/
theorem mchunk11 : momRunF Wsc (seg1 11) (mu 11) = mu (11 + 1) := by
  decide +kernel

/-- Segment 12: checked by the kernel. -/
theorem mchunk12 : momRunF Wsc (seg1 12) (mu 12) = mu (12 + 1) := by
  decide +kernel

/-- Segment 13: checked by the kernel. -/
theorem mchunk13 : momRunF Wsc (seg1 13) (mu 13) = mu (13 + 1) := by
  decide +kernel

/-- Segment 14: checked by the kernel. -/
theorem mchunk14 : momRunF Wsc (seg1 14) (mu 14) = mu (14 + 1) := by
  decide +kernel

/-- Segment 15: checked by the kernel. -/
theorem mchunk15 : momRunF Wsc (seg1 15) (mu 15) = mu (15 + 1) := by
  decide +kernel

/-- Segment 16: checked by the kernel. -/
theorem mchunk16 : momRunF Wsc (seg1 16) (mu 16) = mu (16 + 1) := by
  decide +kernel

/-- Segment 17: checked by the kernel. -/
theorem mchunk17 : momRunF Wsc (seg1 17) (mu 17) = mu (17 + 1) := by
  decide +kernel

/-- Segment 18: checked by the kernel. -/
theorem mchunk18 : momRunF Wsc (seg1 18) (mu 18) = mu (18 + 1) := by
  decide +kernel

/-- Segment 19: checked by the kernel. -/
theorem mchunk19 : momRunF Wsc (seg1 19) (mu 19) = mu (19 + 1) := by
  decide +kernel

/-- Segment 20: checked by the kernel. -/
theorem mchunk20 : momRunF Wsc (seg1 20) (mu 20) = mu (20 + 1) := by
  decide +kernel

/-- Segment 21: checked by the kernel. -/
theorem mchunk21 : momRunF Wsc (seg1 21) (mu 21) = mu (21 + 1) := by
  decide +kernel

/-- Segment 22: checked by the kernel. -/
theorem mchunk22 : momRunF Wsc (seg1 22) (mu 22) = mu (22 + 1) := by
  decide +kernel

/-- Segment 23: checked by the kernel. -/
theorem mchunk23 : momRunF Wsc (seg1 23) (mu 23) = mu (23 + 1) := by
  decide +kernel

/-- Segment 24: checked by the kernel. -/
theorem mchunk24 : momRunF Wsc (seg1 24) (mu 24) = mu (24 + 1) := by
  decide +kernel

/-- Segment 25: checked by the kernel. -/
theorem mchunk25 : momRunF Wsc (seg1 25) (mu 25) = mu (25 + 1) := by
  decide +kernel

/-- Segment 26: checked by the kernel. -/
theorem mchunk26 : momRunF Wsc (seg1 26) (mu 26) = mu (26 + 1) := by
  decide +kernel

/-- Segment 27: checked by the kernel. -/
theorem mchunk27 : momRunF Wsc (seg1 27) (mu 27) = mu (27 + 1) := by
  decide +kernel

/-- Segment 28: checked by the kernel. -/
theorem mchunk28 : momRunF Wsc (seg1 28) (mu 28) = mu (28 + 1) := by
  decide +kernel

/-- Segment 29: checked by the kernel. -/
theorem mchunk29 : momRunF Wsc (seg1 29) (mu 29) = mu (29 + 1) := by
  decide +kernel

/-- Segment 30: checked by the kernel. -/
theorem mchunk30 : momRunF Wsc (seg1 30) (mu 30) = mu (30 + 1) := by
  decide +kernel

/-- Segment 31: checked by the kernel. -/
theorem mchunk31 : momRunF Wsc (seg1 31) (mu 31) = mu (31 + 1) := by
  decide +kernel

/-- Segment 32: checked by the kernel. -/
theorem mchunk32 : momRunF Wsc (seg1 32) (mu 32) = mu (32 + 1) := by
  decide +kernel

/-- Segment 33: checked by the kernel. -/
theorem mchunk33 : momRunF Wsc (seg1 33) (mu 33) = mu (33 + 1) := by
  decide +kernel

/-- Segment 34: checked by the kernel. -/
theorem mchunk34 : momRunF Wsc (seg1 34) (mu 34) = mu (34 + 1) := by
  decide +kernel

/-- Segment 35: checked by the kernel. -/
theorem mchunk35 : momRunF Wsc (seg1 35) (mu 35) = mu (35 + 1) := by
  decide +kernel

/-- Segment 36: checked by the kernel. -/
theorem mchunk36 : momRunF Wsc (seg1 36) (mu 36) = mu (36 + 1) := by
  decide +kernel

/-- Segment 37: checked by the kernel. -/
theorem mchunk37 : momRunF Wsc (seg1 37) (mu 37) = mu (37 + 1) := by
  decide +kernel

/-- Segment 38: checked by the kernel. -/
theorem mchunk38 : momRunF Wsc (seg1 38) (mu 38) = mu (38 + 1) := by
  decide +kernel

/-- Segment 39: checked by the kernel. -/
theorem mchunk39 : momRunF Wsc (seg1 39) (mu 39) = mu (39 + 1) := by
  decide +kernel

/-- Segment 40: checked by the kernel. -/
theorem mchunk40 : momRunF Wsc (seg1 40) (mu 40) = mu (40 + 1) := by
  decide +kernel

/-- Segment 41: checked by the kernel. -/
theorem mchunk41 : momRunF Wsc (seg1 41) (mu 41) = mu (41 + 1) := by
  decide +kernel

/-- All segments of the moment run. -/
theorem momRun_chunks (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 42) :
    Continuation.momRun Wsc (seg1 i) (mu i) = mu (i + 1) := by
  rw [← momRunF_eq]
  interval_cases i
  exacts [mchunk0, mchunk1, mchunk2, mchunk3, mchunk4, mchunk5, mchunk6, mchunk7, mchunk8, mchunk9, mchunk10, mchunk11, mchunk12, mchunk13, mchunk14, mchunk15, mchunk16, mchunk17, mchunk18, mchunk19, mchunk20, mchunk21, mchunk22, mchunk23, mchunk24, mchunk25, mchunk26, mchunk27, mchunk28, mchunk29, mchunk30, mchunk31, mchunk32, mchunk33, mchunk34, mchunk35, mchunk36, mchunk37, mchunk38, mchunk39, mchunk40, mchunk41]

end ContRun

end NDCS
