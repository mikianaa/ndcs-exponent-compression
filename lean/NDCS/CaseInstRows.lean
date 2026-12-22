/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 5 / Section 8: the rows of every grid case are the pattern rows of `GridCase`

The certificate program (`NDCS/GridRun.lean`, `GridRun.ctables`; `GRIDS` and `tables` of
`verification/experiments/verify_general.py`) describes a grid case by the list `rs` of remaining
digits at the core positions, the list `weights` of multiplicities of the core parts (the part with
bit mask `i + 1` has multiplicity `weights[i]`), and the list `caps` (`none` = no cap). The glue of
`NDCS/GridCase*.lean` uses instead a finset `parts` of core parts with multiplicities `mult`, and a
finset `Kc ⊆ parts` of capped parts, with `H(I) = 1 + ∑_{S ∈ parts} m_S ∏_{c ∈ S} I_c`
(`GridCase.Hr`) and `R(I) = ∑_{S ∈ Kc} m_S ∏_{c ∈ S} I_c` (`GridCase.Rcap`).

This file fixes the translation once and for all and checks it on every grid case of Section 5:

* `wParts weights`, `wMult weights`, `wKc weights caps`: the parts, their multiplicities and the
  capped parts read off the certificate's lists (`partSet j` is the set of bit positions of `j`).
* `capRows rs parts mult Kc n`: the rows `⟨∏ (1 or r_i - 1), H, R⟩` at the `2^n` core patterns, as
  natural numbers; `rowR_cast` identifies `R` with `GridCase.Rcap` at the pattern, `GridCase.rowH_cast`
  identifies `H` with `GridCase.Hr`.
* For every key `5t, 5f, 7f, 7n, 7m, 57, 511, 5g, 7g, gg, 35a*, 35c0/1, 35c2` (`rows_<key>`): the
  rows `GridRun.Grid<key>.rows` of the kernel run (hence also `GridCert.tables`, by
  `GridRun.ctables_toRow`) are exactly `capRows rs (wParts weights) (wMult weights) (wKc weights caps)`.
  The cases without caps (`7n`, `511`, `7g`, `gg`) also equal `GridCase.patRows` (`patRows_<key>`).
* `parts_<key>`: the concrete parts and multiplicities, matching the tables of Section 5 of the paper
  (one small centre: part `{0}` with multiplicity `m`; two centres: `{0}, {1}, {0,1}` with `(2,2,4)`;
  `3,5` grids: `(1,2,2)` resp. `(0,2,2)`), and the capped parts.

## Downstream use

The assembly instantiates `GridCase.GridHyp` / `GridCapHyp` with `parts = wParts weights`,
`mult = wMult weights`, `Kc = wKc weights caps` (see `NDCS/CaseInstGeneric.lean` for the structural
fields). Then `GridCase.Ex_core_rows` (and its capped analogue through `rowR_cast`) turns the stage
costs into averages over `capRows …`, which `rows_<key>` identifies with the rows on which
`GridRun.finite_bound_<key>` was evaluated by the kernel. The parameters `skip` and the initial
charge (`core`) of each key are recorded in the run files themselves (`GridRun.Grid<key>.skip`,
`st0`); they are listed in the docstrings below for reference.
-/
import NDCS.GridCaseCap
import NDCS.GridCaseRows
import NDCS.GridRun5t
import NDCS.GridRun5f
import NDCS.GridRun7f
import NDCS.GridRun7n
import NDCS.GridRun7m
import NDCS.GridRun57
import NDCS.GridRun511
import NDCS.GridRun5g
import NDCS.GridRun7g
import NDCS.GridRungg
import NDCS.GridRun35a
import NDCS.GridRun35c
import NDCS.GridRun35c2
import NDCS.GridBridgeRows

namespace NDCS

namespace CaseInst

open Finset GridCase GridRun

/-! ## The translation -/

/-- The core part with bit mask `j`: the set of bit positions of `j`. -/
def partSet (j : ℕ) : Finset ℕ := (range j).filter fun c => j.testBit c

/-- The core parts of the certificate's `weights`: the bit masks `1, …, weights.length`. -/
def wParts (weights : List ℕ) : Finset (Finset ℕ) :=
  (range weights.length).image fun i => partSet (i + 1)

/-- The multiplicity of a core part: `weights[i]` for the part with bit mask `i + 1`. -/
def wMult (weights : List ℕ) (S : Finset ℕ) : ℕ :=
  ∑ i ∈ range weights.length, if partSet (i + 1) = S then weights.getD i 0 else 0

/-- The capped parts: those whose cap is not `none`. -/
def wKc (weights : List ℕ) (caps : List (Option ℕ)) : Finset (Finset ℕ) :=
  ((range (min weights.length caps.length)).filter fun i => (caps.getD i none).isSome).image
    fun i => partSet (i + 1)

/-- `R` at the pattern `a`, as a natural number. -/
def rowR (Kc : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ) (a : ℕ) : ℕ :=
  ∑ S ∈ Kc, mult S * ∏ c ∈ S, bit a c

/-- The rows `⟨w, H, R⟩` of the patterns `a < 2^n`. -/
def capRows (rs : List ℕ) (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ)
    (Kc : Finset (Finset ℕ)) (n : ℕ) : List GridCert.Row :=
  (List.range (2 ^ n)).map fun a => ⟨rowW rs n a, rowH parts mult a, rowR Kc mult a⟩

/-- `R` at a pattern is `GridCase.Rcap` at the bits of the pattern. -/
theorem rowR_cast (Kc : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ) (a : ℕ) :
    (rowR Kc mult a : ℝ) = Rcap Kc mult (fun c => (bit a c : ℝ)) := by
  unfold rowR Rcap zS; push_cast; rfl

/-- With no capped part the capped rows are the pattern rows of `GridCase`. -/
theorem capRows_empty (rs : List ℕ) (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ) (n : ℕ) :
    capRows rs parts mult ∅ n = patRows rs parts mult n := by
  simp [capRows, patRows, rowR]

/-- The capped parts are parts. -/
theorem wKc_sub (weights : List ℕ) (caps : List (Option ℕ)) : wKc weights caps ⊆ wParts weights := by
  intro S hS
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hS
  have hi' := (mem_filter.1 hi).1
  exact mem_image.2 ⟨i, mem_range.2 (lt_of_lt_of_le (mem_range.1 hi') (min_le_left _ _)), rfl⟩

/-- The parts are sets of core positions `< n` when `weights.length < 2 ^ n`. -/
theorem wParts_sub (weights : List ℕ) (n : ℕ) (h : weights.length < 2 ^ n) :
    ∀ S ∈ wParts weights, S ⊆ range n := by
  intro S hS c hc
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hS
  obtain ⟨-, hb⟩ := mem_filter.1 hc
  rw [mem_range]
  by_contra hcn
  have hlt : i + 1 < 2 ^ c :=
    lt_of_le_of_lt (Nat.succ_le_of_lt (mem_range.1 hi))
      (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [Nat.testBit_lt_two_pow hlt] at hb
  exact Bool.false_ne_true hb

/-! ## The cases

For each key: the rows of the kernel run (`GridRun.Grid<key>.rows`) are the capped pattern rows
with the translated parts. The decisions are small (at most four rows). -/

/-- `5t`: `('plain', (2,), (3,), (2,), {5}, 0)`; centre `5`, `m = 3`, `r = 2`, cap `2`. -/
theorem rows_5t : Grid5t.rows.map CRow.toRow =
    capRows [2] (wParts [3]) (wMult [3]) (wKc [3] [some 2]) 1 := by decide

/-- `5f`: `('5f', (3,), (4,), (2,), {5}, 0)` (cap `r - 1 = 2`, the saturated bound is separate). -/
theorem rows_5f : Grid5f.rows.map CRow.toRow =
    capRows [3] (wParts [4]) (wMult [4]) (wKc [4] [some 2]) 1 := by decide

/-- `7f`: `('7f', (4,), (4,), (3,), {7}, 0)` (cap `r - 1 = 3`). -/
theorem rows_7f : Grid7f.rows.map CRow.toRow =
    capRows [4] (wParts [4]) (wMult [4]) (wKc [4] [some 3]) 1 := by decide

/-- `7n`: `('plain', (3,), (4,), (None,), {5, 7}, 0)`, no cap. -/
theorem rows_7n : Grid7n.rows.map CRow.toRow =
    capRows [3] (wParts [4]) (wMult [4]) (wKc [4] [none]) 1 := by decide

/-- `7m`: `('ns', (6,), (4,), (4,), {7}, 0)`. -/
theorem rows_7m : Grid7m.rows.map CRow.toRow =
    capRows [6] (wParts [4]) (wMult [4]) (wKc [4] [some 4]) 1 := by decide

/-- `57`: `('plain', (3, 5), (2, 2, 4), (3, 5, 15), {5, 7}, 4)`. -/
theorem rows_57 : Grid57.rows.map CRow.toRow =
    capRows [3, 5] (wParts [2, 2, 4]) (wMult [2, 2, 4]) (wKc [2, 2, 4] [some 3, some 5, some 15]) 2 := by
  decide

/-- `511`: `('plain', (3, 9), (2, 2, 4), (None,)*3, {5, 11}, 4)`. -/
theorem rows_511 : Grid511.rows.map CRow.toRow =
    capRows [3, 9] (wParts [2, 2, 4]) (wMult [2, 2, 4]) (wKc [2, 2, 4] [none, none, none]) 2 := by
  decide

/-- `5g`: `('plain', (3, 11), (2, 2, 4), (3, None, None), {5}, 4)`. -/
theorem rows_5g : Grid5g.rows.map CRow.toRow =
    capRows [3, 11] (wParts [2, 2, 4]) (wMult [2, 2, 4]) (wKc [2, 2, 4] [some 3, none, none]) 2 := by
  decide

/-- `7g`: `('plain', (5, 9), (2, 2, 4), (None,)*3, {7}, 4)`. -/
theorem rows_7g : Grid7g.rows.map CRow.toRow =
    capRows [5, 9] (wParts [2, 2, 4]) (wMult [2, 2, 4]) (wKc [2, 2, 4] [none, none, none]) 2 := by
  decide

/-- `gg`: `('plain', (9, 11), (2, 2, 4), (None,)*3, set(), 4)`. -/
theorem rows_gg : Gridgg.rows.map CRow.toRow =
    capRows [9, 11] (wParts [2, 2, 4]) (wMult [2, 2, 4]) (wKc [2, 2, 4] [none, none, none]) 2 := by
  decide

/-- `35a0` … `35a4`: `('ab', (2, 3), (1, 2, 2), caps, {5}, 0)`; all three parts capped (the caps
`(0,0,6), (0,1,5), (1,2,4), (1,3,3), (2,3,2)` only enter through `finite_bound_35a<i>`). -/
theorem rows_35a (c₀ c₁ c₂ : ℕ) : Grid35a.rows.map CRow.toRow =
    capRows [2, 3] (wParts [1, 2, 2]) (wMult [1, 2, 2])
      (wKc [1, 2, 2] [some c₀, some c₁, some c₂]) 2 := by
  have : wKc [1, 2, 2] [some c₀, some c₁, some c₂] = wKc [1, 2, 2] [some 0, some 0, some 6] := by
    unfold wKc; congr 1
  rw [this]; decide

/-- `35c0`, `35c1`: `('c', (2, 3), (0, 2, 2), (None, c₁, c₂), {5}, 2)`. -/
theorem rows_35c (c₁ c₂ : ℕ) : Grid35c.rows.map CRow.toRow =
    capRows [2, 3] (wParts [0, 2, 2]) (wMult [0, 2, 2]) (wKc [0, 2, 2] [none, some c₁, some c₂]) 2 := by
  have : wKc [0, 2, 2] [none, some c₁, some c₂] = wKc [0, 2, 2] [none, some 0, some 4] := by
    unfold wKc; congr 1
  rw [this]; decide

/-- `35c2`: `('c', (2, 2), (0, 2, 2), (None, 2, 2), {5}, 0)`. -/
theorem rows_35c2 : Grid35c2.rows.map CRow.toRow =
    capRows [2, 2] (wParts [0, 2, 2]) (wMult [0, 2, 2]) (wKc [0, 2, 2] [none, some 2, some 2]) 2 := by
  decide

/-! ### The uncapped cases as `GridCase.patRows` -/

theorem patRows_7n : Grid7n.rows.map CRow.toRow = patRows [3] (wParts [4]) (wMult [4]) 1 := by
  decide
theorem patRows_511 : Grid511.rows.map CRow.toRow =
    patRows [3, 9] (wParts [2, 2, 4]) (wMult [2, 2, 4]) 2 := by decide
theorem patRows_7g : Grid7g.rows.map CRow.toRow =
    patRows [5, 9] (wParts [2, 2, 4]) (wMult [2, 2, 4]) 2 := by decide
theorem patRows_gg : Gridgg.rows.map CRow.toRow =
    patRows [9, 11] (wParts [2, 2, 4]) (wMult [2, 2, 4]) 2 := by decide

/-! ### The concrete parts (paper, Section 5) -/

/-- One small centre: the single part `{0}` with multiplicity `m`. -/
theorem parts_one (m : ℕ) : wParts [m] = {{0}} ∧ wMult [m] {0} = m := by
  have h1 : partSet 1 = {0} := by decide
  refine ⟨by simp [wParts, h1], by simp [wMult, h1]⟩

/-- Two centres and the `3,5` grids: the parts `{0}, {1}, {0, 1}` with multiplicities `(a, b, c)`. -/
theorem parts_two (a b c : ℕ) : wParts [a, b, c] = {{0}, {1}, {0, 1}} ∧
    wMult [a, b, c] {0} = a ∧ wMult [a, b, c] {1} = b ∧ wMult [a, b, c] {0, 1} = c := by
  have h1 : partSet 1 = {0} := by decide
  have h2 : partSet 2 = {1} := by decide
  have h3 : partSet 3 = {0, 1} := by decide
  have h01 : ({0} : Finset ℕ) ≠ {1} := by decide
  have h02 : ({0} : Finset ℕ) ≠ {0, 1} := by decide
  have h12 : ({1} : Finset ℕ) ≠ {0, 1} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [wParts, List.length_cons, List.length_nil]
    rw [show range 3 = {0, 1, 2} from by decide]
    simp [h1, h2, h3]
  all_goals simp [wMult, Finset.sum_range_succ, h1, h2, h3, h01, h02, h12, h01.symm, h02.symm,
    h12.symm]

/-- The parts of one small centre are all nonempty sets of the one core position
(the form used by `CaseInst.count_of`). -/
theorem wParts_one_powerset (m : ℕ) : wParts [m] = (range 1).powerset.erase ∅ := by
  rw [(parts_one m).1]; decide

/-- The parts of two core positions are all nonempty sets of the two positions. -/
theorem wParts_two_powerset (a b c : ℕ) : wParts [a, b, c] = (range 2).powerset.erase ∅ := by
  rw [(parts_two a b c).1]; decide

/-- The capped parts of the cases with caps. -/
theorem wKc_cases :
    wKc [3] [some 2] = {{0}} ∧ wKc [4] [none] = ∅ ∧
    wKc [2, 2, 4] [some 3, some 5, some 15] = {{0}, {1}, {0, 1}} ∧
    wKc [2, 2, 4] [none, none, none] = ∅ ∧
    wKc [2, 2, 4] [some 3, none, none] = {{0}} ∧
    wKc [0, 2, 2] [none, some 0, some 4] = {{1}, {0, 1}} := by
  decide

/-! ## The dictionary of `NDCS/GridBridgeRows.lean`

`GridBridge.grid_cap_bridge` is stated with `GridBridge.partsOf`, `multOf`, `KcOf` (bit masks
`pmask n i` of `i + 1` below `n`). Under `weights.length < 2 ^ n` (true for every key, checked by
`decide`) they coincide with `wParts`, `wMult`, `wKc` of this file, so the `GridCapHyp` built by
`CaseInst.gridCapHyp_of` with these parts is literally the one the bridge consumes. -/

open GridBridge in
theorem partSet_eq_pmask (n i : ℕ) (h : i + 1 < 2 ^ n) : partSet (i + 1) = pmask n i := by
  ext c
  simp only [partSet, pmask, mem_filter, mem_range]
  constructor
  · rintro ⟨_, hb⟩
    refine ⟨?_, hb⟩
    by_contra hc
    rw [testBit_high (i + 1) n c h (not_lt.mp hc)] at hb
    exact absurd hb (by simp)
  · rintro ⟨_, hb⟩
    refine ⟨?_, hb⟩
    by_contra hc
    have : i + 1 < 2 ^ c :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc))
    rw [Nat.testBit_lt_two_pow this] at hb
    exact absurd hb (by simp)

open GridBridge in
theorem wParts_eq_partsOf (n : ℕ) (weights : List ℕ) (hw : weights.length < 2 ^ n) :
    wParts weights = partsOf n weights.length := by
  unfold wParts partsOf
  apply image_congr
  intro i hi
  exact partSet_eq_pmask n i (by have := mem_range.1 hi; omega)

open GridBridge in
theorem wMult_eq_multOf (n : ℕ) (weights : List ℕ) (hw : weights.length < 2 ^ n) :
    wMult weights = multOf n weights := by
  funext S
  unfold wMult multOf
  rw [sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [partSet_eq_pmask n i (by have := mem_range.1 hi; omega)]

open GridBridge in
theorem wKc_eq_KcOf (n : ℕ) (weights : List ℕ) (caps : List (Option ℕ))
    (hw : weights.length < 2 ^ n) : wKc weights caps = KcOf n weights caps := by
  unfold wKc KcOf capIdx capd
  apply image_congr
  intro i hi
  have := mem_range.1 (mem_filter.1 hi).1
  exact partSet_eq_pmask n i (by have := min_le_left weights.length caps.length; omega)

end CaseInst

end NDCS
