/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Sections 5.2, 7 and 8: the certificate entries `5big`, `7big`, `11big`, `bigbig`,
# `star_small`, `star_large` with the continuation

This file assembles, for the outputs of `multiple('plain')` and `large('ns')` of
`verification/experiments/verify_general.py`, the kernel-checked finite parts
(`NDCS/MixedRun*.lean`), the initial term, the continuation past `N = 2500` (`ContRun.contTail`,
through `Mixed.row_tail`) and `EPS = 10^33`.

## The values

The continuation used here is that of `NDCS/ContRun.lean`: the masses at `N` of the finite run
(`aN`), the third moment at `N` from the moment program (`GridRun.truncGo`, first component), and the
constant `Ctail` (exact primes up to `2^25` and the analytic tail beyond) in place of the paper's
`h³ m3(J)/(1000 J²)`. Two further differences with the Python code, both in the safe direction:
the Python continuation of `multiple()` re-runs the masses over *all* stages (including the skipped
`5` or `7`), whereas here the masses of the finite run itself are used (the exact law of `J'`); and
the moment after `e` geometric factors is `⌈m 16^e/9^e⌉` (`Mixed.momE`, `E 8^G = 16/9`).

For every entry the resulting value is **below** the certificate value of
`general17_certificate.json` (`value_le`):

* `5big`: `948865021548306659816520930252114323794172` (certificate `957978018676173613229174077384486607152265`)
* `7big`: `771463076196377066216400252853536008497369` (certificate `776446793793693802124468916952473788285746`)
* `11big`: `860339086908007759864073510884359010009136` (certificate `860612241894867022585251007171974392221186`)
* `bigbig`: `739558605452245433021532162136373020482229` (certificate `739864650529359178396892254915762499736138`)
* `star_small`: `969185950666032487310035801834567137881462` (certificate `969794628055616456957930236724561993192490`)
* `star_large`: `844070734210389539033954714156061030622619` (certificate `844679411599973508681849149046055885933647`)

## The statements

For each key of `multiple()` (`T5big`, …): `bound`: for any truncation `T` of the laws and any
increasing list `l₃` of primes beyond `2^25`,

`(4 W (17/16)^c + W · multEx … + W · ∑_rows w E[cost beyond N at h 2^{J' + G_1 + … + G_e}; J' < 45]) / (r₁ r₂)
  ≤ value - EPS`,

where `multEx` is the exact expected stage cost of `NDCS/MixedProg.lean` on `J' < 45` and `vN` the
exact law of `J'` at `N`. For `large()` (`TLarge`): `small_bound` (centres `11`, `13`) and
`large_bound` (centres `p ≥ 17` or beyond `N`) with the tail `E[cost beyond N at 4 · 2^{J'}]`.

## Kernel time

Measured with `lake env lean` (several other Lean processes running on the machine): each run file
`NDCS/MixedRun5big.lean`, `7big`, `bigbig`, `Large` took 7 to 11 minutes of wall time (ten chunks of
about 25 s of kernel checking each for `multiple()`, about 100 ms per stage), `11big` longer under
heavy load; this file a few minutes (the moment runs and the `contTail` evaluations).

**Not included** (as for the grid certificates, see `lean/ROADMAP.md`, gaps 1 and 3): the mass at
`J' ≥ 45` (in the finite part and at `N`); the paper absorbs it in `EPS`. The margin `value_le`
leaves room for it.
-/
import NDCS.MixedTailGen
import NDCS.MixedRun5big
import NDCS.MixedRun7big
import NDCS.MixedRun11big
import NDCS.MixedRunbigbig
import NDCS.MixedRunLarge

namespace NDCS

namespace Mixed

open Finset CertStep GridCert GridRun ContRun Continuation

/-- `W` times the weighted continuation of the rows is at most the weighted sum of `contTail`. -/
theorem rows_tail_sum (T : ℕ → ℕ) (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·))
    (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) (a : List ℕ) (v : ℕ → ℝ) (hv0 : ∀ j, 0 ≤ v j)
    (hva : ∀ i < a.length, (Wsc : ℝ) * v i ≤ a.getD i 0) (m : ℕ)
    (hm : (Wsc : ℝ) * ∑ j ∈ range a.length, v j * 8 ^ j ≤ m) :
    ∀ rows : List MRow, (∀ ρ ∈ rows, ρ.e ≤ 2 ∧ 1 ≤ ρ.h) →
    (Wsc : ℝ) * (rows.map fun ρ => (ρ.w : ℝ) * ∑ j ∈ range a.length, shiftN ρ.e v j *
        cost T (stagesN ++ (stagesJ ++ l₃)) ((ρ.h : ℝ) * 2 ^ j)).sum ≤
      ((rows.map fun ρ => ρ.w * contTail ρ.h (pick a (shift a) (shift (shift a)) ρ.e)
        (momE m ρ.e)).sum : ℕ)
  | [], _ => by simp
  | ρ :: ρs, hr => by
    have h1 := row_tail T l₃ h₃ h₃p a v hv0 hva m hm ρ.e (hr ρ (List.mem_cons_self ..)).1 ρ.h
      (hr ρ (List.mem_cons_self ..)).2
    have h2 := rows_tail_sum T l₃ h₃ h₃p a v hv0 hva m hm ρs
      (fun r hr' => hr r (List.mem_cons_of_mem _ hr'))
    simp only [List.map_cons, List.sum_cons]
    push_cast at h1 h2 ⊢
    have hw : (0 : ℝ) ≤ ρ.w := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h1 hw
    nlinarith

theorem pick_zero (a b c : List ℕ) : pick a b c 0 = a := rfl

theorem shiftN_zero (v : ℕ → ℝ) : shiftN 0 v = v := rfl

theorem delta0_nonneg (j : ℕ) : 0 ≤ delta0 j := by unfold delta0; split_ifs <;> norm_num

theorem Wsc_eq' : ((10 ^ 42 : ℕ) : ℝ) = (Wsc : ℝ) := by rw [Wsc_eq]

theorem initial_moment : ∑ j ∈ range 45, ((10 ^ 42 : ℕ) : ℝ) * delta0 j * 8 ^ j ≤
    ((10 ^ 42 : ℕ) : ℝ) := by
  rw [sum_range_succ']
  simp [delta0]

theorem stagePrimes_ge2 : ∀ q ∈ stagePrimes, 2 ≤ q := fun q hq => by
  have := stagePrimes_ge q hq; omega

namespace T5big

open M5big

/-- The moment bound at `N` (`truncGo`, first component). -/
def mN : ℕ := 5515879455623440314365602459041007805955930489515

set_option maxRecDepth 100000 in
theorem mom_run : (truncGo 0 45 (10 ^ 42) skip schedPlain stagePrimes 3 (10 ^ 42) 0).1 = mN := by
  rw [stagePrimes_eq]; decide +kernel

/-- The exact law of `J'` at the stage `N`. -/
noncomputable def vN : ℕ → ℝ := lawGo skip schedPlain stagePrimes 3 delta0

theorem aN_length : aN.length = 45 := by decide +kernel

theorem vN_nonneg (j : ℕ) : 0 ≤ vN j :=
  lawGo_nonneg _ _ _ _ _ stagePrimes_ge2 delta0_nonneg j

theorem vN_dom : ∀ i < aN.length, (Wsc : ℝ) * vN i ≤ aN.getD i 0 := by
  have h := (multGo_masses rows skip schedPlain stagePrimes 3 (initial (10 ^ 42) 45) 0
    (fun i => ((10 ^ 42 : ℕ) : ℝ) * delta0 i) stagePrimes_ge2 (initial_dom _ _)).2
  rw [lawGo_smul, run_aN] at h
  intro i hi
  have hi' : i < (initial (10 ^ 42) 45).length := by rw [aN_length] at hi; exact hi
  have := h i hi'
  rw [Wsc_eq'] at this
  exact this

theorem vN_mom : (Wsc : ℝ) * ∑ j ∈ range aN.length, vN j * 8 ^ j ≤ mN := by
  have h := lawGo_moment 0 45 (10 ^ 42) (by norm_num) skip schedPlain 45 stagePrimes 3 (10 ^ 42) 0
    (fun i => ((10 ^ 42 : ℕ) : ℝ) * delta0 i) (fun q hq => stagePrimes_ge q hq)
    (fun j => mul_nonneg (by positivity) (delta0_nonneg j)) initial_moment
  rw [lawGo_smul, mom_run] at h
  rw [aN_length, mul_sum, ← Wsc_eq']
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl; intro j _; unfold vN; ring

set_option maxRecDepth 100000 in
/-- The continuation term `∑_rows w · contTail`. -/
theorem tails_eq : (rows.map fun ρ => ρ.w * contTail ρ.h (pick aN (shift aN) (shift (shift aN)) ρ.e)
    (momE mN ρ.e)).sum = 279898429578600191084073259148881481833892 := by
  decide +kernel

/-- The value: `⌈(init + tot + tails)/(r₁ r₂)⌉ + EPS`. -/
theorem value_eq : cdiv (4250000000000000000000000000000000000000000 + 35322432433450279521209805811439920117521304 + 279898429578600191084073259148881481833892) 42 + 10 ^ 33 = 948865021548306659816520930252114323794172 := by
  norm_num [cdiv]

/-- The value is below the certificate entry `5big`. -/
theorem value_le : 948865021548306659816520930252114323794172 ≤ 957978018676173613229174077384486607152265 := by norm_num

/-- **The entry `5big`.** Initial term, exact stage costs on `J' < 45` and the continuation beyond
`N`, normalised by `r₁ r₂ = 42`, are at most `value - EPS`. -/
theorem bound (T : ℕ → ℕ) (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·))
    (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) :
    (4 * (10 ^ 42 : ℝ) * (17 / 16) ^ 1 + 10 ^ 42 * multEx rows skip schedPlain 45 stagePrimes 3 delta0
      + 10 ^ 42 * (rows.map fun ρ => (ρ.w : ℝ) * ∑ j ∈ range 45, shiftN ρ.e vN j *
          cost T (stagesN ++ (stagesJ ++ l₃)) ((ρ.h : ℝ) * 2 ^ j)).sum) / 42 ≤
      ((948865021548306659816520930252114323794172 - 10 ^ 33 : ℕ) : ℝ) := by
  have h1 := initial_contribution (10 ^ 42) 1
  have h2 := finite_bound
  have h3 := rows_tail_sum T l₃ h₃ h₃p aN vN vN_nonneg vN_dom mN vN_mom rows (by decide)
  rw [tails_eq, aN_length, Wsc_eq] at h3
  have hc : ((4250000000000000000000000000000000000000000 + 35322432433450279521209805811439920117521304 + 279898429578600191084073259148881481833892 : ℕ) : ℝ) / 42 ≤
      (cdiv (4250000000000000000000000000000000000000000 + 35322432433450279521209805811439920117521304 + 279898429578600191084073259148881481833892) 42 : ℕ) := le_cdiv _ _ (by norm_num)
  have hv : cdiv (4250000000000000000000000000000000000000000 + 35322432433450279521209805811439920117521304 + 279898429578600191084073259148881481833892) 42 = 948865021548306659816520930252114323794172 - 10 ^ 33 := by
    rw [← value_eq, Nat.add_sub_cancel]
  rw [hv] at hc
  have hi : cdiv (4 * 10 ^ 42 * 17 ^ 1) (16 ^ 1) = 4250000000000000000000000000000000000000000 := by norm_num [cdiv]
  rw [hi] at h1
  refine le_trans ?_ hc
  apply div_le_div_of_nonneg_right _ (by norm_num)
  push_cast at h1 h2 h3 ⊢
  linarith

end T5big

namespace T7big

open M7big

/-- The moment bound at `N` (`truncGo`, first component). -/
def mN : ℕ := 7000923924445135783617880044167432984482525834512

set_option maxRecDepth 100000 in
theorem mom_run : (truncGo 0 45 (10 ^ 42) skip schedPlain stagePrimes 3 (10 ^ 42) 0).1 = mN := by
  rw [stagePrimes_eq]; decide +kernel

/-- The exact law of `J'` at the stage `N`. -/
noncomputable def vN : ℕ → ℝ := lawGo skip schedPlain stagePrimes 3 delta0

theorem aN_length : aN.length = 45 := by decide +kernel

theorem vN_nonneg (j : ℕ) : 0 ≤ vN j :=
  lawGo_nonneg _ _ _ _ _ stagePrimes_ge2 delta0_nonneg j

theorem vN_dom : ∀ i < aN.length, (Wsc : ℝ) * vN i ≤ aN.getD i 0 := by
  have h := (multGo_masses rows skip schedPlain stagePrimes 3 (initial (10 ^ 42) 45) 0
    (fun i => ((10 ^ 42 : ℕ) : ℝ) * delta0 i) stagePrimes_ge2 (initial_dom _ _)).2
  rw [lawGo_smul, run_aN] at h
  intro i hi
  have hi' : i < (initial (10 ^ 42) 45).length := by rw [aN_length] at hi; exact hi
  have := h i hi'
  rw [Wsc_eq'] at this
  exact this

theorem vN_mom : (Wsc : ℝ) * ∑ j ∈ range aN.length, vN j * 8 ^ j ≤ mN := by
  have h := lawGo_moment 0 45 (10 ^ 42) (by norm_num) skip schedPlain 45 stagePrimes 3 (10 ^ 42) 0
    (fun i => ((10 ^ 42 : ℕ) : ℝ) * delta0 i) (fun q hq => stagePrimes_ge q hq)
    (fun j => mul_nonneg (by positivity) (delta0_nonneg j)) initial_moment
  rw [lawGo_smul, mom_run] at h
  rw [aN_length, mul_sum, ← Wsc_eq']
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl; intro j _; unfold vN; ring

set_option maxRecDepth 100000 in
/-- The continuation term `∑_rows w · contTail`. -/
theorem tails_eq : (rows.map fun ρ => ρ.w * contTail ρ.h (pick aN (shift aN) (shift (shift aN)) ρ.e)
    (momE mN ρ.e)).sum = 377007273399405456255719512174255821304032 := by
  decide +kernel

/-- The value: `⌈(init + tot + tails)/(r₁ r₂)⌉ + EPS`. -/
theorem value_eq : cdiv (4250000000000000000000000000000000000000000 + 49375407990346989178892298187573264773511754 + 377007273399405456255719512174255821304032) 70 + 10 ^ 33 = 771463076196377066216400252853536008497369 := by
  norm_num [cdiv]

/-- The value is below the certificate entry `7big`. -/
theorem value_le : 771463076196377066216400252853536008497369 ≤ 776446793793693802124468916952473788285746 := by norm_num

/-- **The entry `7big`.** Initial term, exact stage costs on `J' < 45` and the continuation beyond
`N`, normalised by `r₁ r₂ = 70`, are at most `value - EPS`. -/
theorem bound (T : ℕ → ℕ) (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·))
    (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) :
    (4 * (10 ^ 42 : ℝ) * (17 / 16) ^ 1 + 10 ^ 42 * multEx rows skip schedPlain 45 stagePrimes 3 delta0
      + 10 ^ 42 * (rows.map fun ρ => (ρ.w : ℝ) * ∑ j ∈ range 45, shiftN ρ.e vN j *
          cost T (stagesN ++ (stagesJ ++ l₃)) ((ρ.h : ℝ) * 2 ^ j)).sum) / 70 ≤
      ((771463076196377066216400252853536008497369 - 10 ^ 33 : ℕ) : ℝ) := by
  have h1 := initial_contribution (10 ^ 42) 1
  have h2 := finite_bound
  have h3 := rows_tail_sum T l₃ h₃ h₃p aN vN vN_nonneg vN_dom mN vN_mom rows (by decide)
  rw [tails_eq, aN_length, Wsc_eq] at h3
  have hc : ((4250000000000000000000000000000000000000000 + 49375407990346989178892298187573264773511754 + 377007273399405456255719512174255821304032 : ℕ) : ℝ) / 70 ≤
      (cdiv (4250000000000000000000000000000000000000000 + 49375407990346989178892298187573264773511754 + 377007273399405456255719512174255821304032) 70 : ℕ) := le_cdiv _ _ (by norm_num)
  have hv : cdiv (4250000000000000000000000000000000000000000 + 49375407990346989178892298187573264773511754 + 377007273399405456255719512174255821304032) 70 = 771463076196377066216400252853536008497369 - 10 ^ 33 := by
    rw [← value_eq, Nat.add_sub_cancel]
  rw [hv] at hc
  have hi : cdiv (4 * 10 ^ 42 * 17 ^ 1) (16 ^ 1) = 4250000000000000000000000000000000000000000 := by norm_num [cdiv]
  rw [hi] at h1
  refine le_trans ?_ hc
  apply div_le_div_of_nonneg_right _ (by norm_num)
  push_cast at h1 h2 h3 ⊢
  linarith

end T7big

namespace T11big

open M11big

/-- The moment bound at `N` (`truncGo`, first component). -/
def mN : ℕ := 15168668502964460864505406762362771466378809119278

set_option maxRecDepth 100000 in
theorem mom_run : (truncGo 0 45 (10 ^ 42) skip schedPlain stagePrimes 3 (10 ^ 42) 0).1 = mN := by
  rw [stagePrimes_eq]; decide +kernel

/-- The exact law of `J'` at the stage `N`. -/
noncomputable def vN : ℕ → ℝ := lawGo skip schedPlain stagePrimes 3 delta0

theorem aN_length : aN.length = 45 := by decide +kernel

theorem vN_nonneg (j : ℕ) : 0 ≤ vN j :=
  lawGo_nonneg _ _ _ _ _ stagePrimes_ge2 delta0_nonneg j

theorem vN_dom : ∀ i < aN.length, (Wsc : ℝ) * vN i ≤ aN.getD i 0 := by
  have h := (multGo_masses rows skip schedPlain stagePrimes 3 (initial (10 ^ 42) 45) 0
    (fun i => ((10 ^ 42 : ℕ) : ℝ) * delta0 i) stagePrimes_ge2 (initial_dom _ _)).2
  rw [lawGo_smul, run_aN] at h
  intro i hi
  have hi' : i < (initial (10 ^ 42) 45).length := by rw [aN_length] at hi; exact hi
  have := h i hi'
  rw [Wsc_eq'] at this
  exact this

theorem vN_mom : (Wsc : ℝ) * ∑ j ∈ range aN.length, vN j * 8 ^ j ≤ mN := by
  have h := lawGo_moment 0 45 (10 ^ 42) (by norm_num) skip schedPlain 45 stagePrimes 3 (10 ^ 42) 0
    (fun i => ((10 ^ 42 : ℕ) : ℝ) * delta0 i) (fun q hq => stagePrimes_ge q hq)
    (fun j => mul_nonneg (by positivity) (delta0_nonneg j)) initial_moment
  rw [lawGo_smul, mom_run] at h
  rw [aN_length, mul_sum, ← Wsc_eq']
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl; intro j _; unfold vN; ring

set_option maxRecDepth 100000 in
/-- The continuation term `∑_rows w · contTail`. -/
theorem tails_eq : (rows.map fun ρ => ρ.w * contTail ρ.h (pick aN (shift aN) (shift (shift aN)) ρ.e)
    (momE mN ρ.e)).sum = 817896369392439337762202587643128295005386 := by
  decide +kernel

/-- The value: `⌈(init + tot + tails)/(r₁ r₂)⌉ + EPS`. -/
theorem value_eq : cdiv (4250000000000000000000000000000000000000000 + 103334828455016538405111059783786106966145663 + 817896369392439337762202587643128295005386) 126 + 10 ^ 33 = 860339086908007759864073510884359010009136 := by
  norm_num [cdiv]

/-- The value is below the certificate entry `11big`. -/
theorem value_le : 860339086908007759864073510884359010009136 ≤ 860612241894867022585251007171974392221186 := by norm_num

/-- **The entry `11big`.** Initial term, exact stage costs on `J' < 45` and the continuation beyond
`N`, normalised by `r₁ r₂ = 126`, are at most `value - EPS`. -/
theorem bound (T : ℕ → ℕ) (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·))
    (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) :
    (4 * (10 ^ 42 : ℝ) * (17 / 16) ^ 1 + 10 ^ 42 * multEx rows skip schedPlain 45 stagePrimes 3 delta0
      + 10 ^ 42 * (rows.map fun ρ => (ρ.w : ℝ) * ∑ j ∈ range 45, shiftN ρ.e vN j *
          cost T (stagesN ++ (stagesJ ++ l₃)) ((ρ.h : ℝ) * 2 ^ j)).sum) / 126 ≤
      ((860339086908007759864073510884359010009136 - 10 ^ 33 : ℕ) : ℝ) := by
  have h1 := initial_contribution (10 ^ 42) 1
  have h2 := finite_bound
  have h3 := rows_tail_sum T l₃ h₃ h₃p aN vN vN_nonneg vN_dom mN vN_mom rows (by decide)
  rw [tails_eq, aN_length, Wsc_eq] at h3
  have hc : ((4250000000000000000000000000000000000000000 + 103334828455016538405111059783786106966145663 + 817896369392439337762202587643128295005386 : ℕ) : ℝ) / 126 ≤
      (cdiv (4250000000000000000000000000000000000000000 + 103334828455016538405111059783786106966145663 + 817896369392439337762202587643128295005386) 126 : ℕ) := le_cdiv _ _ (by norm_num)
  have hv : cdiv (4250000000000000000000000000000000000000000 + 103334828455016538405111059783786106966145663 + 817896369392439337762202587643128295005386) 126 = 860339086908007759864073510884359010009136 - 10 ^ 33 := by
    rw [← value_eq, Nat.add_sub_cancel]
  rw [hv] at hc
  have hi : cdiv (4 * 10 ^ 42 * 17 ^ 1) (16 ^ 1) = 4250000000000000000000000000000000000000000 := by norm_num [cdiv]
  rw [hi] at h1
  refine le_trans ?_ hc
  apply div_le_div_of_nonneg_right _ (by norm_num)
  push_cast at h1 h2 h3 ⊢
  linarith

end T11big

namespace Tbigbig

open Mbigbig

/-- The moment bound at `N` (`truncGo`, first component). -/
def mN : ℕ := 15168668502964460864505406762362771466378809119278

set_option maxRecDepth 100000 in
theorem mom_run : (truncGo 0 45 (10 ^ 42) skip schedPlain stagePrimes 3 (10 ^ 42) 0).1 = mN := by
  rw [stagePrimes_eq]; decide +kernel

/-- The exact law of `J'` at the stage `N`. -/
noncomputable def vN : ℕ → ℝ := lawGo skip schedPlain stagePrimes 3 delta0

theorem aN_length : aN.length = 45 := by decide +kernel

theorem vN_nonneg (j : ℕ) : 0 ≤ vN j :=
  lawGo_nonneg _ _ _ _ _ stagePrimes_ge2 delta0_nonneg j

theorem vN_dom : ∀ i < aN.length, (Wsc : ℝ) * vN i ≤ aN.getD i 0 := by
  have h := (multGo_masses rows skip schedPlain stagePrimes 3 (initial (10 ^ 42) 45) 0
    (fun i => ((10 ^ 42 : ℕ) : ℝ) * delta0 i) stagePrimes_ge2 (initial_dom _ _)).2
  rw [lawGo_smul, run_aN] at h
  intro i hi
  have hi' : i < (initial (10 ^ 42) 45).length := by rw [aN_length] at hi; exact hi
  have := h i hi'
  rw [Wsc_eq'] at this
  exact this

theorem vN_mom : (Wsc : ℝ) * ∑ j ∈ range aN.length, vN j * 8 ^ j ≤ mN := by
  have h := lawGo_moment 0 45 (10 ^ 42) (by norm_num) skip schedPlain 45 stagePrimes 3 (10 ^ 42) 0
    (fun i => ((10 ^ 42 : ℕ) : ℝ) * delta0 i) (fun q hq => stagePrimes_ge q hq)
    (fun j => mul_nonneg (by positivity) (delta0_nonneg j)) initial_moment
  rw [lawGo_smul, mom_run] at h
  rw [aN_length, mul_sum, ← Wsc_eq']
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl; intro j _; unfold vN; ring

set_option maxRecDepth 100000 in
/-- The continuation term `∑_rows w · contTail`. -/
theorem tails_eq : (rows.map fun ρ => ρ.w * contTail ρ.h (pick aN (shift aN) (shift (shift aN)) ρ.e)
    (momE mN ρ.e)).sum = 1227884376813274484698202967765381450389442 := by
  decide +kernel

/-- The value: `⌈(init + tot + tails)/(r₁ r₂)⌉ + EPS`. -/
theorem value_eq : cdiv (4515625000000000000000000000000000000000000 + 139209977095826830387522100810963730564127348 + 1227884376813274484698202967765381450389442) 196 + 10 ^ 33 = 739558605452245433021532162136373020482229 := by
  norm_num [cdiv]

/-- The value is below the certificate entry `bigbig`. -/
theorem value_le : 739558605452245433021532162136373020482229 ≤ 739864650529359178396892254915762499736138 := by norm_num

/-- **The entry `bigbig`.** Initial term, exact stage costs on `J' < 45` and the continuation beyond
`N`, normalised by `r₁ r₂ = 196`, are at most `value - EPS`. -/
theorem bound (T : ℕ → ℕ) (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·))
    (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) :
    (4 * (10 ^ 42 : ℝ) * (17 / 16) ^ 2 + 10 ^ 42 * multEx rows skip schedPlain 45 stagePrimes 3 delta0
      + 10 ^ 42 * (rows.map fun ρ => (ρ.w : ℝ) * ∑ j ∈ range 45, shiftN ρ.e vN j *
          cost T (stagesN ++ (stagesJ ++ l₃)) ((ρ.h : ℝ) * 2 ^ j)).sum) / 196 ≤
      ((739558605452245433021532162136373020482229 - 10 ^ 33 : ℕ) : ℝ) := by
  have h1 := initial_contribution (10 ^ 42) 2
  have h2 := finite_bound
  have h3 := rows_tail_sum T l₃ h₃ h₃p aN vN vN_nonneg vN_dom mN vN_mom rows (by decide)
  rw [tails_eq, aN_length, Wsc_eq] at h3
  have hc : ((4515625000000000000000000000000000000000000 + 139209977095826830387522100810963730564127348 + 1227884376813274484698202967765381450389442 : ℕ) : ℝ) / 196 ≤
      (cdiv (4515625000000000000000000000000000000000000 + 139209977095826830387522100810963730564127348 + 1227884376813274484698202967765381450389442) 196 : ℕ) := le_cdiv _ _ (by norm_num)
  have hv : cdiv (4515625000000000000000000000000000000000000 + 139209977095826830387522100810963730564127348 + 1227884376813274484698202967765381450389442) 196 = 739558605452245433021532162136373020482229 - 10 ^ 33 := by
    rw [← value_eq, Nat.add_sub_cancel]
  rw [hv] at hc
  have hi : cdiv (4 * 10 ^ 42 * 17 ^ 2) (16 ^ 2) = 4515625000000000000000000000000000000000000 := by norm_num [cdiv]
  rw [hi] at h1
  refine le_trans ?_ hc
  apply div_le_div_of_nonneg_right _ (by norm_num)
  push_cast at h1 h2 h3 ⊢
  linarith

end Tbigbig

namespace TLarge

open MLarge

/-- The moment bound at `N` (`truncGo`, first component; schedule `ns`, no skipped stage). -/
def mN : ℕ := 8948965965232606895784150554299609389814803100103

set_option maxRecDepth 100000 in
theorem mom_run : (truncGo 0 45 (10 ^ 42) [] schedNs stagePrimes 3 (10 ^ 42) 0).1 = mN := by
  rw [stagePrimes_eq]; decide +kernel

/-- The exact law of `J'` at the stage `N` (all stages). -/
noncomputable def vN : ℕ → ℝ := lawGo [] schedNs stagePrimes 3 delta0

theorem aN_length : aN.length = 45 := by decide +kernel

theorem vN_nonneg (j : ℕ) : 0 ≤ vN j :=
  lawGo_nonneg _ _ _ _ _ stagePrimes_ge2 delta0_nonneg j

theorem vN_dom : ∀ i < aN.length, (Wsc : ℝ) * vN i ≤ aN.getD i 0 := by
  have h := (largeGo_masses schedNs 22 198 stagePrimes 3
    (initial (10 ^ 42) 45) (initial (10 ^ 42) 45) 0 0 0
    (fun i => ((10 ^ 42 : ℕ) : ℝ) * delta0 i) stagePrimes_ge2 (initial_dom _ _)).2
  rw [lawGo_smul, run_aN] at h
  intro i hi
  have hi' : i < (initial (10 ^ 42) 45).length := by rw [aN_length] at hi; exact hi
  have := h i hi'
  rw [Wsc_eq'] at this
  exact this

theorem vN_mom : (Wsc : ℝ) * ∑ j ∈ range aN.length, vN j * 8 ^ j ≤ mN := by
  have h := lawGo_moment 0 45 (10 ^ 42) (by norm_num) [] schedNs 45 stagePrimes 3 (10 ^ 42) 0
    (fun i => ((10 ^ 42 : ℕ) : ℝ) * delta0 i) (fun q hq => stagePrimes_ge q hq)
    (fun j => mul_nonneg (by positivity) (delta0_nonneg j)) initial_moment
  rw [lawGo_smul, mom_run] at h
  rw [aN_length, mul_sum, ← Wsc_eq']
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl; intro j _; unfold vN; ring

set_option maxRecDepth 100000 in
/-- The continuation `tail(ns)[4]` with the masses and moment of this run. -/
theorem ex_eq : contTail 4 aN mN = 18054594631681247151333818441952034795137 := by decide +kernel

/-- `star_small = reg + tail + EPS` is below the certificate entry. -/
theorem small_value_le : 951131355034351240158701983392615103086325 + 18054594631681247151333818441952034795137 + 10 ^ 33 = 969185950666032487310035801834567137881462 ∧ 969185950666032487310035801834567137881462 ≤ 969794628055616456957930236724561993192490 := by
  norm_num

/-- `star_large = max(before, heavy) + tail + EPS` is below the certificate entry. -/
theorem large_value_le : max 158365279921094938627355920443665304851813 826016138578708291882620895714108995827482 + 18054594631681247151333818441952034795137 + 10 ^ 33 = 844070734210389539033954714156061030622619 ∧
    844070734210389539033954714156061030622619 ≤ 844679411599973508681849149046055885933647 := by
  norm_num

theorem tail_bound (T : ℕ → ℕ) (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·))
    (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) :
    (10 ^ 42 : ℝ) * ∑ j ∈ range 45, vN j * cost T (stagesN ++ (stagesJ ++ l₃)) ((4 : ℕ) * 2 ^ j) ≤
      18054594631681247151333818441952034795137 := by
  have h := row_tail T l₃ h₃ h₃p aN vN vN_nonneg vN_dom mN vN_mom 0 (by norm_num) 4 (by norm_num)
  have hm : momE mN 0 = mN := by unfold momE cdiv; rw [pow_zero, pow_zero, mul_one]; omega
  rw [pick_zero, shiftN_zero, hm, ex_eq, aN_length] at h
  have h' := h
  have hW : (Wsc : ℝ) = 10 ^ 42 := by rw [Wsc_eq]; push_cast; ring
  rw [hW] at h'
  exact h'

/-- **`star_small`.** Centre `11` (`c = 5`) or `13` (`c = 6`): exact stage costs on `J' < 45` plus the
continuation at four copies, at most `star_small - EPS`. -/
theorem small_bound (c : ℕ) (hc : c = 5 ∨ c = 6) (T : ℕ → ℕ) (l₃ : List ℕ)
    (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) :
    (10 ^ 42 : ℝ) * regEx schedNs 45 c ((22 : ℕ) / (198 : ℕ) : ℝ) stagePrimes 3 delta0 delta0
      + (10 ^ 42 : ℝ) * ∑ j ∈ range 45, vN j * cost T (stagesN ++ (stagesJ ++ l₃)) ((4 : ℕ) * 2 ^ j)
      ≤ ((969185950666032487310035801834567137881462 - 10 ^ 33 : ℕ) : ℝ) := by
  have h1 := reg_bound c hc
  have h2 := tail_bound T l₃ h₃ h₃p
  norm_num at h1 h2 ⊢
  linarith

/-- **`star_large`.** Centre `p ≥ 17` at the stage `c`, or beyond `N`: at most `star_large - EPS`. -/
theorem large_bound (c : ℕ) (hc3 : 3 ≤ c) (hc : 2501 ≤ c ∨ 17 ≤ stagePrimes.getD (c - 3) 0)
    (T : ℕ → ℕ) (l₃ : List ℕ)
    (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) :
    (10 ^ 42 : ℝ) * heavyEx schedNs 45 c stagePrimes 3 delta0
      + (10 ^ 42 : ℝ) * ∑ j ∈ range 45, vN j * cost T (stagesN ++ (stagesJ ++ l₃)) ((4 : ℕ) * 2 ^ j)
      ≤ ((844070734210389539033954714156061030622619 - 10 ^ 33 : ℕ) : ℝ) := by
  have h1 := heavy_bound c hc3 hc
  have h2 := tail_bound T l₃ h₃ h₃p
  norm_num at h1 h2 ⊢
  linarith

end TLarge

end Mixed

end NDCS
