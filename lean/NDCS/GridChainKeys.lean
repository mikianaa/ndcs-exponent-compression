/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 8: the 18 grid certificates over all stages

For each of the 18 grid keys of `GRIDS` in `verification/experiments/verify_general.py`
(`5t, 5f, 7f, 7n, 57, 511, 5g, 7g, gg, 35a0, …, 35a4, 35c0, 35c1, 35c2, 7m`) this file proves

`total_bound_<key>`: for every selection `sel` in which each capped part `i` is present at no more
than `c_i` of the first `2498` non-skipped stages (`p_3, …, p_2500`; nothing is assumed beyond),
every strictly increasing list `l₃` of primes beyond `2^25`, and every truncation index `M`,

`(core + totalCost rows skip T np sel M (stagesN ++ (stagesJ ++ l₃))) / ∏ rs ≤ upper[key] / 10^42`,

where `upper[key]` is the entry of `verification/results/general17_certificate.json` and
`GridChain.totalCost` (`NDCS/GridChain.lean`) is the exact capped cost over **all** stages
`p_3, p_4, …` (the finite part, the kernel stages `p_2501, …, p_200000`, the primes of
`(p_200000, 2^25)` and `l₃`), with the untruncated laws `CertStep.lawPt` and the expectation restricted
to `J' < M` (it is nondecreasing in `M`, `GridChain.totalCost_mono`, and the full expected cost is
its supremum over `M`). The rows, the skipped
primes, the schedule, the cap sizes `c_i` and the core are those of the key, exactly as in
`finite_bound_<key>` of `NDCS/GridRun<key>.lean` (for `5f` and `7f` the caps are `rs - 1`, as in
`certify()`).

`upper_lt_<key>` records `1000 · upper[key] < 999 · 10^42`. Hence every grid key yields
`(core + totalCost) / ∏ rs < 999/1000 < 1`.

## Proof

For `M' = max M 45`, `GridChain.chain_total` with the kernel runs `run`, `trunc_run` of the per-key files gives
`core W + W totalCost ≤ base + extra + acc + ∑_rows w postBound(h, u_N, m_N)`. The right side is an
explicit natural number, and `num_<key>` checks by `decide +kernel` that it is at most
`∏ rs · upper[key]`; `totalCost_mono` passes from `M'` to `M`. In `postBound`, the continuation term replaces the term `after` of `grid()`;
the truncation term `acc` and the term for the masses at `J'_N ≥ 45` replace `EPS`.

## Slack

The slack `∏ rs · upper[key] - (base + extra + acc + ∑ w postBound)` (in units of `10^{-42}`) is
positive for every key, between about `1.7 · 10^{-2}` (`5t`) and `3.3 · 10^{-1}` (`511`) before the
division by `∏ rs` (values from `#eval` of the same expressions). It is much larger than `EPS`.
Two visible sources, not quantified separately here: the continuation is evaluated on the masses of
`J'_N` of the grid run itself, where the skipped stages are absent (Python's `tail(s)` steps the
masses through all stages), and `ContRun.Ctail` is smaller than the paper's moment term.

| key | namespace of the run | `∏ rs` | `upper[key]` |
| --- | --- | --- | --- |
| `35a0` | `Grid35a` | `6` | `852153048805322830555290390065536121579779` |
| `35a1` | `Grid35a` | `6` | `929263471921937897634753754358621776894535` |
| `35a2` | `Grid35a` | `6` | `977081399092806244973689328588313653645235` |
| `35a3` | `Grid35a` | `6` | `993803621315028467195911550810535875867457` |
| `35a4` | `Grid35a` | `6` | `992303621315028467195911550810535875867457` |
| `35c0` | `Grid35c` | `6` | `890473316384396352011320675721692140659643` |
| `35c1` | `Grid35c` | `6` | `987616624465204432819401483802500221467723` |
| `35c2` | `Grid35c2` | `4` | `996156289302218025174457784273495836422073` |
| `511` | `Grid511` | `27` | `820843235941727011084306755344098600933095` |
| `57` | `Grid57` | `15` | `918738715050042534391013953891188913541082` |
| `5f` | `Grid5f` | `3` | `958571666101142720083104306712001972355023` |
| `5g` | `Grid5g` | `33` | `909414590443257074074893769647752179583563` |
| `5t` | `Grid5t` | `2` | `947156854927843050183996495152125351374552` |
| `7f` | `Grid7f` | `4` | `998817788188793769902687773809240729832580` |
| `7g` | `Grid7g` | `45` | `908629784185389658288959427505181665638102` |
| `7m` | `Grid7m` | `6` | `728967469591113894376298161727955491752624` |
| `7n` | `Grid7n` | `3` | `736586541552730582317091601558846813630086` |
| `gg` | `Gridgg` | `99` | `897386615312894255759853869542387441668253` |

## How this is used downstream

The probabilistic side (`GridBridge*`, in progress: the slice criterion through `GridCase*`) is to prove
`1 ≤ (core + totalCost) / ∏ rs` for a covered slice of the corresponding case. With
`total_bound_<key>` and `upper_lt_<key>` this is a contradiction.
-/
import NDCS.GridRun35a
import NDCS.GridRun35c
import NDCS.GridRun35c2
import NDCS.GridRun511
import NDCS.GridRun57
import NDCS.GridRun5f
import NDCS.GridRun5g
import NDCS.GridRun5t
import NDCS.GridRun7f
import NDCS.GridRun7g
import NDCS.GridRun7m
import NDCS.GridRun7n
import NDCS.GridRungg
import NDCS.GridChain

namespace NDCS

namespace GridChain

open Finset CertStep GridCert GridRun ContRun

theorem Wsc_real : (Wsc : ℝ) = 10 ^ 42 := by norm_num [Wsc]

theorem Wsc_nat : (10 : ℕ) ^ 42 = Wsc := by norm_num [Wsc]

/-- From the scaled bound to the normalised one. -/
theorem finish (core norm U : ℕ) (x R : ℝ) (hnorm : 0 < norm)
    (h : (core * Wsc : ℝ) + Wsc * x ≤ R) (hR : R ≤ (norm : ℝ) * U) :
    ((core : ℝ) + x) / norm ≤ (U : ℝ) / 10 ^ 42 := by
  rw [Wsc_real] at h
  have hn : (0 : ℝ) < norm := by exact_mod_cast hnorm
  rw [div_le_div_iff₀ hn (by norm_num)]
  nlinarith

/-- The numeric check of `35a0`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_35a0 : Grid35a.st10.2.1 + extraOf [0, 0, 6] Grid35a.st10.2.2 + 7597362998987215414296 +
    (Grid35a.rows.map fun ρ => ρ.w * postBound ρ.h Grid35a.st10.1 4390705419340538435954445142414899688323461720441).sum ≤
      6 * 852153048805322830555290390065536121579779 := by
  decide +kernel

/-- `1000 · upper[35a0] < 999 · W`. -/
theorem upper_lt_35a0 : 1000 * 852153048805322830555290390065536121579779 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `35a0` over all stages.** -/
theorem total_bound_35a0 (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 3, keep (ctables [2, 3] [1, 2, 2] [some 0, some 0, some 6]) i = true →
      activeCount [5] sel i stagePrimes 3 ≤ ([0, 0, 6] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((0 : ℝ) + totalCost (ctables [2, 3] [1, 2, 2] [some 0, some 0, some 6]) [5] schedAb 3 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 6 ≤ (852153048805322830555290390065536121579779 : ℝ) / 10 ^ 42 := by
  rw [Grid35a.rows_35a0] at hsel ⊢
  have hrun := Grid35a.run
  rw [Wsc_nat] at hrun
  have htr := Grid35a.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid35a.rows [5] schedAb 3 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid35a.rows [5] schedAb 3 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((0 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid35a.rows [5] schedAb 3 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid35a.st10.2.1 : ℝ) + extraOf [0, 0, 6] Grid35a.st10.2.2 + (7597362998987215414296 : ℕ) +
        ((Grid35a.rows.map fun ρ => ρ.w * postBound ρ.h Grid35a.st10.1 4390705419340538435954445142414899688323461720441).sum : ℕ) :=
    chain_total Grid35a.rows Grid35a.skip schedAb Grid35a.zs [0, 0, 6] Grid35a.Cs 0 Grid35a.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid35a.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid35a.st10.2.1 + extraOf [0, 0, 6] Grid35a.st10.2.2 + 7597362998987215414296 +
      (Grid35a.rows.map fun ρ => ρ.w * postBound ρ.h Grid35a.st10.1 4390705419340538435954445142414899688323461720441).sum : ℕ) : ℝ) ≤
      ((6 * 852153048805322830555290390065536121579779 : ℕ) : ℝ) := Nat.cast_le.mpr num_35a0
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 0 6 852153048805322830555290390065536121579779 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `35a1`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_35a1 : Grid35a.st10.2.1 + extraOf [0, 1, 5] Grid35a.st10.2.2 + 7597362998987215414296 +
    (Grid35a.rows.map fun ρ => ρ.w * postBound ρ.h Grid35a.st10.1 4390705419340538435954445142414899688323461720441).sum ≤
      6 * 929263471921937897634753754358621776894535 := by
  decide +kernel

/-- `1000 · upper[35a1] < 999 · W`. -/
theorem upper_lt_35a1 : 1000 * 929263471921937897634753754358621776894535 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `35a1` over all stages.** -/
theorem total_bound_35a1 (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 3, keep (ctables [2, 3] [1, 2, 2] [some 0, some 1, some 5]) i = true →
      activeCount [5] sel i stagePrimes 3 ≤ ([0, 1, 5] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((0 : ℝ) + totalCost (ctables [2, 3] [1, 2, 2] [some 0, some 1, some 5]) [5] schedAb 3 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 6 ≤ (929263471921937897634753754358621776894535 : ℝ) / 10 ^ 42 := by
  rw [Grid35a.rows_35a1] at hsel ⊢
  have hrun := Grid35a.run
  rw [Wsc_nat] at hrun
  have htr := Grid35a.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid35a.rows [5] schedAb 3 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid35a.rows [5] schedAb 3 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((0 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid35a.rows [5] schedAb 3 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid35a.st10.2.1 : ℝ) + extraOf [0, 1, 5] Grid35a.st10.2.2 + (7597362998987215414296 : ℕ) +
        ((Grid35a.rows.map fun ρ => ρ.w * postBound ρ.h Grid35a.st10.1 4390705419340538435954445142414899688323461720441).sum : ℕ) :=
    chain_total Grid35a.rows Grid35a.skip schedAb Grid35a.zs [0, 1, 5] Grid35a.Cs 0 Grid35a.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid35a.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid35a.st10.2.1 + extraOf [0, 1, 5] Grid35a.st10.2.2 + 7597362998987215414296 +
      (Grid35a.rows.map fun ρ => ρ.w * postBound ρ.h Grid35a.st10.1 4390705419340538435954445142414899688323461720441).sum : ℕ) : ℝ) ≤
      ((6 * 929263471921937897634753754358621776894535 : ℕ) : ℝ) := Nat.cast_le.mpr num_35a1
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 0 6 929263471921937897634753754358621776894535 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `35a2`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_35a2 : Grid35a.st10.2.1 + extraOf [1, 2, 4] Grid35a.st10.2.2 + 7597362998987215414296 +
    (Grid35a.rows.map fun ρ => ρ.w * postBound ρ.h Grid35a.st10.1 4390705419340538435954445142414899688323461720441).sum ≤
      6 * 977081399092806244973689328588313653645235 := by
  decide +kernel

/-- `1000 · upper[35a2] < 999 · W`. -/
theorem upper_lt_35a2 : 1000 * 977081399092806244973689328588313653645235 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `35a2` over all stages.** -/
theorem total_bound_35a2 (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 3, keep (ctables [2, 3] [1, 2, 2] [some 1, some 2, some 4]) i = true →
      activeCount [5] sel i stagePrimes 3 ≤ ([1, 2, 4] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((0 : ℝ) + totalCost (ctables [2, 3] [1, 2, 2] [some 1, some 2, some 4]) [5] schedAb 3 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 6 ≤ (977081399092806244973689328588313653645235 : ℝ) / 10 ^ 42 := by
  rw [Grid35a.rows_35a2] at hsel ⊢
  have hrun := Grid35a.run
  rw [Wsc_nat] at hrun
  have htr := Grid35a.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid35a.rows [5] schedAb 3 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid35a.rows [5] schedAb 3 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((0 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid35a.rows [5] schedAb 3 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid35a.st10.2.1 : ℝ) + extraOf [1, 2, 4] Grid35a.st10.2.2 + (7597362998987215414296 : ℕ) +
        ((Grid35a.rows.map fun ρ => ρ.w * postBound ρ.h Grid35a.st10.1 4390705419340538435954445142414899688323461720441).sum : ℕ) :=
    chain_total Grid35a.rows Grid35a.skip schedAb Grid35a.zs [1, 2, 4] Grid35a.Cs 0 Grid35a.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid35a.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid35a.st10.2.1 + extraOf [1, 2, 4] Grid35a.st10.2.2 + 7597362998987215414296 +
      (Grid35a.rows.map fun ρ => ρ.w * postBound ρ.h Grid35a.st10.1 4390705419340538435954445142414899688323461720441).sum : ℕ) : ℝ) ≤
      ((6 * 977081399092806244973689328588313653645235 : ℕ) : ℝ) := Nat.cast_le.mpr num_35a2
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 0 6 977081399092806244973689328588313653645235 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `35a3`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_35a3 : Grid35a.st10.2.1 + extraOf [1, 3, 3] Grid35a.st10.2.2 + 7597362998987215414296 +
    (Grid35a.rows.map fun ρ => ρ.w * postBound ρ.h Grid35a.st10.1 4390705419340538435954445142414899688323461720441).sum ≤
      6 * 993803621315028467195911550810535875867457 := by
  decide +kernel

/-- `1000 · upper[35a3] < 999 · W`. -/
theorem upper_lt_35a3 : 1000 * 993803621315028467195911550810535875867457 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `35a3` over all stages.** -/
theorem total_bound_35a3 (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 3, keep (ctables [2, 3] [1, 2, 2] [some 1, some 3, some 3]) i = true →
      activeCount [5] sel i stagePrimes 3 ≤ ([1, 3, 3] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((0 : ℝ) + totalCost (ctables [2, 3] [1, 2, 2] [some 1, some 3, some 3]) [5] schedAb 3 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 6 ≤ (993803621315028467195911550810535875867457 : ℝ) / 10 ^ 42 := by
  rw [Grid35a.rows_35a3] at hsel ⊢
  have hrun := Grid35a.run
  rw [Wsc_nat] at hrun
  have htr := Grid35a.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid35a.rows [5] schedAb 3 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid35a.rows [5] schedAb 3 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((0 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid35a.rows [5] schedAb 3 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid35a.st10.2.1 : ℝ) + extraOf [1, 3, 3] Grid35a.st10.2.2 + (7597362998987215414296 : ℕ) +
        ((Grid35a.rows.map fun ρ => ρ.w * postBound ρ.h Grid35a.st10.1 4390705419340538435954445142414899688323461720441).sum : ℕ) :=
    chain_total Grid35a.rows Grid35a.skip schedAb Grid35a.zs [1, 3, 3] Grid35a.Cs 0 Grid35a.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid35a.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid35a.st10.2.1 + extraOf [1, 3, 3] Grid35a.st10.2.2 + 7597362998987215414296 +
      (Grid35a.rows.map fun ρ => ρ.w * postBound ρ.h Grid35a.st10.1 4390705419340538435954445142414899688323461720441).sum : ℕ) : ℝ) ≤
      ((6 * 993803621315028467195911550810535875867457 : ℕ) : ℝ) := Nat.cast_le.mpr num_35a3
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 0 6 993803621315028467195911550810535875867457 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `35a4`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_35a4 : Grid35a.st10.2.1 + extraOf [2, 3, 2] Grid35a.st10.2.2 + 7597362998987215414296 +
    (Grid35a.rows.map fun ρ => ρ.w * postBound ρ.h Grid35a.st10.1 4390705419340538435954445142414899688323461720441).sum ≤
      6 * 992303621315028467195911550810535875867457 := by
  decide +kernel

/-- `1000 · upper[35a4] < 999 · W`. -/
theorem upper_lt_35a4 : 1000 * 992303621315028467195911550810535875867457 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `35a4` over all stages.** -/
theorem total_bound_35a4 (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 3, keep (ctables [2, 3] [1, 2, 2] [some 2, some 3, some 2]) i = true →
      activeCount [5] sel i stagePrimes 3 ≤ ([2, 3, 2] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((0 : ℝ) + totalCost (ctables [2, 3] [1, 2, 2] [some 2, some 3, some 2]) [5] schedAb 3 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 6 ≤ (992303621315028467195911550810535875867457 : ℝ) / 10 ^ 42 := by
  rw [Grid35a.rows_35a4] at hsel ⊢
  have hrun := Grid35a.run
  rw [Wsc_nat] at hrun
  have htr := Grid35a.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid35a.rows [5] schedAb 3 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid35a.rows [5] schedAb 3 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((0 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid35a.rows [5] schedAb 3 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid35a.st10.2.1 : ℝ) + extraOf [2, 3, 2] Grid35a.st10.2.2 + (7597362998987215414296 : ℕ) +
        ((Grid35a.rows.map fun ρ => ρ.w * postBound ρ.h Grid35a.st10.1 4390705419340538435954445142414899688323461720441).sum : ℕ) :=
    chain_total Grid35a.rows Grid35a.skip schedAb Grid35a.zs [2, 3, 2] Grid35a.Cs 0 Grid35a.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid35a.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid35a.st10.2.1 + extraOf [2, 3, 2] Grid35a.st10.2.2 + 7597362998987215414296 +
      (Grid35a.rows.map fun ρ => ρ.w * postBound ρ.h Grid35a.st10.1 4390705419340538435954445142414899688323461720441).sum : ℕ) : ℝ) ≤
      ((6 * 992303621315028467195911550810535875867457 : ℕ) : ℝ) := Nat.cast_le.mpr num_35a4
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 0 6 992303621315028467195911550810535875867457 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `35c0`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_35c0 : Grid35c.st10.2.1 + extraOf [0, 0, 4] Grid35c.st10.2.2 + 5544622467178318411794 +
    (Grid35c.rows.map fun ρ => ρ.w * postBound ρ.h Grid35c.st10.1 4005469453425034300617208525147853974072877412541).sum ≤
      6 * 890473316384396352011320675721692140659643 := by
  decide +kernel

/-- `1000 · upper[35c0] < 999 · W`. -/
theorem upper_lt_35c0 : 1000 * 890473316384396352011320675721692140659643 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `35c0` over all stages.** -/
theorem total_bound_35c0 (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 3, keep (ctables [2, 3] [0, 2, 2] [none, some 0, some 4]) i = true →
      activeCount [5] sel i stagePrimes 3 ≤ ([0, 0, 4] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((2 : ℝ) + totalCost (ctables [2, 3] [0, 2, 2] [none, some 0, some 4]) [5] schedC 3 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 6 ≤ (890473316384396352011320675721692140659643 : ℝ) / 10 ^ 42 := by
  rw [Grid35c.rows_35c0] at hsel ⊢
  have hrun := Grid35c.run
  rw [Wsc_nat] at hrun
  have htr := Grid35c.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid35c.rows [5] schedC 3 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid35c.rows [5] schedC 3 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((2 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid35c.rows [5] schedC 3 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid35c.st10.2.1 : ℝ) + extraOf [0, 0, 4] Grid35c.st10.2.2 + (5544622467178318411794 : ℕ) +
        ((Grid35c.rows.map fun ρ => ρ.w * postBound ρ.h Grid35c.st10.1 4005469453425034300617208525147853974072877412541).sum : ℕ) :=
    chain_total Grid35c.rows Grid35c.skip schedC Grid35c.zs [0, 0, 4] Grid35c.Cs 2 Grid35c.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid35c.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid35c.st10.2.1 + extraOf [0, 0, 4] Grid35c.st10.2.2 + 5544622467178318411794 +
      (Grid35c.rows.map fun ρ => ρ.w * postBound ρ.h Grid35c.st10.1 4005469453425034300617208525147853974072877412541).sum : ℕ) : ℝ) ≤
      ((6 * 890473316384396352011320675721692140659643 : ℕ) : ℝ) := Nat.cast_le.mpr num_35c0
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 2 6 890473316384396352011320675721692140659643 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `35c1`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_35c1 : Grid35c.st10.2.1 + extraOf [0, 1, 3] Grid35c.st10.2.2 + 5544622467178318411794 +
    (Grid35c.rows.map fun ρ => ρ.w * postBound ρ.h Grid35c.st10.1 4005469453425034300617208525147853974072877412541).sum ≤
      6 * 987616624465204432819401483802500221467723 := by
  decide +kernel

/-- `1000 · upper[35c1] < 999 · W`. -/
theorem upper_lt_35c1 : 1000 * 987616624465204432819401483802500221467723 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `35c1` over all stages.** -/
theorem total_bound_35c1 (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 3, keep (ctables [2, 3] [0, 2, 2] [none, some 1, some 3]) i = true →
      activeCount [5] sel i stagePrimes 3 ≤ ([0, 1, 3] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((2 : ℝ) + totalCost (ctables [2, 3] [0, 2, 2] [none, some 1, some 3]) [5] schedC 3 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 6 ≤ (987616624465204432819401483802500221467723 : ℝ) / 10 ^ 42 := by
  rw [Grid35c.rows_35c1] at hsel ⊢
  have hrun := Grid35c.run
  rw [Wsc_nat] at hrun
  have htr := Grid35c.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid35c.rows [5] schedC 3 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid35c.rows [5] schedC 3 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((2 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid35c.rows [5] schedC 3 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid35c.st10.2.1 : ℝ) + extraOf [0, 1, 3] Grid35c.st10.2.2 + (5544622467178318411794 : ℕ) +
        ((Grid35c.rows.map fun ρ => ρ.w * postBound ρ.h Grid35c.st10.1 4005469453425034300617208525147853974072877412541).sum : ℕ) :=
    chain_total Grid35c.rows Grid35c.skip schedC Grid35c.zs [0, 1, 3] Grid35c.Cs 2 Grid35c.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid35c.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid35c.st10.2.1 + extraOf [0, 1, 3] Grid35c.st10.2.2 + 5544622467178318411794 +
      (Grid35c.rows.map fun ρ => ρ.w * postBound ρ.h Grid35c.st10.1 4005469453425034300617208525147853974072877412541).sum : ℕ) : ℝ) ≤
      ((6 * 987616624465204432819401483802500221467723 : ℕ) : ℝ) := Nat.cast_le.mpr num_35c1
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 2 6 987616624465204432819401483802500221467723 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `35c2`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_35c2 : Grid35c2.st10.2.1 + extraOf [0, 2, 2] Grid35c2.st10.2.2 + 4620518722648598676701 +
    (Grid35c2.rows.map fun ρ => ρ.w * postBound ρ.h Grid35c2.st10.1 4005469453425034300617208525147853974072877412541).sum ≤
      4 * 996156289302218025174457784273495836422073 := by
  decide +kernel

/-- `1000 · upper[35c2] < 999 · W`. -/
theorem upper_lt_35c2 : 1000 * 996156289302218025174457784273495836422073 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `35c2` over all stages.** -/
theorem total_bound_35c2 (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 3, keep (ctables [2, 2] [0, 2, 2] [none, some 2, some 2]) i = true →
      activeCount [5] sel i stagePrimes 3 ≤ ([0, 2, 2] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((0 : ℝ) + totalCost (ctables [2, 2] [0, 2, 2] [none, some 2, some 2]) [5] schedC 3 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 4 ≤ (996156289302218025174457784273495836422073 : ℝ) / 10 ^ 42 := by
  rw [Grid35c2.rows_35c2] at hsel ⊢
  have hrun := Grid35c2.run
  rw [Wsc_nat] at hrun
  have htr := Grid35c2.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid35c2.rows [5] schedC 3 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid35c2.rows [5] schedC 3 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((0 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid35c2.rows [5] schedC 3 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid35c2.st10.2.1 : ℝ) + extraOf [0, 2, 2] Grid35c2.st10.2.2 + (4620518722648598676701 : ℕ) +
        ((Grid35c2.rows.map fun ρ => ρ.w * postBound ρ.h Grid35c2.st10.1 4005469453425034300617208525147853974072877412541).sum : ℕ) :=
    chain_total Grid35c2.rows Grid35c2.skip schedC Grid35c2.zs [0, 2, 2] Grid35c2.Cs 0 Grid35c2.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid35c2.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid35c2.st10.2.1 + extraOf [0, 2, 2] Grid35c2.st10.2.2 + 4620518722648598676701 +
      (Grid35c2.rows.map fun ρ => ρ.w * postBound ρ.h Grid35c2.st10.1 4005469453425034300617208525147853974072877412541).sum : ℕ) : ℝ) ≤
      ((4 * 996156289302218025174457784273495836422073 : ℕ) : ℝ) := Nat.cast_le.mpr num_35c2
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 0 4 996156289302218025174457784273495836422073 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `511`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_511 : Grid511.st10.2.1 + extraOf [0, 0, 0] Grid511.st10.2.2 + 17497852131070237595084 +
    (Grid511.rows.map fun ρ => ρ.w * postBound ρ.h Grid511.st10.1 2757939727811720157182801229520503902977965589409).sum ≤
      27 * 820843235941727011084306755344098600933095 := by
  decide +kernel

/-- `1000 · upper[511] < 999 · W`. -/
theorem upper_lt_511 : 1000 * 820843235941727011084306755344098600933095 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `511` over all stages.** -/
theorem total_bound_511 (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 3, keep (ctables [3, 9] [2, 2, 4] [none, none, none]) i = true →
      activeCount [5, 11] sel i stagePrimes 3 ≤ ([0, 0, 0] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((4 : ℝ) + totalCost (ctables [3, 9] [2, 2, 4] [none, none, none]) [5, 11] schedPlain 3 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 27 ≤ (820843235941727011084306755344098600933095 : ℝ) / 10 ^ 42 := by
  rw [Grid511.rows_511] at hsel ⊢
  have hrun := Grid511.run
  rw [Wsc_nat] at hrun
  have htr := Grid511.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid511.rows [5, 11] schedPlain 3 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid511.rows [5, 11] schedPlain 3 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((4 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid511.rows [5, 11] schedPlain 3 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid511.st10.2.1 : ℝ) + extraOf [0, 0, 0] Grid511.st10.2.2 + (17497852131070237595084 : ℕ) +
        ((Grid511.rows.map fun ρ => ρ.w * postBound ρ.h Grid511.st10.1 2757939727811720157182801229520503902977965589409).sum : ℕ) :=
    chain_total Grid511.rows Grid511.skip schedPlain Grid511.zs [0, 0, 0] Grid511.Cs 4 Grid511.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid511.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid511.st10.2.1 + extraOf [0, 0, 0] Grid511.st10.2.2 + 17497852131070237595084 +
      (Grid511.rows.map fun ρ => ρ.w * postBound ρ.h Grid511.st10.1 2757939727811720157182801229520503902977965589409).sum : ℕ) : ℝ) ≤
      ((27 * 820843235941727011084306755344098600933095 : ℕ) : ℝ) := Nat.cast_le.mpr num_511
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 4 27 820843235941727011084306755344098600933095 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `57`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_57 : Grid57.st10.2.1 + extraOf [3, 5, 15] Grid57.st10.2.2 + 10278458283784991440637 +
    (Grid57.rows.map fun ρ => ρ.w * postBound ρ.h Grid57.st10.1 2545790517980049375861047288788157448902736844568).sum ≤
      15 * 918738715050042534391013953891188913541082 := by
  decide +kernel

/-- `1000 · upper[57] < 999 · W`. -/
theorem upper_lt_57 : 1000 * 918738715050042534391013953891188913541082 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `57` over all stages.** -/
theorem total_bound_57 (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 3, keep (ctables [3, 5] [2, 2, 4] [some 3, some 5, some 15]) i = true →
      activeCount [5, 7] sel i stagePrimes 3 ≤ ([3, 5, 15] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((4 : ℝ) + totalCost (ctables [3, 5] [2, 2, 4] [some 3, some 5, some 15]) [5, 7] schedPlain 3 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 15 ≤ (918738715050042534391013953891188913541082 : ℝ) / 10 ^ 42 := by
  rw [Grid57.rows_57] at hsel ⊢
  have hrun := Grid57.run
  rw [Wsc_nat] at hrun
  have htr := Grid57.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid57.rows [5, 7] schedPlain 3 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid57.rows [5, 7] schedPlain 3 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((4 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid57.rows [5, 7] schedPlain 3 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid57.st10.2.1 : ℝ) + extraOf [3, 5, 15] Grid57.st10.2.2 + (10278458283784991440637 : ℕ) +
        ((Grid57.rows.map fun ρ => ρ.w * postBound ρ.h Grid57.st10.1 2545790517980049375861047288788157448902736844568).sum : ℕ) :=
    chain_total Grid57.rows Grid57.skip schedPlain Grid57.zs [3, 5, 15] Grid57.Cs 4 Grid57.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid57.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid57.st10.2.1 + extraOf [3, 5, 15] Grid57.st10.2.2 + 10278458283784991440637 +
      (Grid57.rows.map fun ρ => ρ.w * postBound ρ.h Grid57.st10.1 2545790517980049375861047288788157448902736844568).sum : ℕ) : ℝ) ≤
      ((15 * 918738715050042534391013953891188913541082 : ℕ) : ℝ) := Nat.cast_le.mpr num_57
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 4 15 918738715050042534391013953891188913541082 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `5f`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_5f : Grid5f.st10.2.1 + extraOf [2] Grid5f.st10.2.2 + 2842784874240197256334 +
    (Grid5f.rows.map fun ρ => ρ.w * postBound ρ.h Grid5f.st10.1 3520536002592617557233212523635196558268143958682).sum ≤
      3 * 958571666101142720083104306712001972355023 := by
  decide +kernel

/-- `1000 · upper[5f] < 999 · W`. -/
theorem upper_lt_5f : 1000 * 958571666101142720083104306712001972355023 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `5f` over all stages.** -/
theorem total_bound_5f (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 1, keep (ctables [3] [4] [some 2]) i = true →
      activeCount [5] sel i stagePrimes 3 ≤ ([2] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((0 : ℝ) + totalCost (ctables [3] [4] [some 2]) [5] sched5f 1 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 3 ≤ (958571666101142720083104306712001972355023 : ℝ) / 10 ^ 42 := by
  rw [Grid5f.rows_5f] at hsel ⊢
  have hrun := Grid5f.run
  rw [Wsc_nat] at hrun
  have htr := Grid5f.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid5f.rows [5] sched5f 1 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid5f.rows [5] sched5f 1 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((0 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid5f.rows [5] sched5f 1 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid5f.st10.2.1 : ℝ) + extraOf [2] Grid5f.st10.2.2 + (2842784874240197256334 : ℕ) +
        ((Grid5f.rows.map fun ρ => ρ.w * postBound ρ.h Grid5f.st10.1 3520536002592617557233212523635196558268143958682).sum : ℕ) :=
    chain_total Grid5f.rows Grid5f.skip sched5f Grid5f.zs [2] Grid5f.Cs 0 Grid5f.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid5f.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid5f.st10.2.1 + extraOf [2] Grid5f.st10.2.2 + 2842784874240197256334 +
      (Grid5f.rows.map fun ρ => ρ.w * postBound ρ.h Grid5f.st10.1 3520536002592617557233212523635196558268143958682).sum : ℕ) : ℝ) ≤
      ((3 * 958571666101142720083104306712001972355023 : ℕ) : ℝ) := Nat.cast_le.mpr num_5f
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 0 3 958571666101142720083104306712001972355023 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `5g`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_5g : Grid5g.st10.2.1 + extraOf [3, 0, 0] Grid5g.st10.2.2 + 41358567083469916997235 +
    (Grid5g.rows.map fun ρ => ρ.w * postBound ρ.h Grid5g.st10.1 5515879455623440314365602459041007805955930489515).sum ≤
      33 * 909414590443257074074893769647752179583563 := by
  decide +kernel

/-- `1000 · upper[5g] < 999 · W`. -/
theorem upper_lt_5g : 1000 * 909414590443257074074893769647752179583563 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `5g` over all stages.** -/
theorem total_bound_5g (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 3, keep (ctables [3, 11] [2, 2, 4] [some 3, none, none]) i = true →
      activeCount [5] sel i stagePrimes 3 ≤ ([3, 0, 0] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((4 : ℝ) + totalCost (ctables [3, 11] [2, 2, 4] [some 3, none, none]) [5] schedPlain 3 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 33 ≤ (909414590443257074074893769647752179583563 : ℝ) / 10 ^ 42 := by
  rw [Grid5g.rows_5g] at hsel ⊢
  have hrun := Grid5g.run
  rw [Wsc_nat] at hrun
  have htr := Grid5g.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid5g.rows [5] schedPlain 3 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid5g.rows [5] schedPlain 3 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((4 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid5g.rows [5] schedPlain 3 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid5g.st10.2.1 : ℝ) + extraOf [3, 0, 0] Grid5g.st10.2.2 + (41358567083469916997235 : ℕ) +
        ((Grid5g.rows.map fun ρ => ρ.w * postBound ρ.h Grid5g.st10.1 5515879455623440314365602459041007805955930489515).sum : ℕ) :=
    chain_total Grid5g.rows Grid5g.skip schedPlain Grid5g.zs [3, 0, 0] Grid5g.Cs 4 Grid5g.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid5g.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid5g.st10.2.1 + extraOf [3, 0, 0] Grid5g.st10.2.2 + 41358567083469916997235 +
      (Grid5g.rows.map fun ρ => ρ.w * postBound ρ.h Grid5g.st10.1 5515879455623440314365602459041007805955930489515).sum : ℕ) : ℝ) ≤
      ((33 * 909414590443257074074893769647752179583563 : ℕ) : ℝ) := Nat.cast_le.mpr num_5g
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 4 33 909414590443257074074893769647752179583563 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `5t`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_5t : Grid5t.st10.2.1 + extraOf [2] Grid5t.st10.2.2 + 3181428237189993616328 +
    (Grid5t.rows.map fun ρ => ρ.w * postBound ρ.h Grid5t.st10.1 5515879455623440314365602459041007805955930489515).sum ≤
      2 * 947156854927843050183996495152125351374552 := by
  decide +kernel

/-- `1000 · upper[5t] < 999 · W`. -/
theorem upper_lt_5t : 1000 * 947156854927843050183996495152125351374552 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `5t` over all stages.** -/
theorem total_bound_5t (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 1, keep (ctables [2] [3] [some 2]) i = true →
      activeCount [5] sel i stagePrimes 3 ≤ ([2] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((0 : ℝ) + totalCost (ctables [2] [3] [some 2]) [5] schedPlain 1 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 2 ≤ (947156854927843050183996495152125351374552 : ℝ) / 10 ^ 42 := by
  rw [Grid5t.rows_5t] at hsel ⊢
  have hrun := Grid5t.run
  rw [Wsc_nat] at hrun
  have htr := Grid5t.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid5t.rows [5] schedPlain 1 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid5t.rows [5] schedPlain 1 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((0 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid5t.rows [5] schedPlain 1 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid5t.st10.2.1 : ℝ) + extraOf [2] Grid5t.st10.2.2 + (3181428237189993616328 : ℕ) +
        ((Grid5t.rows.map fun ρ => ρ.w * postBound ρ.h Grid5t.st10.1 5515879455623440314365602459041007805955930489515).sum : ℕ) :=
    chain_total Grid5t.rows Grid5t.skip schedPlain Grid5t.zs [2] Grid5t.Cs 0 Grid5t.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid5t.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid5t.st10.2.1 + extraOf [2] Grid5t.st10.2.2 + 3181428237189993616328 +
      (Grid5t.rows.map fun ρ => ρ.w * postBound ρ.h Grid5t.st10.1 5515879455623440314365602459041007805955930489515).sum : ℕ) : ℝ) ≤
      ((2 * 947156854927843050183996495152125351374552 : ℕ) : ℝ) := Nat.cast_le.mpr num_5t
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 0 2 947156854927843050183996495152125351374552 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `7f`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_7f : Grid7f.st10.2.1 + extraOf [3] Grid7f.st10.2.2 + 4290621271224188989160 +
    (Grid7f.rows.map fun ρ => ρ.w * postBound ρ.h Grid7f.st10.1 4649358216719081280347600320851430384053414299540).sum ≤
      4 * 998817788188793769902687773809240729832580 := by
  decide +kernel

/-- `1000 · upper[7f] < 999 · W`. -/
theorem upper_lt_7f : 1000 * 998817788188793769902687773809240729832580 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `7f` over all stages.** -/
theorem total_bound_7f (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 1, keep (ctables [4] [4] [some 3]) i = true →
      activeCount [7] sel i stagePrimes 3 ≤ ([3] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((0 : ℝ) + totalCost (ctables [4] [4] [some 3]) [7] sched7f 1 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 4 ≤ (998817788188793769902687773809240729832580 : ℝ) / 10 ^ 42 := by
  rw [Grid7f.rows_7f] at hsel ⊢
  have hrun := Grid7f.run
  rw [Wsc_nat] at hrun
  have htr := Grid7f.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid7f.rows [7] sched7f 1 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid7f.rows [7] sched7f 1 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((0 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid7f.rows [7] sched7f 1 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid7f.st10.2.1 : ℝ) + extraOf [3] Grid7f.st10.2.2 + (4290621271224188989160 : ℕ) +
        ((Grid7f.rows.map fun ρ => ρ.w * postBound ρ.h Grid7f.st10.1 4649358216719081280347600320851430384053414299540).sum : ℕ) :=
    chain_total Grid7f.rows Grid7f.skip sched7f Grid7f.zs [3] Grid7f.Cs 0 Grid7f.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid7f.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid7f.st10.2.1 + extraOf [3] Grid7f.st10.2.2 + 4290621271224188989160 +
      (Grid7f.rows.map fun ρ => ρ.w * postBound ρ.h Grid7f.st10.1 4649358216719081280347600320851430384053414299540).sum : ℕ) : ℝ) ≤
      ((4 * 998817788188793769902687773809240729832580 : ℕ) : ℝ) := Nat.cast_le.mpr num_7f
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 0 4 998817788188793769902687773809240729832580 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `7g`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_7g : Grid7g.st10.2.1 + extraOf [0, 0, 0] Grid7g.st10.2.2 + 62184688166925361926131 +
    (Grid7g.rows.map fun ρ => ρ.w * postBound ρ.h Grid7g.st10.1 7000923924445135783617880044167432984482525834512).sum ≤
      45 * 908629784185389658288959427505181665638102 := by
  decide +kernel

/-- `1000 · upper[7g] < 999 · W`. -/
theorem upper_lt_7g : 1000 * 908629784185389658288959427505181665638102 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `7g` over all stages.** -/
theorem total_bound_7g (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 3, keep (ctables [5, 9] [2, 2, 4] [none, none, none]) i = true →
      activeCount [7] sel i stagePrimes 3 ≤ ([0, 0, 0] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((4 : ℝ) + totalCost (ctables [5, 9] [2, 2, 4] [none, none, none]) [7] schedPlain 3 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 45 ≤ (908629784185389658288959427505181665638102 : ℝ) / 10 ^ 42 := by
  rw [Grid7g.rows_7g] at hsel ⊢
  have hrun := Grid7g.run
  rw [Wsc_nat] at hrun
  have htr := Grid7g.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid7g.rows [7] schedPlain 3 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid7g.rows [7] schedPlain 3 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((4 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid7g.rows [7] schedPlain 3 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid7g.st10.2.1 : ℝ) + extraOf [0, 0, 0] Grid7g.st10.2.2 + (62184688166925361926131 : ℕ) +
        ((Grid7g.rows.map fun ρ => ρ.w * postBound ρ.h Grid7g.st10.1 7000923924445135783617880044167432984482525834512).sum : ℕ) :=
    chain_total Grid7g.rows Grid7g.skip schedPlain Grid7g.zs [0, 0, 0] Grid7g.Cs 4 Grid7g.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid7g.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid7g.st10.2.1 + extraOf [0, 0, 0] Grid7g.st10.2.2 + 62184688166925361926131 +
      (Grid7g.rows.map fun ρ => ρ.w * postBound ρ.h Grid7g.st10.1 7000923924445135783617880044167432984482525834512).sum : ℕ) : ℝ) ≤
      ((45 * 908629784185389658288959427505181665638102 : ℕ) : ℝ) := Nat.cast_le.mpr num_7g
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 4 45 908629784185389658288959427505181665638102 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `7m`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_7m : Grid7m.st10.2.1 + extraOf [4] Grid7m.st10.2.2 + 4764508280955067397375 +
    (Grid7m.rows.map fun ρ => ρ.w * postBound ρ.h Grid7m.st10.1 4130291983953510874977300255830588949145293441458).sum ≤
      6 * 728967469591113894376298161727955491752624 := by
  decide +kernel

/-- `1000 · upper[7m] < 999 · W`. -/
theorem upper_lt_7m : 1000 * 728967469591113894376298161727955491752624 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `7m` over all stages.** -/
theorem total_bound_7m (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 1, keep (ctables [6] [4] [some 4]) i = true →
      activeCount [7] sel i stagePrimes 3 ≤ ([4] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((0 : ℝ) + totalCost (ctables [6] [4] [some 4]) [7] schedNs 1 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 6 ≤ (728967469591113894376298161727955491752624 : ℝ) / 10 ^ 42 := by
  rw [Grid7m.rows_7m] at hsel ⊢
  have hrun := Grid7m.run
  rw [Wsc_nat] at hrun
  have htr := Grid7m.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid7m.rows [7] schedNs 1 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid7m.rows [7] schedNs 1 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((0 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid7m.rows [7] schedNs 1 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid7m.st10.2.1 : ℝ) + extraOf [4] Grid7m.st10.2.2 + (4764508280955067397375 : ℕ) +
        ((Grid7m.rows.map fun ρ => ρ.w * postBound ρ.h Grid7m.st10.1 4130291983953510874977300255830588949145293441458).sum : ℕ) :=
    chain_total Grid7m.rows Grid7m.skip schedNs Grid7m.zs [4] Grid7m.Cs 0 Grid7m.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid7m.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid7m.st10.2.1 + extraOf [4] Grid7m.st10.2.2 + 4764508280955067397375 +
      (Grid7m.rows.map fun ρ => ρ.w * postBound ρ.h Grid7m.st10.1 4130291983953510874977300255830588949145293441458).sum : ℕ) : ℝ) ≤
      ((6 * 728967469591113894376298161727955491752624 : ℕ) : ℝ) := Nat.cast_le.mpr num_7m
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 0 6 728967469591113894376298161727955491752624 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `7n`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_7n : Grid7n.st10.2.1 + extraOf [0] Grid7n.st10.2.2 + 2055691656756998289170 +
    (Grid7n.rows.map fun ρ => ρ.w * postBound ρ.h Grid7n.st10.1 2545790517980049375861047288788157448902736844568).sum ≤
      3 * 736586541552730582317091601558846813630086 := by
  decide +kernel

/-- `1000 · upper[7n] < 999 · W`. -/
theorem upper_lt_7n : 1000 * 736586541552730582317091601558846813630086 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `7n` over all stages.** -/
theorem total_bound_7n (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 1, keep (ctables [3] [4] [none]) i = true →
      activeCount [5, 7] sel i stagePrimes 3 ≤ ([0] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((0 : ℝ) + totalCost (ctables [3] [4] [none]) [5, 7] schedPlain 1 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 3 ≤ (736586541552730582317091601558846813630086 : ℝ) / 10 ^ 42 := by
  rw [Grid7n.rows_7n] at hsel ⊢
  have hrun := Grid7n.run
  rw [Wsc_nat] at hrun
  have htr := Grid7n.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Grid7n.rows [5, 7] schedPlain 1 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Grid7n.rows [5, 7] schedPlain 1 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((0 : ℕ) * Wsc : ℝ) + Wsc * totalCost Grid7n.rows [5, 7] schedPlain 1 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Grid7n.st10.2.1 : ℝ) + extraOf [0] Grid7n.st10.2.2 + (2055691656756998289170 : ℕ) +
        ((Grid7n.rows.map fun ρ => ρ.w * postBound ρ.h Grid7n.st10.1 2545790517980049375861047288788157448902736844568).sum : ℕ) :=
    chain_total Grid7n.rows Grid7n.skip schedPlain Grid7n.zs [0] Grid7n.Cs 0 Grid7n.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Grid7n.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Grid7n.st10.2.1 + extraOf [0] Grid7n.st10.2.2 + 2055691656756998289170 +
      (Grid7n.rows.map fun ρ => ρ.w * postBound ρ.h Grid7n.st10.1 2545790517980049375861047288788157448902736844568).sum : ℕ) : ℝ) ≤
      ((3 * 736586541552730582317091601558846813630086 : ℕ) : ℝ) := Nat.cast_le.mpr num_7n
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 0 3 736586541552730582317091601558846813630086 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- The numeric check of `gg`: `base + extra + acc + ∑_rows w postBound ≤ ∏ rs · upper`. -/
theorem num_gg : Gridgg.st10.2.1 + extraOf [0, 0, 0] Gridgg.st10.2.2 + 250219359733613016157757 +
    (Gridgg.rows.map fun ρ => ρ.w * postBound ρ.h Gridgg.st10.1 15168668502964460864505406762362771466378809119278).sum ≤
      99 * 897386615312894255759853869542387441668253 := by
  decide +kernel

/-- `1000 · upper[gg] < 999 · W`. -/
theorem upper_lt_gg : 1000 * 897386615312894255759853869542387441668253 < 999 * 10 ^ 42 := by norm_num

/-- **The grid certificate `gg` over all stages.** -/
theorem total_bound_gg (sel : ℕ → ℕ → Bool)
    (hsel : ∀ i < 3, keep (ctables [9, 11] [2, 2, 4] [none, none, none]) i = true →
      activeCount [] sel i stagePrimes 3 ≤ ([0, 0, 0] : List ℕ).getD i 0)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) :
    ((4 : ℝ) + totalCost (ctables [9, 11] [2, 2, 4] [none, none, none]) [] schedPlain 3 sel M
        (stagesN ++ (stagesJ ++ l₃))) / 99 ≤ (897386615312894255759853869542387441668253 : ℝ) / 10 ^ 42 := by
  rw [Gridgg.rows_gg] at hsel ⊢
  have hrun := Gridgg.run
  rw [Wsc_nat] at hrun
  have htr := Gridgg.trunc_run
  rw [Wsc_nat] at htr
  have hmono : totalCost Gridgg.rows [] schedPlain 3 sel M (stagesN ++ (stagesJ ++ l₃)) ≤
      totalCost Gridgg.rows [] schedPlain 3 sel (max M 45) (stagesN ++ (stagesJ ++ l₃)) :=
    totalCost_mono _ _ _ _ _ _ (fun q hq => by have := rest_ge l₃ h₃p q hq; omega) (le_max_left _ _)
  have h : ((4 : ℕ) * Wsc : ℝ) + Wsc * totalCost Gridgg.rows [] schedPlain 3 sel (max M 45)
      (stagesN ++ (stagesJ ++ l₃)) ≤
      (Gridgg.st10.2.1 : ℝ) + extraOf [0, 0, 0] Gridgg.st10.2.2 + (250219359733613016157757 : ℕ) +
        ((Gridgg.rows.map fun ρ => ρ.w * postBound ρ.h Gridgg.st10.1 15168668502964460864505406762362771466378809119278).sum : ℕ) :=
    chain_total Gridgg.rows Gridgg.skip schedPlain Gridgg.zs [0, 0, 0] Gridgg.Cs 4 Gridgg.st10 _ _ hrun htr
      (by decide) (by decide) (by decide) Gridgg.hrow (by decide +kernel) (by decide) (by decide)
      sel hsel l₃ h₃ h₃p (max M 45) (le_max_right _ _)
  have hn : ((Gridgg.st10.2.1 + extraOf [0, 0, 0] Gridgg.st10.2.2 + 250219359733613016157757 +
      (Gridgg.rows.map fun ρ => ρ.w * postBound ρ.h Gridgg.st10.1 15168668502964460864505406762362771466378809119278).sum : ℕ) : ℝ) ≤
      ((99 * 897386615312894255759853869542387441668253 : ℕ) : ℝ) := Nat.cast_le.mpr num_gg
  simp only [Nat.cast_add, Nat.cast_mul] at hn
  have := finish 4 99 897386615312894255759853869542387441668253 _ _ (by norm_num) h (by
    refine le_trans (le_of_eq ?_) (hn.trans (le_of_eq ?_)) <;> push_cast <;> ring)
  refine le_trans ?_ (by exact_mod_cast this)
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

end GridChain

end NDCS
