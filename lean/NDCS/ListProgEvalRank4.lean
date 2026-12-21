/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: kernel evaluation of the list program, label `rank4` (first 100 stages)

The dynamic program of `NDCS/ListProg.lean` for the rule `rank4` with pivot `3` (Python label
`list_rank4` of `verify_general.py`), schedule `ns`, `W = 10^42`, `L = 45`, over the stages
`3 ≤ k ≤ 102`, is evaluated by the kernel (`decide +kernel`) in 20 chunks of five stages; the
intermediate states (`st5, …, st100`) and the shared stores (`NDCS/ListProgEvalData.lean`) were
printed by `#eval` and are all checked by the kernel.

* `value`: `dpValue .rank4 3 primes100 schedNs (10^42) 45 = 444050465983049226571988572112924260858325`. This equals the value
  `max(dp.values())` printed by `no_singleton` of `verify_general.py` with `N = 102`.
* `bound`: by `NDCS.ListProg.dp_sound`, for every admissible assignment of roles and absent pairs,
  `10^42 · ∑_{3 ≤ k ≤ 102} stageCost k ≤ 444050465983049226571988572112924260858325`, i.e. the sum of the paper's binary stage costs
  over these stages (truncated at `C + B + J < 45`) is at most `0.444050…`.
-/
import NDCS.ListProgEvalData

namespace NDCS

namespace ListProg

namespace Eval

namespace Rank4

open GridCert

/-- The initial states. -/
def st0 : States := [((0, 0, 0), 0)]

/-- The states after stage `7`. -/
def st5 : States :=
  [((0, 0, 0), 90458152958152958152958152958152958152962)]

/-- The states after stage `12`. -/
def st10 : States :=
  [((0, 0, 0), 159000292032963475940149757557882896352800)]

/-- The states after stage `17`. -/
def st15 : States :=
  [((0, 0, 0), 198215369744856868600771128275702523911525)]

/-- The states after stage `22`. -/
def st20 : States :=
  [((0, 0, 0), 231219978535866365256624701134187239903270)]

/-- The states after stage `27`. -/
def st25 : States :=
  [((0, 0, 0), 254756209632078179034667939700837036852990)]

/-- The states after stage `32`. -/
def st30 : States :=
  [((0, 0, 0), 279454473701040296585081236817041135271819)]

/-- The states after stage `37`. -/
def st35 : States :=
  [((0, 0, 0), 298740372782779067910300887709317320967205)]

/-- The states after stage `42`. -/
def st40 : States :=
  [((0, 0, 0), 316669470557527404134616642983736082449579)]

/-- The states after stage `47`. -/
def st45 : States :=
  [((0, 0, 0), 334237430895120948965073289974646410185835)]

/-- The states after stage `52`. -/
def st50 : States :=
  [((0, 0, 0), 350682420363406328518712828959407746699961)]

/-- The states after stage `57`. -/
def st55 : States :=
  [((0, 0, 0), 365710311460395351223782988789538064175436)]

/-- The states after stage `62`. -/
def st60 : States :=
  [((0, 0, 0), 376439710610148614962504357534801500337670)]

/-- The states after stage `67`. -/
def st65 : States :=
  [((0, 0, 0), 386490653000755114639203836883938793380302)]

/-- The states after stage `72`. -/
def st70 : States :=
  [((0, 0, 0), 396044138842705060882120586998010992403235)]

/-- The states after stage `77`. -/
def st75 : States :=
  [((0, 0, 0), 405323426455911696290311382361073735844866)]

/-- The states after stage `82`. -/
def st80 : States :=
  [((0, 0, 0), 414286249949380380812633211689655272364011)]

/-- The states after stage `87`. -/
def st85 : States :=
  [((0, 0, 0), 423001726348483721402349052410609969932291)]

/-- The states after stage `92`. -/
def st90 : States :=
  [((0, 0, 0), 431577662416465770450481006545440177841071)]

/-- The states after stage `97`. -/
def st95 : States :=
  [((0, 0, 0), 439243747139043820954911847516452905371852)]

/-- The states after stage `102`. -/
def st100 : States :=
  [((0, 0, 0), 444050465983049226571988572112924260858325)]

theorem chunk0 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 0).take (5 - 0))
    (3 + 0) store0 st0 = (store5, st5) := by
  decide +kernel

theorem chunk5 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 5).take (10 - 5))
    (3 + 5) store5 st5 = (store10, st10) := by
  decide +kernel

theorem chunk10 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 10).take (15 - 10))
    (3 + 10) store10 st10 = (store15, st15) := by
  decide +kernel

theorem chunk15 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 15).take (20 - 15))
    (3 + 15) store15 st15 = (store20, st20) := by
  decide +kernel

theorem chunk20 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 20).take (25 - 20))
    (3 + 20) store20 st20 = (store25, st25) := by
  decide +kernel

theorem chunk25 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 25).take (30 - 25))
    (3 + 25) store25 st25 = (store30, st30) := by
  decide +kernel

theorem chunk30 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 30).take (35 - 30))
    (3 + 30) store30 st30 = (store35, st35) := by
  decide +kernel

theorem chunk35 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 35).take (40 - 35))
    (3 + 35) store35 st35 = (store40, st40) := by
  decide +kernel

theorem chunk40 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 40).take (45 - 40))
    (3 + 40) store40 st40 = (store45, st45) := by
  decide +kernel

theorem chunk45 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 45).take (50 - 45))
    (3 + 45) store45 st45 = (store50, st50) := by
  decide +kernel

theorem chunk50 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 50).take (55 - 50))
    (3 + 50) store50 st50 = (store55, st55) := by
  decide +kernel

theorem chunk55 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 55).take (60 - 55))
    (3 + 55) store55 st55 = (store60, st60) := by
  decide +kernel

theorem chunk60 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 60).take (65 - 60))
    (3 + 60) store60 st60 = (store65, st65) := by
  decide +kernel

theorem chunk65 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 65).take (70 - 65))
    (3 + 65) store65 st65 = (store70, st70) := by
  decide +kernel

theorem chunk70 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 70).take (75 - 70))
    (3 + 70) store70 st70 = (store75, st75) := by
  decide +kernel

theorem chunk75 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 75).take (80 - 75))
    (3 + 75) store75 st75 = (store80, st80) := by
  decide +kernel

theorem chunk80 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 80).take (85 - 80))
    (3 + 80) store80 st80 = (store85, st85) := by
  decide +kernel

theorem chunk85 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 85).take (90 - 85))
    (3 + 85) store85 st85 = (store90, st90) := by
  decide +kernel

theorem chunk90 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 90).take (95 - 90))
    (3 + 90) store90 st90 = (store95, st95) := by
  decide +kernel

theorem chunk95 : dpRun .rank4 3 tabRank4 primes100 schedNs ((primes100.drop 95).take (100 - 95))
    (3 + 95) store95 st95 = (store100, st100) := by
  decide +kernel

theorem maxV_st100 : maxV st100 = 444050465983049226571988572112924260858325 := by decide

/-- The value of the program for `rank4` on the first 100 stages. -/
theorem value : dpValue .rank4 3 primes100 schedNs (10 ^ 42) 45 = 444050465983049226571988572112924260858325 := by
  unfold dpValue
  rw [numTab_rank4, dpGo_eq_run, run_from_zero]
  change maxV (dpRun .rank4 3 tabRank4 primes100 schedNs (primes100.drop 0) (3 + 0) store0 st0).2 = _
  rw [chunk_step _ _ _ _ _ 0 5 (by norm_num) (by decide) _ _ _ _ chunk0]
  rw [chunk_step _ _ _ _ _ 5 10 (by norm_num) (by decide) _ _ _ _ chunk5]
  rw [chunk_step _ _ _ _ _ 10 15 (by norm_num) (by decide) _ _ _ _ chunk10]
  rw [chunk_step _ _ _ _ _ 15 20 (by norm_num) (by decide) _ _ _ _ chunk15]
  rw [chunk_step _ _ _ _ _ 20 25 (by norm_num) (by decide) _ _ _ _ chunk20]
  rw [chunk_step _ _ _ _ _ 25 30 (by norm_num) (by decide) _ _ _ _ chunk25]
  rw [chunk_step _ _ _ _ _ 30 35 (by norm_num) (by decide) _ _ _ _ chunk30]
  rw [chunk_step _ _ _ _ _ 35 40 (by norm_num) (by decide) _ _ _ _ chunk35]
  rw [chunk_step _ _ _ _ _ 40 45 (by norm_num) (by decide) _ _ _ _ chunk40]
  rw [chunk_step _ _ _ _ _ 45 50 (by norm_num) (by decide) _ _ _ _ chunk45]
  rw [chunk_step _ _ _ _ _ 50 55 (by norm_num) (by decide) _ _ _ _ chunk50]
  rw [chunk_step _ _ _ _ _ 55 60 (by norm_num) (by decide) _ _ _ _ chunk55]
  rw [chunk_step _ _ _ _ _ 60 65 (by norm_num) (by decide) _ _ _ _ chunk60]
  rw [chunk_step _ _ _ _ _ 65 70 (by norm_num) (by decide) _ _ _ _ chunk65]
  rw [chunk_step _ _ _ _ _ 70 75 (by norm_num) (by decide) _ _ _ _ chunk70]
  rw [chunk_step _ _ _ _ _ 75 80 (by norm_num) (by decide) _ _ _ _ chunk75]
  rw [chunk_step _ _ _ _ _ 80 85 (by norm_num) (by decide) _ _ _ _ chunk80]
  rw [chunk_step _ _ _ _ _ 85 90 (by norm_num) (by decide) _ _ _ _ chunk85]
  rw [chunk_step _ _ _ _ _ 90 95 (by norm_num) (by decide) _ _ _ _ chunk90]
  rw [chunk_step _ _ _ _ _ 95 100 (by norm_num) (by decide) _ _ _ _ chunk95]
  rw [primes100_drop100]
  exact maxV_st100

/-- **The bound on the first 100 stages** for `rank4`: for every admissible assignment of roles
and absent pairs on the stages `3, …, 102`, `10^42` times the sum of the paper's binary stage costs is
at most `444050465983049226571988572112924260858325`. -/
theorem bound (ρ : ℕ → Role) (cutF : ℕ → ℕ)
    (hA : Admissible .rank4 3 (2 + primes100.length) ρ cutF) :
    ((10 ^ 42 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico 3 (3 + primes100.length),
      stageCost .rank4 primes100 schedNs 45 ρ cutF k ≤ 444050465983049226571988572112924260858325 := by
  have h := dp_sound .rank4 3 primes100 schedNs good_primes100 (10 ^ 42) 45 (by norm_num) probCheck_100
    ρ cutF hA
  rw [value] at h
  exact_mod_cast h

end Rank4

end Eval

end ListProg

end NDCS
