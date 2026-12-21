/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the corrections of the list program on the first 100 stages, and the
# combined bound per rule

* `deltaRun_100`, `star5gain_100`, `savings_100`: kernel evaluation (`decide +kernel`) of the loops of
  `NDCS/ListProgCorr.lean` on the stages `3 ≤ k ≤ 102` (schedule `ns`, `W = 10^42`, `L = 45`). The
  values are exactly those of `no_singleton` in `verify_general.py` run with `N = 102`:
  `extra = 122175170527180927892031177691967088145657`,
  `other = 99883300002604020076936549543737013493553`,
  `peak = 1103905345160791633923150034050374719587`,
  `savings = 9768056012346634778947881905801322979344`,
  `star5gain = 14177170396398701952871072569316168951570`.
* `rule_bound_*`: the finite part of `out[rule+str(pivot)]` of `no_singleton` (before the
  continuation `tail(s)[0][4]` and `EPS`) bounds `W` times the paper's displayed sum for every
  admissible assignment: binary costs plus `Δ_ℓ` terms minus the deductions, as prescribed for each
  rule in Section 6.2 (rank4, triple: `Δ_1` minus the savings; pair: additionally one allowance
  `Δ_0 - Δ_1` at any stage; fork, triangle, star: `Δ_0`; star centred at `5`: minus `3/4 (Δ_0 - Δ_1)`
  without position `5`). They hold for any list of primes `qs0` satisfying the calculation check;
  `NDCS/ListProgEval*.lean` give the values of `dpValue` for the first 100 stages.
-/
import NDCS.ListProgCorr
import NDCS.ListProgEvalData

namespace NDCS

namespace ListProg

namespace Eval

open Finset GridCert

theorem deltaRun_100 : deltaRun primes100 schedNs (10 ^ 42) 45 =
    (122175170527180927892031177691967088145657, 99883300002604020076936549543737013493553,
      1103905345160791633923150034050374719587) := by
  decide +kernel

theorem star5gain_100 : (fifthRun primes100 schedNs (10 ^ 42) 45).2 =
    14177170396398701952871072569316168951570 := by
  decide +kernel

theorem savings_100 : savings primes100 schedNs (10 ^ 42) 45 =
    9768056012346634778947881905801322979344 := by
  decide +kernel

end Eval

section combine

open Finset

variable (qs0 T : List ℕ) (W L : ℕ)

/-- The binary costs summed over the stages. -/
noncomputable def binSum (kind : RuleKind) (ρ : ℕ → Role) (cutF : ℕ → ℕ) : ℝ :=
  ∑ k ∈ Ico 3 (3 + qs0.length), stageCost kind qs0 T L ρ cutF k

/-- **Fork, triangle, star with centre `7` or `≥ 11`:** `out = max(dp) + extra`. -/
theorem rule_bound_delta0 (hq : Good qs0) (hL : 1 ≤ L) (hpc : probCheck qs0 T (2 + qs0.length) = true) (kind : RuleKind) (pivot : ℕ)
    (ρ : ℕ → Role) (cutF : ℕ → ℕ)
    (hA : Admissible kind pivot (2 + qs0.length) ρ cutF) :
    (W : ℝ) * (binSum qs0 T L kind ρ cutF + ∑ k ∈ Ico 3 (3 + qs0.length), deltaK qs0 T L w0 k) ≤
      (dpValue kind pivot qs0 T W L : ℝ) + (deltaRun qs0 T W L).1 := by
  have h1 := dp_sound kind pivot qs0 T hq W L hL hpc ρ cutF hA
  have h2 := (deltaRun_sound qs0 T hq W L hL).1
  unfold binSum; rw [mul_add]; linarith

/-- **Star centred at `5`:** `out = max(dp) + extra - star5gain`. -/
theorem rule_bound_star5 (hq : Good qs0) (hne : qs0 ≠ []) (hL : 1 ≤ L) (hpc : probCheck qs0 T (2 + qs0.length) = true) (pivot : ℕ)
    (ρ : ℕ → Role) (cutF : ℕ → ℕ)
    (hA : Admissible .star pivot (2 + qs0.length) ρ cutF) :
    (W : ℝ) * (binSum qs0 T L .star ρ cutF + ∑ k ∈ Ico 3 (3 + qs0.length), deltaK qs0 T L w0 k -
      ∑ k ∈ Ico 4 (3 + qs0.length), g5K qs0 T L k) ≤
      (dpValue .star pivot qs0 T W L : ℝ) + (deltaRun qs0 T W L).1 - (fifthRun qs0 T W L).2 := by
  have h1 := dp_sound .star pivot qs0 T hq W L hL hpc ρ cutF hA
  have h2 := (deltaRun_sound qs0 T hq W L hL).1
  have h3 := (fifthRun_sound qs0 T hq hne W L hL).1
  unfold binSum; rw [mul_sub, mul_add]; linarith

/-- **Rank4 and triple:** `out = max(dp) + other - savings`, for every set `I` of at most four stages
(those with a base pair `5q^e`). -/
theorem rule_bound_delta1 (hq : Good qs0) (hne : qs0 ≠ []) (hL : 1 ≤ L) (hpc : probCheck qs0 T (2 + qs0.length) = true) (kind : RuleKind)
    (pivot : ℕ) (ρ : ℕ → Role) (cutF : ℕ → ℕ)
    (hA : Admissible kind pivot (2 + qs0.length) ρ cutF) (I : Finset ℕ) (hI : I.card ≤ 4) :
    (W : ℝ) * (binSum qs0 T L kind ρ cutF + ∑ k ∈ Ico 3 (3 + qs0.length), deltaK qs0 T L w1 k -
      ∑ k ∈ (Ico 4 (3 + qs0.length)).filter (· ∉ I), sK qs0 T L k) ≤
      (dpValue kind pivot qs0 T W L : ℝ) + (deltaRun qs0 T W L).2.1 - (savings qs0 T W L : ℝ) := by
  have h1 := dp_sound kind pivot qs0 T hq W L hL hpc ρ cutF hA
  have h2 := (deltaRun_sound qs0 T hq W L hL).2.1
  have h3 := (fifthRun_sound qs0 T hq hne W L hL).2 I hI
  unfold binSum; rw [mul_sub, mul_add]; linarith

/-- **Pair:** `out = max(dp) + other - savings + peak`, for every set `I` of at most four stages and
every stage `k₀` where the unique pair may complete. -/
theorem rule_bound_pair (hq : Good qs0) (hne : qs0 ≠ []) (hL : 1 ≤ L) (hpc : probCheck qs0 T (2 + qs0.length) = true) (pivot : ℕ)
    (ρ : ℕ → Role) (cutF : ℕ → ℕ)
    (hA : Admissible .pair pivot (2 + qs0.length) ρ cutF) (I : Finset ℕ) (hI : I.card ≤ 4)
    (k₀ : ℕ) (hk₀ : k₀ ∈ Ico 3 (3 + qs0.length)) :
    (W : ℝ) * (binSum qs0 T L .pair ρ cutF + ∑ k ∈ Ico 3 (3 + qs0.length), deltaK qs0 T L w1 k +
      (deltaK qs0 T L w0 k₀ - deltaK qs0 T L w1 k₀) -
      ∑ k ∈ (Ico 4 (3 + qs0.length)).filter (· ∉ I), sK qs0 T L k) ≤
      (dpValue .pair pivot qs0 T W L : ℝ) + (deltaRun qs0 T W L).2.1 - (savings qs0 T W L : ℝ) +
        (deltaRun qs0 T W L).2.2 := by
  have h1 := dp_sound .pair pivot qs0 T hq W L hL hpc ρ cutF hA
  have h2 := (deltaRun_sound qs0 T hq W L hL).2.2 k₀ hk₀
  have h3 := (fifthRun_sound qs0 T hq hne W L hL).2 I hI
  push_cast at h2
  unfold binSum; rw [mul_sub, mul_add, mul_add]; linarith

end combine

end ListProg

end NDCS
