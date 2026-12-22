/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4: the bridge instantiated with the kernel-checked finite part of the key `5t`

This file is a worked instance of `GridBridge.grid_cap_bridge_split` (`NDCS/GridBridgeSplit.lean`)
for the key `5t` of `GRIDS` in `verify_general.py`: `('plain', (2,), (3,), (2,), {5}, 0)`, i.e.
`rs = [2]`, `weights = [3]`, `caps = [some 2]`, skip `{5}`, schedule `plain`, no core-only classes.
It shows that the hypotheses of the bridge match those of the certificate run
`GridRun.Grid5t.finite_bound_5t` (`NDCS/GridRun5t.lean`) exactly: the rows, the number of parts, the
paper index `k₀ = 3`, the stage list `stagePrimes` (stages `k ≤ 2500`), and the selection
hypothesis (`activeCount_selOf_prefix`).

> **`grid_cap_bridge_5t`.** For a covering family on a grid slice of type `5t` satisfying
> `GridCapHyp` (with the parts of `(rs, weights, caps)`, the presence sets `pres` and caps
> `cap S ≤ 2`), whose stages are the non-skipped primes of `stagePrimes ++ qs₂` from `k = 3`: if
> the uncapped cost of the later stages `qs₂` (from the exact masses after `stagePrimes`) is at most
> `L₂` for all truncations `M ≥ 45`, then
> `1 ≤ coreMass + (base + extra + acc) / (10^42 · 2) + L₂`
> with the kernel-checked values `base`, `extra`, `acc` of `finite_bound_5t`.

What is still open for this key (ROADMAP, Theorem 4): the hypothesis `GridCapHyp` for the slices of
`5t` (gap 7), and the bound `L₂` of the later stages by the continuation (gap 3, agent `GridChain`).
-/
import NDCS.GridBridgeSplit
import NDCS.GridRun5t

namespace NDCS

namespace GridBridge

open Finset CertStep GridCert GridCase GridRun Slice

set_option linter.unusedSectionVars false

variable {ι : Type*} {κ : Type*} [DecidableEq κ]
variable {Rc : ℕ → Type} [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)] [∀ i, Nonempty (Rc i)]
variable {Y : ℕ → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]

theorem normR_5t : (normR [2] [2].length : ℝ) = 2 := by
  rw [normR_eq_norm]; norm_num [GridCert.norm]

/-- **The bridge for the key `5t`**, with the kernel-checked finite part. -/
theorem grid_cap_bridge_5t
    {K : ℕ} {I : Finset ι} {cls : ι → SClass (Space Unit Rc [2].length) Y}
    {q e P t R : ℕ → ℕ} {key : ι → κ} {Acore : ι → (i : ℕ) → Finset (Rc i)}
    {cpart : ι → Finset ℕ} {pres : Finset ℕ → Finset ℕ} {cap : Finset ℕ → ℕ}
    (h : GridCapHyp Rc Y [2].length K I cls q e P t R key Acore cpart
      (partsOf [2].length [3].length) (multOf [2].length [3])
      (KcOf [2].length [3] [some 2]) pres cap)
    (hcap : ∀ i ∈ capIdx [3] [some 2], cap (pmask [2].length i) ≤
      (([some 2] : List (Option ℕ)).getD i none).getD 0)
    (hrs : ∀ i < [2].length, Fintype.card (Rc i) = [2].getD i 0)
    (qs₂ : List ℕ) (hK : K = (stagesOf [5] schedPlain (stagePrimes ++ qs₂) 3).length)
    (hq : ∀ k < K, q k = sq (stagesOf [5] schedPlain (stagePrimes ++ qs₂) 3) k)
    (hP : ∀ k < K, P k = stageP (q k))
    (ht : ∀ k < K, t k = stt (stagesOf [5] schedPlain (stagePrimes ++ qs₂) 3) k)
    (hR1 : ∀ k < K, q k = P k → R k = 1)
    (hq2 : ∀ q ∈ qs₂, 2 ≤ q)
    (L₂ : ℝ)
    (hL : ∀ M ≥ 45, exactOn (uncap (ctables [2] [3] [some 2])) [5] schedPlain (range M) qs₂
      (3 + stagePrimes.length) (massAfter [5] schedPlain stagePrimes 3 delta0) /
        (normR [2] [2].length : ℝ) ≤ L₂) :
    1 ≤ coreMass (mCore Rc [2].length) I cls +
      ((1269615088616163759168553051162372594839826 + 595238095238095238095238095238095238095239 +
        3181428237189993616328 : ℝ) / (10 ^ 42 * 2)) + L₂ := by
  have := grid_cap_bridge_split [2] [3] [some 2] h (by decide) hrs [5] schedPlain stagePrimes qs₂ 3
    hK hq hP ht hR1
    (fun q hq' => by
      rcases List.mem_append.1 hq' with h1 | h1
      · have := stagePrimes_ge q h1; omega
      · exact hq2 q h1)
    ((1269615088616163759168553051162372594839826 + 595238095238095238095238095238095238095239 +
        3181428237189993616328 : ℝ) / (10 ^ 42 * 2) + L₂) 45
    (fun M hM => add_le_add ?_ (hL M hM))
  · linarith
  · -- the finite part: `finite_bound_5t` with the selection of the bridge
    have hsel : ∀ i < 1, keep (ctables [2] [3] [some 2]) i = true →
        activeCount [5] (selOf [2].length pres [5] (stagePrimes ++ qs₂) 3) i stagePrimes 3 ≤
          ([2] : List ℕ).getD i 0 := fun i _ hi =>
      activeCount_selOf_prefix [2] [3] [some 2] h hcap [5] schedPlain stagePrimes qs₂ 3 hK i hi
    have hfb := Grid5t.finite_bound_5t (selOf [2].length pres [5] (stagePrimes ++ qs₂) 3) hsel M
      hM
    rw [normR_5t, show ([3] : List ℕ).length = 1 from rfl]
    have hW : (0 : ℝ) < 10 ^ 42 := by positivity
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith

end GridBridge

end NDCS
