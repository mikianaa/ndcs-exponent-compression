/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Normalized saturation criterion as a generic reusable theorem.
-/
import NDCS.InstOneSat

namespace NDCS
namespace InstOne

open Finset GridCase CaseInst Slice

theorem norm_sat_criterion {ι τ : Type*} [DecidableEq τ]
    (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (tag : ι → τ)
    (p : ℕ) (Rset : Finset ℕ) [Nonempty {x // x ∈ Rset}]
    (q e : ℕ → ℕ) [∀ k, NeZero (q k ^ e k)] (K : ℕ)
    (P t R : ℕ → ℕ) (mult : Finset ℕ → ℕ)
    (hp : p.Prime) (hn : ∀ l ∈ I, 1 < n l)
    (hsmall : ∀ l ∈ I, (n l).factorization p ≤ 1)
    (hprimes : ∀ l ∈ I, ∀ s ∈ (n l).primeFactors, s = p ∨ ∃ i < K, q i = s)
    (hqP : ∀ k < K, (q k).Prime)
    (hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k)
    (hqcs : ∀ k < K, q k ≠ p)
    (mm : ℕ) (hmm : mult {0} = mm) (t₀ : τ) (Tset : Finset τ)
    (hT : Tset.card ≤ mm)
    (hbase : ∀ l ∈ I, stg q K (n l) ≠ none → ¬ p ∣ n l → tag l = t₀)
    (htags : ∀ l ∈ I, stg q K (n l) ≠ none → p ∣ n l → tag l ∈ Tset)
    (hND : IsNDFam I n b)
    (hsat : Rset.card ≤ ((pairOn I n b p Rset).image (pairOut n p)).card)
    (h : GridHyp (RcT Rset) (Yq q e) 1 K (nI I n b p Rset)
      (cls (RcT Rset) (fun _ => p) (cresT Rset) 1 q e K (nN n p) (nB b))
      q e P t R (keyOf q K (nTag tag) (nN n p))
      (Acore (RcT Rset) (fun _ => p) (cresT Rset) (nN n p) (nB b))
      (cpart (fun _ => p) 1 (nN n p)) ((range 1).powerset.erase ∅) mult)
    (he : ∀ i, 1 ≤ e i) :
    1 ≤ coreMass (mCore (RcT Rset) 1) (nI I n b p Rset)
      (cls (RcT Rset) (fun _ => p) (cresT Rset) 1 q e K (nN n p) (nB b)) +
    ∑ k ∈ range K, Ex (lawC (RcT Rset)) (fun _ => 2) (fun _ b => (b : ℝ)) 1
      (fun U => Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
          (fun v => phi (P k) (t k) ((1 + (mm : ℝ) * U 0) * ∏ i ∈ range k, v i)) (fun _ => 1) -
        SatInst.pexp (fun i j => U 0 * (if q k ∈ ((pairOn I n b p Rset).image (pairOut n p)) then 0 else
          GridSat.cmin (t k) mm i j / (2 * (P k : ℝ) - t k)))
          (SatInst.satList q (deltaS P t) (fun i => decide (q i ∈ ((pairOn I n b p Rset).image (pairOut n p)))) k))
      (fun _ => 0) := by
  classical
  have hc := satCriterion_one h he mm (fun i => decide (q i ∈ ((pairOn I n b p Rset).image (pairOut n p)))) (by
    intro k hk βc β hβc
    exact norm_sat_count I n b tag p Rset q e K P t R mult hp hn hsmall hprimes hqP hqinj hqcs
      mm hmm t₀ Tset hT hbase htags hND hsat h k hk βc β hβc)
  simpa only [decide_eq_true_eq] using hc
end InstOne
end NDCS
