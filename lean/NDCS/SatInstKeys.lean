/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Saturated one-centre numerical certificates, including all later stages.
-/
import NDCS.SatInstChain
import NDCS.GridSat5f
import NDCS.GridSat7f
import NDCS.GridChainKeys

namespace NDCS
namespace SatInst
open Finset CertStep GridCert GridRun GridSat GridChain ContRun Continuation

theorem num_sat5f :
    1000 * (4042637515979659121576263695107388908610097 +
      1314814814814814814814814814814814814814812 + 2842784874240197256334 +
      ((satRows 2 4).map fun ρ => ρ.w * postBound ρ.h Sat5f.st10.1
        3520536002592617557233212523635196558268143958682).sum) <
    999 * 3 * Wsc + 1000 * 2844028940142499045757062260612375957102473 := by
  decide +kernel

theorem num_sat7f :
    1000 * (5009505666515686548282615555174363294722714 +
      1752928444104914693149987267634326457855867 + 4290621271224188989160 +
      ((satRows 3 4).map fun ρ => ρ.w * postBound ρ.h Sat7f.st10.1
        4649358216719081280347600320851430384053414299540).sum) <
    999 * 4 * Wsc + 1000 * 3214396353273941672403721975884719098191532 := by
  decide +kernel

theorem total_sat5f (excl : ℕ → Bool) (hex : exclCount [5] excl stagePrimes 3 ≤ 3)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) (hM : 45 ≤ M) :
    satFull [5] sched5f 2 4 (range M) (stagePrimes ++ (stagesN ++ (stagesJ ++ l₃))) 3 delta0 -
      satDed [5] sched5f 4 3 45 excl stagePrimes 3 0 delta0 delta0 < (999 : ℝ) * 3 / 1000 := by
  have hrun := Sat5f.run
  have htr := Sat5f.trunc_run
  rw [Wsc_nat] at hrun htr
  have h := sat_chain_total [5] sched5f 2 4 3 Sat5f.st10 _ _ hrun htr
    (by decide) (by decide +kernel) excl hex l₃ h₃ h₃p M hM
  obtain ⟨e1,e2,e3⟩ := Sat5f.st10_vals
  rw [e1,e2,e3] at h
  have hn := (Nat.cast_lt (α := ℝ)).mpr num_sat5f
  push_cast at hn h
  rw [Wsc_real] at hn h
  norm_num at hn h
  linarith only [h,hn]

theorem total_sat7f (excl : ℕ → Bool) (hex : exclCount [7] excl stagePrimes 3 ≤ 4)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) (hM : 45 ≤ M) :
    satFull [7] sched7f 3 4 (range M) (stagePrimes ++ (stagesN ++ (stagesJ ++ l₃))) 3 delta0 -
      satDed [7] sched7f 4 4 45 excl stagePrimes 3 0 delta0 delta0 < (999 : ℝ) * 4 / 1000 := by
  have hrun := Sat7f.run
  have htr := Sat7f.trunc_run
  rw [Wsc_nat] at hrun htr
  have h := sat_chain_total [7] sched7f 3 4 4 Sat7f.st10 _ _ hrun htr
    (by decide) (by decide +kernel) excl hex l₃ h₃ h₃p M hM
  obtain ⟨e1,e2,e3⟩ := Sat7f.st10_vals
  rw [e1,e2,e3] at h
  have hn := (Nat.cast_lt (α := ℝ)).mpr num_sat7f
  push_cast at hn h
  rw [Wsc_real] at hn h
  norm_num at hn h
  linarith only [h,hn]

end SatInst
end NDCS

