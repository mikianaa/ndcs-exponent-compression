/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Certificate deduction via the true set of retained pair primes.
-/
import NDCS.SatInstPrefix

namespace NDCS
namespace SatInst
open GridSat GridRun GridCert

theorem satDed_of_pairset_le (skip T : List ℕ) (m cap n : ℕ) (Q : Finset ℕ)
    (qs rest : List ℕ) (k : ℕ) (hq : ∀ q ∈ qs ++ rest, 2 ≤ q)
    (hnd : qs.Nodup) (hcap : Q.card ≤ cap)
    (htop : mostProbable cap (stageXY skip T qs k) = true) :
    satDed skip T m cap n (exclOf Q qs k) qs k 0 delta0 delta0 ≤
      qDed skip T m (fun q => decide (q ∈ Q)) (qs ++ rest) k [] := by
  have hqpre : ∀ q ∈ qs, 2 ≤ q := fun q h => hq q (List.mem_append_left _ h)
  have hd := satDed_le_qDed skip T m cap n (exclOf Q qs k) (fun q => decide (q ∈ Q)) qs k hqpre
    (exclOf_ok skip Q qs k) (ntrue_pairsOf_cap skip T Q qs k cap hnd hcap)
    (probsOK_of_mostProbable skip T _ cap qs k hqpre htop)
  exact hd.trans (qDed_prefix_le skip T m _ qs rest k hq)

end SatInst
end NDCS

