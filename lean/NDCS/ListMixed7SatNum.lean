import NDCS.ListMixed7CapNum
import NDCS.ListSat7mChecked

namespace NDCS.ListInst
open Finset GridRun GridCert GridSat SatInst InstOne
set_option maxHeartbeats 1500000
set_option maxRecDepth 50000

theorem mixed7_sat_numerical (Q : Finset ℕ) (hQ : Q.card≤5) (M : ℕ) (hM : 45≤M) :
    (satFull [7] schedNs 5 4 (range M) stagePrimes 3 GridCert.delta0-
      qDed [7] schedNs 4 (fun q=>decide (q∈Q)) stagePrimes 3 []) / 6 ≤ 677/1000 := by
  let sel := exclOf Q stagePrimes 3
  have hex : exclCount [7] sel stagePrimes 3≤5 := by
    unfold sel
    rw [exclOf_count [7] schedNs Q]
    exact ntrue_pairsOf_cap [7] schedNs Q stagePrimes 3 5 InstOne.stagePrimes_sorted.nodup hQ
  have hd := satDed_of_pairset_le [7] schedNs 4 5 45 Q stagePrimes [] 3
    (by simpa using fun q hq=> (show 2≤q from by have := stagePrimes_ge q hq;omega))
    InstOne.stagePrimes_sorted.nodup hQ Sat7mChunked.most_probable
  simp only [List.append_nil] at hd
  have hn := Sat7mChunked.finite_bound sel hex M hM
  let X := satFull [7] schedNs 5 4 (range M) stagePrimes 3 GridCert.delta0
  let Y := satDed [7] schedNs 4 5 45 sel stagePrimes 3 0 GridCert.delta0 GridCert.delta0
  let Z := qDed [7] schedNs 4 (fun q=>decide (q∈Q)) stagePrimes 3 []
  change Y≤Z at hd
  change (10^42:ℝ)*(X-Y)≤_ at hn
  change (X-Z)/6≤_
  norm_num at hn ⊢
  linarith

end NDCS.ListInst

