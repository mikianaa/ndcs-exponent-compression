import NDCS.ListTwoMixedActual
import NDCS.GridRun7m
import NDCS.SatInstPairset

namespace NDCS.ListInst
open Finset GridRun GridCert GridSat SatInst InstOne
set_option maxHeartbeats 1500000
set_option maxRecDepth 50000

theorem mixed7_cap_numerical (Q : Finset ℕ) (hQ : Q.card≤4) (M : ℕ) (hM : 45≤M) :
    exactCapOn (ctables [6] [4] [some 4]) [7] schedNs 1
      (fun _ k=>exclOf Q stagePrimes 3 k) (range M) stagePrimes 3 GridCert.delta0/6 ≤ 723/1000 := by
  let sel := fun (_ : ℕ) k=>exclOf Q stagePrimes 3 k
  have hc : ∀ i<1,keep (ctables [6] [4] [some 4]) i=true→activeCount [7] sel i stagePrimes 3≤([4]:List ℕ).getD i 0 := by
    intro i hi _
    have he : i=0 := by omega
    subst i
    change exclCount [7] (exclOf Q stagePrimes 3) stagePrimes 3≤4
    rw [exclOf_count [7] schedNs Q]
    exact ntrue_pairsOf_cap [7] schedNs Q stagePrimes 3 4 InstOne.stagePrimes_sorted.nodup hQ
  have hh := Grid7m.finite_bound_7m sel hc M hM
  change exactCapOn (ctables [6] [4] [some 4]) [7] schedNs 1 sel (range M) stagePrimes 3 GridCert.delta0/6≤_
  generalize exactCapOn (ctables [6] [4] [some 4]) [7] schedNs 1 sel (range M) stagePrimes 3 GridCert.delta0=X at hh ⊢
  norm_num at hh ⊢
  linarith

end NDCS.ListInst

