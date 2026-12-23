import NDCS.ListInstLists
import NDCS.ListEps

namespace NDCS.ListInst
open Finset ListMath ListProg ListProg.Run GridCert ContRun
set_option maxHeartbeats 3000000

theorem label_total_lt (k : Assembly.ListKey) :
    labelValue k qsAll schedNs (10^42) 45 +
      (ContRun.contTail 4 massesN momentN : ℝ) + ((10^33:ℕ):ℝ) <
      (998/1000:ℝ)*((10^42:ℕ):ℝ) := by
  cases k <;>
    simp only [labelValue,labelOf,progCostK,Delta.deltaRun_full,Fifth.savings_full,Fifth.star5gain_full,
      ValueRank4.value,ValueTriple.value,ValuePair.value,ValueFork.value,ValueTriangle.value,
      ValueStar3.value,ValueStar4.value,ValueStar5.value,contTail_eq] <;> norm_num

theorem probAt_three : probAt qsAll schedNs 3 = 1/4 := by
  unfold probAt
  rw [show qAt qsAll 3=5 by decide +kernel]
  rw [show PAt qsAll 3=5 by decide +kernel, show dAt qsAll schedNs 3=8 by decide +kernel]
  norm_num

end NDCS.ListInst


