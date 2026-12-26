import NDCSGeneral.MarkedNumerical
import NDCSGeneral.MixedSevenPairs
namespace NDCSGeneral
/-- Only the two doubled-five rectangles, the opposite-slice 5/7 grid,
    and the mixed-seven case remain as explicit hypotheses. -/
theorem weak_squarefree_of_four_cases
    (hno : NoFifteenBranch) (htwo : DoubleFifteenSameDigitBranch)
    (hop : SingleFiveOppositeBranch) (hs : MixedSevenSliceBranch) :
    WeakSquarefreeNoncoverage :=
  weak_squarefree_of_last_cases hno htwo hop mixed_large_verified hs
end NDCSGeneral
