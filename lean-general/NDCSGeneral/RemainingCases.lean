import NDCSGeneral.RuleEarlyBounds
import NDCSGeneral.DoubledFiveDispatch
import NDCSGeneral.MixedLargeRouting
namespace NDCSGeneral

theorem all_six_rules_verified : RuleBound := ruleTotal_lt_one

/-- The unresolved ingredients are two rectangle cases, the opposite-slice
    grid, and the large/seven mixed-star bounds. No numerical six-rule
    hypothesis remains. -/
theorem weak_squarefree_of_last_cases
    (hno : NoFifteenBranch) (htwo : DoubleFifteenSameDigitBranch)
    (hop : SingleFiveOppositeBranch) (hl : MixedLargeSliceBranch)
    (hs : MixedSevenSliceBranch) : WeakSquarefreeNoncoverage :=
  weak_squarefree_of_remaining_branches all_six_rules_verified
    (doubled_five_of_two_rectangles all_six_rules_verified hno htwo)
    (mixed_A_dispatch hl hs)
    (mixed_BC_of_three_branches (mixed_large_BC_dispatch hl) (mixed_seven_BC_dispatch hs) hop)

end NDCSGeneral
