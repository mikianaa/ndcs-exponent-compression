import NDCSGeneral.ReducedCases
import NDCSGeneral.Single5Double7Routing
namespace NDCSGeneral
theorem single5_opposite_verified : SingleFiveOppositeBranch := by
  intro D a b v w hgt hsq hW h2 h6 h42 h30 hb hv hw hvw ha hBv hBw
  exact single5_double7_weak_case_noncover D a b v hgt hsq hW h2 h30 h42 hb hv hBv
    (fun d hd h7 hA=>ha 7 Nat.prime_seven ⟨d,hd,hA,h7⟩)

theorem weak_squarefree_of_three_cases
    (hno : NoFifteenBranch) (htwo : DoubleFifteenSameDigitBranch) (hs : MixedSevenSliceBranch) :
    WeakSquarefreeNoncoverage :=
  weak_squarefree_of_four_cases hno htwo single5_opposite_verified hs
end NDCSGeneral
