import NDCS.Assembly
import NDCS.ListTwoMixedClose
import NDCS.InstOneSatCase
import NDCS.InstTwoAssemble
import NDCS.InstTwoPadded
import NDCS.Inst35Assemble
import NDCS.Inst35b7n
import NDCS.ListCaseActual

namespace NDCS
namespace Assembly
open ListInst

/-- All routed cases except mixed7, which is the remaining explicit premise. -/
theorem caseBounds_of_mixed7
    (hmixed : ∀ D a b v, SliceCtx D a b v → Mixed7Case D b v → False) : CaseBounds := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hmixed,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intros; exact ListInst.case_lists ‹_› ‹_›
  · intros; exact InstOne.case_5t ‹_› ‹_›
  · intros; exact InstOne.case_5f ‹_› ‹_› ‹_›
  · intros; exact InstOne.case_5f_sat ‹_› ‹_› ‹_›
  · intros; exact InstOne.case_7f ‹_› ‹_› ‹_›
  · intros; exact InstOne.case_7f_sat ‹_› ‹_› ‹_›
  · intros; exact InstTwo.case_57 ‹_› ‹_›
  · intros; exact InstTwo.case_511 ‹_› ‹_›
  · intros; exact InstTwo.case_5g ‹_› ‹_›
  · intros; exact InstTwo.case_7g ‹_› ‹_› ‹_›
  · intro D a b v p r ctx hp hr h; exact InstTwo.case_gg ctx hp hr h
  · intros; exact ListInst.case_5big ‹_› ‹_› ‹_›
  · intros; exact ListInst.case_7big ‹_› ‹_› ‹_›
  · intros; exact ListInst.case_11big ‹_› ‹_› ‹_›
  · intro D a b v p r ctx hp hr h; exact ListInst.case_bigbig ctx hp hr h
  · intros; exact ListInst.case_star_small ‹_› ‹_› ‹_›
  · intros; exact ListInst.case_star_large ‹_› ‹_› ‹_›
  · exact Inst35.case_35a0
  · exact Inst35.case_35a1
  · exact Inst35.case_35a2
  · exact Inst35.case_35a3
  · exact Inst35.case_35a4
  · intros; exact ListInst.case_35b_lists ‹_› ‹_› ‹_›
  · intros; exact Inst35.case_7n ‹_› ‹_› ‹_›
  · intros; exact ListInst.case_35b_star_small ‹_› ‹_› ‹_› ‹_›
  · intros; exact ListInst.case_35b_star_large ‹_› ‹_› ‹_› ‹_›
  · exact Inst35.case_35c0
  · exact Inst35.case_35c1
  · exact Inst35.case_35c2

theorem sixPrimeTheorem_of_mixed7
    (hmixed : ∀ D a b v, SliceCtx D a b v → Mixed7Case D b v → False) : SixPrimeTheorem :=
  sixPrimeTheorem_of_caseBounds (caseBounds_of_mixed7 hmixed)

end Assembly
end NDCS

