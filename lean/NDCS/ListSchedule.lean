import NDCS.ListTailBridge
import NDCS.ListHypActual
import NDCS.ListSliceSingleton
import NDCS.ListLabelTotal
import NDCS.InstOneStages

namespace NDCS.ListInst
open Finset GridCase GridBridge GridRun GridCert CertStep ListProg ListProg.Run ListMath CaseInst InstOne
set_option maxHeartbeats 3000000

noncomputable def listQs (I : Finset ℕ) (n : ℕ→ℕ) := qsOf (l3Of (I.sup n))

noncomputable def qSch (qs : List ℕ) (i : ℕ) := if i<qs.length then qs.getD i 0 else 2
noncomputable def pSch (qs : List ℕ) (i : ℕ) := stageP (qSch qs i)
noncomputable def tSch (qs : List ℕ) (i : ℕ) := stageT schedNs (i+3) (pSch qs i)
noncomputable def rSch (qs : List ℕ) (H i : ℕ) := if qSch qs i=pSch qs i then 1 else H

theorem qSch_eq (qs : List ℕ) (i : ℕ) (hi : i<qs.length) :
    qSch qs i=qs.getD i 0 := if_pos hi

theorem qSch_prime (qs : List ℕ) (h : ∀ p∈qs,p.Prime) (i : ℕ) :
    (qSch qs i).Prime := by
  unfold qSch
  split_ifs with hi
  · apply h; rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]; exact List.getElem_mem hi
  · decide

theorem qSch_lt (qs : List ℕ) (h : qs.Pairwise (·<·)) (i j : ℕ) (hi : i<qs.length) (hj : j<qs.length) (hij : i<j) :
    qSch qs i<qSch qs j := by
  rw [qSch_eq _ _ hi,qSch_eq _ _ hj,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some,Option.getD_some]
  exact (List.pairwise_iff_getElem.1 h) i j hi hj hij

theorem qSch_inj (qs : List ℕ) (h : qs.Pairwise (·<·)) (i j : ℕ) (hi : i<qs.length) (hj : j<qs.length)
    (he : qSch qs i=qSch qs j) : i=j := by
  rcases lt_trichotomy i j with hlt|heq|hgt
  · have := qSch_lt qs h i j hi hj hlt; omega
  · exact heq
  · have := qSch_lt qs h j i hj hi hgt; omega

theorem qSch_prefix (l₃ : List ℕ) (i : ℕ) (hi : i<2498) :
    qSch (qsOf l₃) i=qAt qsAll (i+3) := by
  have hl : i<qsAll.length := by rw [qsAll_length]; exact hi
  have hqs : qsOf l₃ = qsAll++(ContRun.stagesN++(ContRun.stagesJ++l₃)) := by rw [qsAll_eq]; rfl
  unfold qAt
  rw [show i+3-3=i by omega,qSch_eq _ _ (by rw [hqs,List.length_append]; omega),hqs,
    List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hl]

theorem list_qs_length (l₃ : List ℕ) : 2498≤(qsOf l₃).length := by
  unfold qsOf
  rw [List.length_append,GridChain.stagePrimes_length]
  omega

theorem qSch_positions (l₃ : List ℕ) (i : ℕ) (hi : i<2498) :
    pos (qSch (qsOf l₃) i)=i+3 := by
  rw [qSch_prefix l₃ i hi]
  unfold qAt
  rw [show i+3-3=i by omega]
  exact qsAll_pos i hi

end NDCS.ListInst

