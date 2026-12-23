import NDCS.ListRegSchedule
import NDCS.ListStarActual

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun Assembly
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

theorem schedule_small_indices (l₃ : List ℕ) :
    qSch (qsOf l₃) 2=11 ∧ qSch (qsOf l₃) 3=13 := by
  constructor
  · rw [qSch_prefix _ _ (by decide),qAt,qsAll_eq,GridRun.stagePrimes_eq]
    decide
  · rw [qSch_prefix _ _ (by decide),qAt,qsAll_eq,GridRun.stagePrimes_eq]
    decide

theorem schedule_small_params (l₃ : List ℕ) (H : ℕ) :
    rSch (qsOf l₃) H 2=1 ∧ rSch (qsOf l₃) H 3=1 ∧
    aq (qSch (qsOf l₃)) (deltaS (pSch (qsOf l₃)) (tSch (qsOf l₃))) 2=1/9 ∧
    aq (qSch (qsOf l₃)) (deltaS (pSch (qsOf l₃)) (tSch (qsOf l₃))) 3≤1/9 := by
  have ⟨h2,h3⟩ := schedule_small_indices l₃
  have hp2 : pSch (qsOf l₃) 2=11 := by rw [pSch,h2]; decide
  have hp3 : pSch (qsOf l₃) 3=13 := by rw [pSch,h3]; decide
  have ht2 : tSch (qsOf l₃) 2=4 := by rw [tSch,hp2]; decide
  have ht3 : tSch (qsOf l₃) 3=4 := by rw [tSch,hp3]; decide
  refine ⟨by simp [rSch,h2,hp2],by simp [rSch,h3,hp3],?_,?_⟩
  · rw [aq_eq _ _ _ 2 (by rw [hp2]; decide) (by rw [hp2,ht2]; decide) (by rw [h2]; decide),h2,hp2,ht2]
    norm_num
  · rw [aq_eq _ _ _ 3 (by rw [hp3]; decide) (by rw [hp3,ht3]; decide) (by rw [h3]; decide),h3,hp3,ht3]
    norm_num

end NDCS.ListInst

