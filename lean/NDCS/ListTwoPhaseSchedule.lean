import NDCS.ListTwoPhaseProg

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

noncomputable def phaseStageSch (l₃ : List ℕ) (A c d L i : ℕ) : ℝ :=
  let q := qSch (qsOf l₃)
  let P := pSch (qsOf l₃)
  let t := tSch (qsOf l₃)
  mrowsEx (phaseRows A (c+3) (d+3) (i+3)) L (t i) (2*P i-t i)
    (iterConv (skipLaw q P t c) i)

theorem phaseEx_schedule_aux (l₃ : List ℕ) (A c d L : ℕ) :
    ∀ (qs : List ℕ) (i : ℕ), qsAll.drop i=qs →
    phaseEx A (c+3) (d+3) L qs (3+i)
      (iterConv (skipLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) c) i) =
      ∑ j∈range qs.length,phaseStageSch l₃ A c d L (i+j)
  | [],i,h => by simp [phaseEx]
  | q::qs,i,h => by
    obtain ⟨hqa,hi,hd⟩ := drop_cons_qAt h
    have hii : i<2498 := by rw [qsAll_length] at hi; exact hi
    have hq := qSch_prefix l₃ i hii
    have hqi : qSch (qsOf l₃) i=q := by
      rw [hq,qAt,show i+3-3=i by omega,hqa]
    have hPi : pSch (qsOf l₃) i=stageP q := by unfold pSch; rw [hqi]
    have hti : tSch (qsOf l₃) i=stageT schedNs (3+i) (stageP q) := by unfold tSch; rw [hPi,show i+3=3+i by omega]
    have hdi : 2*pSch (qsOf l₃) i-tSch (qsOf l₃) i=stageD schedNs (3+i) q := by rw [hPi,hti]; rfl
    have hlaw : fullLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) i =
      lawPt q (stageP q) (stageD schedNs (3+i) q) := by unfold fullLaw; rw [hqi,hdi,hPi]
    have hwlaw : (if 3+i=c+3 then
          iterConv (skipLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) c) i
        else conv (lawPt q (stageP q) (stageD schedNs (3+i) q))
          (iterConv (skipLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) c) i)) =
      iterConv (skipLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) c) (i+1) := by
      rw [iterConv,skipLaw]
      by_cases he : i=c
      · rw [if_pos (by omega),if_pos he,GridPad.conv_delta0_left]
      · rw [if_neg (by omega),if_neg he,hlaw]
    simp only [phaseEx,List.length_cons,sum_range_succ']
    rw [hwlaw,show 3+i+1=3+(i+1) by omega,phaseEx_schedule_aux l₃ A c d L qs (i+1) hd]
    have htail : ∑ j∈range qs.length,phaseStageSch l₃ A c d L (i+1+j)=
        ∑ j∈range qs.length,phaseStageSch l₃ A c d L (i+(j+1)) := by
      apply sum_congr rfl; intro j _; rw [show i+1+j=i+(j+1) by omega]
    rw [htail]
    have hhead : phaseStageSch l₃ A c d L (i+0)=
        mrowsEx (phaseRows A (c+3) (d+3) (3+i)) L (stageT schedNs (3+i) (stageP q)) (stageD schedNs (3+i) q)
          (iterConv (skipLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) c) i) := by
      simp only [add_zero,phaseStageSch]
      rw [hdi,hti,show i+3=3+i by omega]
    rw [hhead]
    ac_rfl

theorem phaseEx_schedule (l₃ : List ℕ) (A c d L : ℕ) :
    phaseEx A (c+3) (d+3) L GridRun.stagePrimes 3 GridCert.delta0 =
      ∑ i∈range 2498,phaseStageSch l₃ A c d L i := by
  have h := phaseEx_schedule_aux l₃ A c d L qsAll 0 (by simp)
  rw [qsAll_length] at h
  simpa only [qsAll_eq,add_zero,zero_add,iterConv] using h

theorem schedule_first_two (l₃ : List ℕ) :
    qSch (qsOf l₃) 0=5 ∧ qSch (qsOf l₃) 1=7 := by
  constructor
  · rw [qSch_prefix _ _ (by decide),qAt,qsAll_eq,GridRun.stagePrimes_eq]; decide
  · rw [qSch_prefix _ _ (by decide),qAt,qsAll_eq,GridRun.stagePrimes_eq]; decide

theorem schedule_first_two_params (l₃ : List ℕ) (H : ℕ) :
    rSch (qsOf l₃) H 0=1 ∧ rSch (qsOf l₃) H 1=1 ∧
    aq (qSch (qsOf l₃)) (deltaS (pSch (qsOf l₃)) (tSch (qsOf l₃))) 0=1/4 ∧
    aq (qSch (qsOf l₃)) (deltaS (pSch (qsOf l₃)) (tSch (qsOf l₃))) 1=1/6 := by
  have ⟨h0,h1⟩ := schedule_first_two l₃
  have hp0 : pSch (qsOf l₃) 0=5 := by rw [pSch,h0]; decide
  have hp1 : pSch (qsOf l₃) 1=7 := by rw [pSch,h1]; decide
  have ht0 : tSch (qsOf l₃) 0=2 := by rw [tSch,hp0]; decide
  have ht1 : tSch (qsOf l₃) 1=2 := by rw [tSch,hp1]; decide
  refine ⟨by simp [rSch,h0,hp0],by simp [rSch,h1,hp1],?_,?_⟩
  · rw [aq_eq _ _ _ 0 (by rw [hp0]; decide) (by rw [hp0,ht0]; decide) (by rw [h0]; decide),h0,hp0,ht0]
    norm_num
  · rw [aq_eq _ _ _ 1 (by rw [hp1]; decide) (by rw [hp1,ht1]; decide) (by rw [h1]; decide),h1,hp1,ht1]
    norm_num

end NDCS.ListInst

