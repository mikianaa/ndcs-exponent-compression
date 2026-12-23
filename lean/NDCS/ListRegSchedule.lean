import NDCS.ListCentreSwap

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

noncomputable def regStageSch (l₃ : List ℕ) (M c i : ℕ) : ℝ :=
  let q := qSch (qsOf l₃)
  let P := pSch (qsOf l₃)
  let t := tSch (qsOf l₃)
  let v := iterConv (fullLaw q P t) i
  let w := iterConv (skipLaw q P t 2) i
  let D := 2*P i-t i
  if i<c then cst M (t i) D 1 v else if i=c then cst M (t i) D 4 v
    else (1-1/9)*cst M (t i) D 1 w+1/9*cst M (t i) D 5 w

theorem regEx_schedule_aux (l₃ : List ℕ) (M c : ℕ) :
    ∀ (qs : List ℕ) (i : ℕ), qsAll.drop i=qs →
    regEx schedNs M (c+3) (1/9) qs (3+i)
      (iterConv (fullLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃))) i)
      (iterConv (skipLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) 2) i) =
      ∑ j∈range qs.length,regStageSch l₃ M c (i+j)
  | [],i,h => by simp [regEx]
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
    have hvlaw : conv (lawPt q (stageP q) (stageD schedNs (3+i) q))
      (iterConv (fullLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃))) i)=
      iterConv (fullLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃))) (i+1) := by
      rw [iterConv,hlaw]
    have hwlaw : (if 3+i=5 then
          iterConv (skipLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) 2) i
        else conv (lawPt q (stageP q) (stageD schedNs (3+i) q))
          (iterConv (skipLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) 2) i)) =
      iterConv (skipLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) 2) (i+1) := by
      rw [iterConv,skipLaw]
      by_cases he : i=2
      · rw [if_pos (by omega),if_pos he,GridPad.conv_delta0_left]
      · rw [if_neg (by omega),if_neg he,hlaw]
    simp only [regEx,List.length_cons,sum_range_succ']
    rw [hvlaw,hwlaw,show 3+i+1=3+(i+1) by omega,regEx_schedule_aux l₃ M c qs (i+1) hd]
    have htail : ∑ j∈range qs.length,regStageSch l₃ M c (i+1+j)=
        ∑ j∈range qs.length,regStageSch l₃ M c (i+(j+1)) := by
      apply sum_congr rfl; intro j _; rw [show i+1+j=i+(j+1) by omega]
    rw [htail]
    have hhead : regStageSch l₃ M c (i+0)=
      (if 3+i<c+3 then cst M (stageT schedNs (3+i) (stageP q)) (stageD schedNs (3+i) q) 1
        (iterConv (fullLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃))) i)
       else if 3+i=c+3 then cst M (stageT schedNs (3+i) (stageP q)) (stageD schedNs (3+i) q) 4
        (iterConv (fullLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃))) i)
       else (1-1/9)*cst M (stageT schedNs (3+i) (stageP q)) (stageD schedNs (3+i) q) 1
        (iterConv (skipLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) 2) i)+
        1/9*cst M (stageT schedNs (3+i) (stageP q)) (stageD schedNs (3+i) q) 5
        (iterConv (skipLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) 2) i)) := by
      simp only [add_zero,regStageSch]
      rw [hdi,hti]
      have hlt : i<c ↔ 3+i<c+3 := by omega
      have heq : i=c ↔ 3+i=c+3 := by omega
      simp only [hlt,heq]
    rw [hhead]
    ac_rfl

theorem regEx_schedule (l₃ : List ℕ) (M c : ℕ) :
    regEx schedNs M (c+3) (1/9) GridRun.stagePrimes 3 GridCert.delta0 GridCert.delta0 =
      ∑ i∈range 2498,regStageSch l₃ M c i := by
  have h := regEx_schedule_aux l₃ M c qsAll 0 (by simp)
  rw [qsAll_length] at h
  simpa only [qsAll_eq,add_zero,zero_add,iterConv] using h

end NDCS.ListInst

