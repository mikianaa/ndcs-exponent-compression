import NDCS.ListMixed7Affine
import NDCS.SatInstRows

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun SatInst GridSat
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

noncomputable def sevenStageSch (l₃ : List ℕ) (s : ℕ→Bool) (M i : ℕ) : ℝ :=
  let q := qSch (qsOf l₃)
  let P := pSch (qsOf l₃)
  let t := tSch (qsOf l₃)
  let v := iterConv (skipLaw q P t 1) i
  if i=1 then 0 else
    5*(∑ j∈range M,v j*rowPhi (t i) (2*P i-t i) 0 1 j)+
    ∑ j∈range M,v j*rowPhi (t i) (2*P i-t i) (if s (q i) then 0 else 4) 5 j

theorem seven_stage_params (l₃ : List ℕ) (h₃ : L3OK l₃) (qs : List ℕ) (i x : ℕ)
    (h : qsAll.drop i=x::qs) :
    qSch (qsOf l₃) i=x ∧ pSch (qsOf l₃) i=stageP x ∧
    tSch (qsOf l₃) i=stageT schedNs (3+i) (stageP x) ∧
    2*pSch (qsOf l₃) i-tSch (qsOf l₃) i=stageD schedNs (3+i) x ∧
    (x=7↔i=1) := by
  obtain ⟨hqa,hi,hd⟩ := drop_cons_qAt h
  have hii : i<2498 := by rw [qsAll_length] at hi; exact hi
  have hqi : qSch (qsOf l₃) i=x := by
    rw [qSch_prefix l₃ i hii,qAt,show i+3-3=i by omega,hqa]
  have hPi : pSch (qsOf l₃) i=stageP x := by unfold pSch; rw [hqi]
  have hti : tSch (qsOf l₃) i=stageT schedNs (3+i) (stageP x) := by
    unfold tSch; rw [hPi,show i+3=3+i by omega]
  have hdi : 2*pSch (qsOf l₃) i-tSch (qsOf l₃) i=stageD schedNs (3+i) x := by rw [hPi,hti]; rfl
  refine ⟨hqi,hPi,hti,hdi,?_⟩
  have hK := list_qs_length l₃
  have h7 := (schedule_first_two l₃).2
  constructor
  · intro he
    exact qSch_inj _ (qsOf_sorted h₃) i 1 (by omega) (by omega) (by rw [hqi,h7,he])
  · intro he; rw [he,h7] at hqi; exact hqi.symm

theorem sevenExact_schedule_aux (l₃ : List ℕ) (h₃ : L3OK l₃) (s : ℕ→Bool)
    (rows : List CRow) (np : ℕ) (sel : ℕ→ℕ→Bool) (M : ℕ)
    (hpay : ∀ i<2498,∀ v : ℕ→ℝ,
      rowsExactOn (rows.map CRow.toRow) (tSch (qsOf l₃) i)
        (2*pSch (qsOf l₃) i-tSch (qsOf l₃) i) (range M) v+
      (∑ j∈range np,if sel j (3+i) then partIncr rows (tSch (qsOf l₃) i)
        (2*pSch (qsOf l₃) i-tSch (qsOf l₃) i) j (range M) v else 0)=
      5*(∑ j∈range M,v j*rowPhi (tSch (qsOf l₃) i) (2*pSch (qsOf l₃) i-tSch (qsOf l₃) i) 0 1 j)+
      ∑ j∈range M,v j*rowPhi (tSch (qsOf l₃) i) (2*pSch (qsOf l₃) i-tSch (qsOf l₃) i)
        (if s (qSch (qsOf l₃) i) then 0 else 4) 5 j) :
    ∀ (qs : List ℕ) (i : ℕ), qsAll.drop i=qs →
      exactCapOn rows [7] schedNs np sel (range M) qs (3+i)
        (iterConv (skipLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) 1) i)=
        ∑ j∈range qs.length,sevenStageSch l₃ s M (i+j)
  | [],i,h => by simp [exactCapOn]
  | x::qs,i,h => by
    obtain ⟨hqa,hi,hd⟩ := drop_cons_qAt h
    have hii : i<2498 := by rw [qsAll_length] at hi; exact hi
    obtain ⟨hqi,hPi,hti,hdi,h7⟩ := seven_stage_params l₃ h₃ qs i x h
    let law := skipLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) 1
    let V := iterConv law i
    have hlaw : fullLaw (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃)) i =
      lawPt x (stageP x) (stageD schedNs (3+i) x) := by unfold fullLaw; rw [hqi,hdi,hPi]
    have hwlaw : (if x=7 then V else conv (lawPt x (stageP x) (stageD schedNs (3+i) x)) V)=
      iterConv law (i+1) := by
      rw [iterConv]
      unfold law skipLaw
      by_cases he : i=1
      · rw [if_pos (h7.2 he),if_pos he,GridPad.conv_delta0_left]
        rfl
      · rw [if_neg (fun hh=>he (h7.1 hh)),if_neg he,hlaw]
        rfl
    have htail : ∑ j∈range qs.length,sevenStageSch l₃ s M (i+1+j)=
      ∑ j∈range qs.length,sevenStageSch l₃ s M (i+(j+1)) := by
      apply sum_congr rfl;intro j _;rw [show i+1+j=i+(j+1) by omega]
    have hrec := sevenExact_schedule_aux l₃ h₃ s rows np sel M hpay qs (i+1) hd
    simp only [exactCapOn,List.mem_singleton,List.length_cons,sum_range_succ',add_zero]
    by_cases he : x=7
    · rw [if_pos he]
      have hV : V=iterConv law (i+1) := by simpa only [he,if_true] using hwlaw
      change exactCapOn rows [7] schedNs np sel (range M) qs (3+i+1) V=_
      rw [hV,show 3+i+1=3+(i+1) by omega,hrec,htail]
      simp [sevenStageSch,h7.1 he]
    · rw [if_neg he]
      have hV : conv (lawPt x (stageP x) (stageD schedNs (3+i) x)) V=iterConv law (i+1) := by simpa only [he,if_false] using hwlaw
      change _+exactCapOn rows [7] schedNs np sel (range M) qs (3+i+1)
        (conv (lawPt x (stageP x) (stageD schedNs (3+i) x)) V)=_
      rw [hV,show 3+i+1=3+(i+1) by omega,hrec,htail,← hti,← hdi,hpay i hii]
      simp only [sevenStageSch,if_neg (fun hh=>he (h7.2 hh))]
      ac_rfl

theorem capSeven_schedule (l₃ : List ℕ) (h₃ : L3OK l₃) (Q : Finset ℕ) (M : ℕ) :
    exactCapOn (ctables [6] [4] [some 4]) [7] schedNs 1
      (fun _ k=>exclOf Q stagePrimes 3 k) (range M) stagePrimes 3 GridCert.delta0 =
      ∑ i∈range 2498,sevenStageSch l₃ (fun q=>decide (q∈Q)) M i := by
  have hh := sevenExact_schedule_aux l₃ h₃ (fun q=>decide (q∈Q)) (ctables [6] [4] [some 4]) 1
    (fun _ k=>exclOf Q stagePrimes 3 k) M (by
      intro i hi v
      simp only [range_one,sum_singleton]
      have he : exclOf Q stagePrimes 3 (3+i)=decide (qSch (qsOf l₃) i∈Q) := by
        unfold exclOf
        rw [qSch_prefix l₃ i hi,qAt,qsAll_eq,show 3+i-3=i by omega,show i+3-3=i by omega]
      simp only [he]
      exact sevenRows_pay _ _ M (stageT_le _ _ _) _ v) qsAll 0 (by simp)
  rw [qsAll_length] at hh
  simpa only [qsAll_eq,add_zero,zero_add,iterConv] using hh

theorem satSeven_schedule (l₃ : List ℕ) (h₃ : L3OK l₃) (M : ℕ) :
    satFull [7] schedNs 5 4 (range M) stagePrimes 3 GridCert.delta0 =
      ∑ i∈range 2498,sevenStageSch l₃ (fun _=>true) M i := by
  have hh := sevenExact_schedule_aux l₃ h₃ (fun _=>true) (satRows 5 4) 0
    (fun _ _=>false) M (by
      intro i hi v
      simp only [range_zero,sum_empty,add_zero,if_true]
      simp [rowsExactOn,satRows,CRow.toRow]) qsAll 0 (by simp)
  rw [qsAll_length] at hh
  simpa only [satFull,qsAll_eq,add_zero,zero_add,iterConv] using hh

end NDCS.ListInst


