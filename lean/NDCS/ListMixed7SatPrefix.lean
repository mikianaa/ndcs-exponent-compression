import NDCS.ListMixed7SatStage
import NDCS.ListMixed7Prefix
import NDCS.ListMixed7SatNum

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep ListProg ListProg.Run Mixed CaseInst ContRun InstOne Slice GridRun SatInst GridSat
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

theorem sevenDed_schedule_aux (l₃ : List ℕ) (h₃ : L3OK l₃) (s : ℕ→Bool) :
    ∀ (qs : List ℕ) (i : ℕ), qsAll.drop i=qs →
      qDed [7] schedNs 4 s qs (3+i)
        (skipHist (qSch (qsOf l₃)) (aq (qSch (qsOf l₃)) (deltaS (pSch (qsOf l₃)) (tSch (qsOf l₃))))
          (fun j=>s (qSch (qsOf l₃) j)) 1 i).reverse =
      ∑ j∈range qs.length,sevenDed (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃))
        (fun j=>s (qSch (qsOf l₃) j)) 1 (i+j)
  | [],i,h => by simp [qDed]
  | x::qs,i,h => by
    obtain ⟨hqa,hi,hd⟩ := drop_cons_qAt h
    have hii : i<2498 := by rw [qsAll_length] at hi; exact hi
    obtain ⟨hqi,hPi,hti,hdi,h7⟩ := seven_stage_params l₃ h₃ qs i x h
    let q := qSch (qsOf l₃)
    let P := pSch (qsOf l₃)
    let t := tSch (qsOf l₃)
    let a := aq q (deltaS P t)
    let Q := fun j=>s (q j)
    let hist := skipHist q a Q 1
    let ded := sevenDed q P t Q 1
    change q i=x at hqi
    change P i=stageP x at hPi
    change t i=stageT schedNs (3+i) (stageP x) at hti
    change 2*P i-t i=stageD schedNs (3+i) x at hdi
    have hqp : ∀ i,(q i).Prime := qSch_prime _ (fun p hp=>(qsOf_prime h₃ p hp).1)
    have hP1 : 1≤P i := by
      have hh := (CaseInst.stageP_eq (q i) (hqp i).two_le).1
      change P i=q i∨P i+1=q i at hh
      have := (hqp i).two_le;omega
    have ht : t i≤P i := stageT_le _ _ _
    have ha : a i=binA schedNs (3+i) x := by
      unfold a
      rw [aq_eq _ _ _ _ hP1 ht (one_le_two.trans (hqp i).two_le)]
      rw [hdi,hqi,hPi]
      rfl
    have htail : ∑ j∈range qs.length,ded (i+1+j)=∑ j∈range qs.length,ded (i+(j+1)) := by
      apply sum_congr rfl;intro j _;rw [show i+1+j=i+(j+1) by omega]
    have hrec := sevenDed_schedule_aux l₃ h₃ s qs (i+1) hd
    change qDed [7] schedNs 4 s (x::qs) (3+i) (hist i).reverse=∑ j∈range (x::qs).length,ded (i+j)
    simp only [qDed,List.mem_singleton,List.length_cons,sum_range_succ',add_zero]
    by_cases he : x=7
    · rw [if_pos he]
      have hh : hist (i+1)=hist i := by simp [hist,skipHist,h7.1 he]
      rw [← hh,show 3+i+1=3+(i+1) by omega,hrec,htail]
      simp [ded,sevenDed,h7.1 he]
    · rw [if_neg he]
      have hh : (hist i).reverse++[(binA schedNs (3+i) x,s x)]=(hist (i+1)).reverse := by
        simp only [hist,skipHist,if_neg (fun h=>he (h7.2 h)),List.reverse_cons,a,Q,ha,hqi]
      rw [hh,show 3+i+1=3+(i+1) by omega,hrec,htail]
      have hhead : (if s x then 0 else pexp (cmin (stageT schedNs (3+i) (stageP x)) 4)
          (hist i).reverse/(stageD schedNs (3+i) x:ℝ))=ded i := by
        unfold ded sevenDed
        rw [if_neg (fun h=>he (h7.2 h))]
        change (if s x then _ else _)=(if Q i then _ else _)
        rw [← hti,← hdi,pexp_perm (List.reverse_perm (hist i)),Nat.cast_sub (show t i≤2*P i by omega)]
        push_cast
        simp [Q,hqi,hist,a]
      rw [hhead]
      ac_rfl

theorem sevenDed_schedule (l₃ : List ℕ) (h₃ : L3OK l₃) (Q : Finset ℕ) :
    qDed [7] schedNs 4 (fun x=>decide (x∈Q)) stagePrimes 3 [] =
      ∑ i∈range 2498,sevenDed (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃))
        (fun j=>decide (qSch (qsOf l₃) j∈Q)) 1 i := by
  have hh := sevenDed_schedule_aux l₃ h₃ (fun x=>decide (x∈Q)) qsAll 0 (by simp)
  rw [qsAll_length] at hh
  simpa only [qsAll_eq,add_zero,zero_add,skipHist,List.reverse_nil] using hh

theorem seven_sat_prefix (l₃ : List ℕ) (h₃ : L3OK l₃) (H : ℕ) (Q : Finset ℕ) (hQ : Q.card≤5) :
    (∑ i∈range 2498,sevenCostSch l₃ H (fun _=>true) i)-
      (∑ i∈range 2498,sevenDed (qSch (qsOf l₃)) (pSch (qsOf l₃)) (tSch (qsOf l₃))
        (fun j=>decide (qSch (qsOf l₃) j∈Q)) 1 i) ≤6*(677/1000) := by
  apply seven_prefix_from_rows l₃ h₃ H (fun _=>true) (677/1000) _
  intro M hM
  have hh := mixed7_sat_numerical Q hQ M hM
  rw [satSeven_schedule l₃ h₃ M,sevenDed_schedule l₃ h₃ Q] at hh
  linarith

end NDCS.ListInst



