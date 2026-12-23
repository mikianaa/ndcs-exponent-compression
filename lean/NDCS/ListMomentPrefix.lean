import NDCS.ListTailExact
import NDCS.MixedInstTrunc

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert GridRun CertStep ListProg ListProg.Run GridChain ContRun
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem truncGo_ge (S L W : ℕ) (skip T : List ℕ) (hW : 0<W) :
    ∀ (qs : List ℕ) (k m acc : ℕ), m≤(truncGo S L W skip T qs k m acc).1
  | [],_,_,_ => le_rfl
  | q::qs,k,m,acc => by
    simp only [truncGo]
    split_ifs with hs
    · exact truncGo_ge S L W skip T hW qs (k+1) m acc
    · simp only [force_eq]
      refine le_trans ?_ (truncGo_ge S L W skip T hW qs (k+1) _ _)
      have hmass : W≤mass3g W q (stageP q) (2*stageP q-stageT T k (stageP q)) := by
        unfold mass3g; split_ifs <;> omega
      have hi := le_cdiv (m*mass3g W q (stageP q) (2*stageP q-stageT T k (stageP q))) W hW
      have hcast : (m:ℝ)≤((m*mass3g W q (stageP q) (2*stageP q-stageT T k (stageP q)):ℕ):ℝ)/W := by
        rw [le_div_iff₀ (by exact_mod_cast hW)]
        push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmass) (Nat.cast_nonneg _)
      exact_mod_cast hcast.trans hi

theorem prefix_mass_after (qs T : List ℕ) (n : ℕ) (hn : n≤qs.length) :
    GridBridge.massAfter [] T (qs.take n) 3 GridCert.delta0 = fLaw qs T 3 n := by
  rw [massAfter_eq_iterConvV,← iterConv_eq,List.length_take,min_eq_left hn]
  have h : ∀ m≤n,iterConv (stLaw (stagesOf [] T (qs.take n) 3)) m=fLaw qs T 3 m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hm' : m<(qs.take n).length := by rw [List.length_take,min_eq_left hn]; omega
      rw [iterConv,fLaw,ih (by omega)]
      congr 1
      unfold stLaw GridCase.sq std
      rw [noSkip_get T (qs.take n) 3 m hm']
      have hget : (qs.take n).getD m 0=qs.getD m 0 := by
        rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_take]
        simp [show m<n by omega]
      rw [hget]
      simp [qAt,PAt,dAt,tAt,stageD,show 3+m-3=m by omega]
  exact h n le_rfl

theorem massAfter_eq_chain (skip T : List ℕ) (qs : List ℕ) (k : ℕ) (v : ℕ→ℝ) :
    GridBridge.massAfter skip T qs k v=GridChain.massAfter skip T qs k v := by
  induction qs generalizing k v with
  | nil => rfl
  | cons q qs ih =>
    simp only [GridBridge.massAfter,GridChain.massAfter]
    split_ifs <;> exact ih _ _

theorem prefix_full_moment (n M : ℕ) (hn : n≤2498) :
    (Wsc:ℝ)*∑ j∈range M, fLaw qsAll schedNs 3 n j*8^j≤momentN := by
  have hq : ∀ q∈qsAll.take n, 3≤q := fun q hq=>stagePrimes_ge q (by
    rw [← qsAll_eq]; exact List.mem_of_mem_take hq)
  have hv : ∀ j,0≤(Wsc:ℝ)*GridCert.delta0 j := by intro j; unfold GridCert.delta0; split_ifs <;> positivity
  have hinit : ∑ j∈range M,(Wsc:ℝ)*GridCert.delta0 j*8^j≤Wsc := by
    by_cases hM : M=0
    · simp [hM]
    · rw [sum_eq_single 0]
      · simp [GridCert.delta0]
      · intro j _ hj; simp [GridCert.delta0,hj]
      · simp; omega
  have hh := truncGo_fst 0 45 Wsc [] schedNs Wsc_pos M (qsAll.take n) 3 Wsc 0
    (fun j=>(Wsc:ℝ)*GridCert.delta0 j) hq hv hinit
  have hmass : ∀ j, GridChain.massAfter [] schedNs (qsAll.take n) 3 (fun j=>(Wsc:ℝ)*GridCert.delta0 j) j =
      Wsc*fLaw qsAll schedNs 3 n j := by
    intro j
    rw [massAfter_smul,← massAfter_eq_chain,prefix_mass_after _ _ _ (by rw [qsAll_length]; omega)]
  simp_rw [hmass] at hh
  have hm : (truncGo 0 45 Wsc [] schedNs (qsAll.take n) 3 Wsc 0).1 ≤ momentN := by
    have hrun := truncGo_append 0 45 Wsc [] schedNs (qsAll.take n) (qsAll.drop n) 3 Wsc 0
    rw [List.take_append_drop] at hrun
    have hge := truncGo_ge 0 45 Wsc [] schedNs Wsc_pos (qsAll.drop n)
      (3+(qsAll.take n).length)
      (truncGo 0 45 Wsc [] schedNs (qsAll.take n) 3 Wsc 0).1
      (truncGo 0 45 Wsc [] schedNs (qsAll.take n) 3 Wsc 0).2
    rw [← hrun,Wsc_eq,momentN_eq] at hge
    exact hge
  rw [mul_sum]
  refine le_trans (le_of_eq ?_) (hh.trans (by exact_mod_cast hm))
  apply sum_congr rfl
  intro j _; ring

end NDCS.ListInst

