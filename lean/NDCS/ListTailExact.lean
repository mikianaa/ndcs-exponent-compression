import NDCS.ListTailBridge
import NDCS.InstOneStages
import NDCS.ListLabelTotal

namespace NDCS.ListInst
open Finset GridCase GridBridge GridRun GridCert CertStep ListProg ListProg.Run ListMath ContRun GridChain Continuation InstOne
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

theorem list_first_mass :
    GridBridge.massAfter [] schedNs qsAll 3 GridCert.delta0 = fLaw qsAll schedNs 3 2498 := by
  rw [massAfter_eq_iterConvV,← iterConv_eq,qsAll_length]
  have h : ∀ n≤2498, iterConv (stLaw (stagesOf [] schedNs qsAll 3)) n = fLaw qsAll schedNs 3 n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hn' : n<qsAll.length := by rw [qsAll_length]; omega
      rw [iterConv,fLaw,ih (by omega)]
      congr 1
      unfold stLaw GridCase.sq std
      rw [noSkip_get schedNs qsAll 3 n hn']
      simp [qAt,PAt,dAt,tAt,stageD,show 3+n-3=n by omega]
  exact h _ le_rfl

theorem exact_first_trunc_bound (M : ℕ) :
    (Wsc:ℝ)*exactCapOn onlyRow [] schedNs 0 (fun _ _=>false) (Ico 45 M) qsAll 3 GridCert.delta0 ≤
      ((truncGo 8 45 Wsc [] schedNs qsAll 3 Wsc 0).2:ℝ) := by
  have hW : 0<Wsc := Wsc_pos
  have h0 : ∀ j,0≤(Wsc:ℝ)*GridCert.delta0 j := by intro j; unfold GridCert.delta0; split_ifs <;> positivity
  have hinit : ∑ j∈range M,(Wsc:ℝ)*GridCert.delta0 j*8^j ≤ Wsc := by
    by_cases hM : M=0
    · simp [hM]
    · rw [sum_eq_single 0]
      · simp [GridCert.delta0]
      · intro j _ hj; simp [GridCert.delta0,hj]
      · simp; omega
  have hq : ∀ q∈qsAll,3≤q := by rw [qsAll_eq]; exact stagePrimes_ge
  have h := trunc_sound onlyRow [] schedNs 0 (fun _ _=>false) 45 M Wsc hW (by simp)
    qsAll 3 Wsc 0 (fun j=>(Wsc:ℝ)*GridCert.delta0 j) hq h0 hinit
  rw [show rowsS onlyRow=8 by decide, exactCapOn_smul] at h
  simp only [Nat.cast_zero,zero_add] at h
  exact h

theorem exact_post_bound (l₃ : List ℕ) (h₃ : L3OK l₃) (M : ℕ) (hM : 45≤M) :
    (Wsc:ℝ)*exactCapOn onlyRow [] schedNs 0 (fun _ _=>false) (range M)
      (stagesN ++ (stagesJ ++ l₃)) 2501 (GridBridge.massAfter [] schedNs qsAll 3 GridCert.delta0) ≤
      (postBound 4 massesN momentN:ℝ) := by
  rw [list_first_mass]
  let v := fLaw qsAll schedNs 3 2498
  let rest := stagesN ++ (stagesJ ++ l₃)
  have hv : ∀ j,0≤v j := fLaw_nonneg qsAll schedNs good_qsAll 3 (by omega) 2498 (by rw [qsAll_length])
  have hq : ∀ q∈rest,17≤q ∧ q∉([]:List ℕ) := fun q hq=>⟨by have := rest_ge l₃ h₃.2 q hq; omega,by simp⟩
  have hst : Stages rest := fun q hq=>by have := rest_ge l₃ h₃.2 q hq; omega
  have hd := massesN_dom
  have hpost := post_exact onlyRow [] schedNs 0 (fun _ _=>false) M (by simp) rest 2501 v hq (by norm_num)
    (by decide +kernel) hv
  simp only [onlyRow,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.cast_one,one_mul,add_zero] at hpost
  have h1 := fwdCost_le_cost 4 M rest v hst hv
  have hlen : massesN.length=45 := hd.1
  have hdom : ∀ j<massesN.length,(Wsc:ℝ)*v j≤massesN.getD j 0 := by
    intro j hj
    rw [Wsc_eq]
    rw [hlen] at hj
    exact hd.2 j hj
  have hm : (Wsc:ℝ)*∑ j∈range M,v j*8^j≤momentN := by
    rw [Wsc_eq]
    exact list_moment_full M
  have h2 := post_row l₃ h₃.1 h₃.2 massesN v hv hdom M (by rwa [hlen]) momentN hm 4 (by norm_num)
  change exactCapOn onlyRow [] schedNs 0 (fun _ _=>false) (range M) rest 2501 v ≤ fwdCost 4 M rest v at hpost
  change (Wsc:ℝ)*exactCapOn onlyRow [] schedNs 0 (fun _ _=>false) (range M) rest 2501 v ≤ _
  have hW : (0:ℝ)≤Wsc := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_left (hpost.trans h1) hW).trans h2

theorem sum_range_split (f : ℕ→ℝ) (N K : ℕ) (hNK : N≤K) :
    ∑ k∈range K,f k = (∑ k∈range N,f k) + ∑ k∈Ico N K,f k := by
  have hd : Disjoint (range N) (Ico N K) := by
    rw [disjoint_left]; intro k hk hk'; simp at hk hk'; omega
  rw [← sum_union hd]
  congr 1
  ext k
  simp; omega

theorem prefix_getD (a b : List ℕ) (i : ℕ) (hi : i<a.length) :
    (a++b).getD i 0=a.getD i 0 := by
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

theorem exact_suffix_eq (qs rest T : List ℕ) (q P t : ℕ→ℕ)
    (hq : ∀ i<(qs++rest).length,q i=(qs++rest).getD i 0)
    (hP : ∀ i<(qs++rest).length,P i=stageP (q i))
    (ht : ∀ i<(qs++rest).length,t i=stageT T (3+i) (P i))
    (htP : ∀ i<(qs++rest).length,t i≤P i) (M : ℕ) :
    exactCapOn onlyRow [] T 0 (fun _ _=>false) (range M) rest (3+qs.length)
      (GridBridge.massAfter [] T qs 3 GridCert.delta0) =
      ∑ k∈Ico qs.length (qs++rest).length,∑ j∈range M,
        iterConv (fullLaw q P t) k j * unifPay (P k) (t k) 0 ((2:ℝ)^j) := by
  have hfull := exact_to_uniform T (qs++rest) q P t hq hP ht htP 0 M
  have hpre := exact_to_uniform T qs q P t
    (fun i hi=> (hq i (by simp;omega)).trans (prefix_getD qs rest i hi))
    (fun i hi=>hP i (by simp;omega)) (fun i hi=>ht i (by simp;omega))
    (fun i hi=>htP i (by simp;omega)) 0 M
  rw [Nat.Ico_zero_eq_range,GridBridge.exactCapOn_append] at hfull
  rw [Nat.Ico_zero_eq_range] at hpre
  rw [sum_range_split _ qs.length (qs++rest).length (by simp)] at hfull
  linarith

end NDCS.ListInst

