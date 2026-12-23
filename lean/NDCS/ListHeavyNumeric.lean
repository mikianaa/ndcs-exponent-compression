import NDCS.ListMomentPrefix
import NDCS.MixedRunLarge
import NDCS.MixedTailGen

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert GridRun CertStep ListProg ListProg.Run Mixed ContRun
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem cst_tail_bound (L M t d h : ℕ) (v : ℕ→ℝ) (hM : L≤M) (hd : 1≤d)
    (hv : ∀ j,0≤v j) (μ : ℝ) (hm : ∑ j∈range M,v j*8^j≤μ) :
    cst M t d h v-cst L t d h v ≤ 2*h*μ/4^L := by
  unfold cst
  rw [← sum_range_add_sum_Ico (fun j=>v j*rowPhi t d 0 h j) hM,add_sub_cancel_left]
  have hpoint : ∀ j∈Ico L M,v j*rowPhi t d 0 h j ≤ (2*(h:ℝ))*(v j*2^j) := by
    intro j _
    unfold rowPhi NDCS.pos
    have hdd : (1:ℝ)≤d := by exact_mod_cast hd
    have hnum : max (2*(h:ℝ)*2^j-t-2*(↑(0:ℕ):ℝ)) 0 ≤ 2*(h:ℝ)*2^j := by
      apply max_le
      · have htR : (0:ℝ)≤t := Nat.cast_nonneg _
        linarith
      · positivity
    have hnon : 0≤2*(h:ℝ)*2^j := by positivity
    have hle : max (2*(h:ℝ)*2^j-t-2*(↑(0:ℕ):ℝ)) 0 / d ≤ 2*(h:ℝ)*2^j := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [hnum, mul_nonneg hnon (sub_nonneg.2 hdd)]
    calc _≤v j*(2*(h:ℝ)*2^j) := mul_le_mul_of_nonneg_left hle (hv j)
         _=_ := by ring
  have hs := sum_le_sum hpoint
  rw [← mul_sum] at hs
  have ht := tail_two_le v hv L M
  refine hs.trans ?_
  have hc : 0≤2*(h:ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right hm (by positivity))) hc
  exact hh.trans (le_of_eq (by ring))

noncomputable def heavyStage (T qs0 : List ℕ) (M c i : ℕ) : ℝ :=
  let k:=3+i
  let v:=fLaw qs0 T 3 i
  let t:=tAt qs0 T k
  let d:=dAt qs0 T k
  if k<c then cst M t d 1 v else if k=c then cst M t d 4 v
  else 13/14*cst M t d 1 v+1/14*cst M t d 5 (conv geom v)

theorem heavyEx_fLaw_aux (qs0 T : List ℕ) (M c : ℕ) :
    ∀ (qs : List ℕ) (i : ℕ), qs0.drop i=qs →
      heavyEx T M c qs (3+i) (fLaw qs0 T 3 i) =
        ∑ j∈range qs.length,heavyStage T qs0 M c (i+j)
  | [],i,h => by simp [heavyEx]
  | q::qs,i,h => by
    obtain ⟨hqa,hi,hd⟩ := drop_cons_qAt h
    simp only [heavyEx,List.length_cons,sum_range_succ']
    have hstep : qAt qs0 (3+i)=q := by unfold qAt; rw [show 3+i-3=i by omega,hqa]
    have hlaw : conv (lawPt q (stageP q) (stageD T (3+i) q)) (fLaw qs0 T 3 i)=fLaw qs0 T 3 (i+1) := by
      rw [fLaw]; simp [hstep,PAt,dAt,tAt,stageD]
    rw [hlaw,show 3+i+1=3+(i+1) by omega,heavyEx_fLaw_aux qs0 T M c qs (i+1) hd]
    have htail : ∑ j∈range qs.length,heavyStage T qs0 M c (i+1+j)=
        ∑ j∈range qs.length,heavyStage T qs0 M c (i+(j+1)) := by
      apply sum_congr rfl; intro j _; rw [show i+1+j=i+(j+1) by omega]
    rw [htail]
    have hhead : heavyStage T qs0 M c (i+0)=
      (if 3+i<c then cst M (stageT T (3+i) (stageP q)) (stageD T (3+i) q) 1 (fLaw qs0 T 3 i)
       else if 3+i=c then cst M (stageT T (3+i) (stageP q)) (stageD T (3+i) q) 4 (fLaw qs0 T 3 i)
       else 13/14*cst M (stageT T (3+i) (stageP q)) (stageD T (3+i) q) 1 (fLaw qs0 T 3 i) +
        1/14*cst M (stageT T (3+i) (stageP q)) (stageD T (3+i) q) 5 (conv geom (fLaw qs0 T 3 i))) := by
      simp only [add_zero,heavyStage,tAt,dAt,PAt,hstep,stageD]
    rw [hhead]
    ac_rfl

theorem heavyEx_fLaw (M c : ℕ) :
    heavyEx schedNs M c stagePrimes 3 GridCert.delta0 =
      ∑ i∈range 2498,heavyStage schedNs qsAll M c i := by
  have h := heavyEx_fLaw_aux qsAll schedNs M c qsAll 0 (by simp)
  rw [qsAll_length] at h
  simpa only [qsAll_eq,add_zero,zero_add,fLaw] using h

theorem heavy_finite_ext (M c : ℕ) (hM : 45≤M) (hc3 : 3≤c)
    (hc : 2501≤c∨17≤stagePrimes.getD (c-3) 0) :
    (Wsc:ℝ)*heavyEx schedNs M c stagePrimes 3 GridCert.delta0 ≤
      (826016138578708291882620895714108995827482:ℝ)+10^33/2 := by
  let μ : ℝ := (momentN:ℝ)/Wsc
  have hW : (0:ℝ)<Wsc := by exact_mod_cast Wsc_pos
  have hμ : 0≤μ := by dsimp [μ]; positivity
  have h : ∀ i<2498,heavyStage schedNs qsAll M c i-heavyStage schedNs qsAll 45 c i≤20*μ/4^45 := by
    intro i hi
    let v:=fLaw qsAll schedNs 3 i
    have hv : ∀ j,0≤v j := fLaw_nonneg qsAll schedNs good_qsAll 3 (by omega) i (by rw [qsAll_length];omega)
    have hm : ∑ j∈range M,v j*8^j≤μ := by
      rw [le_div_iff₀ hW,mul_comm]
      exact prefix_full_moment i M hi.le
    have hd : 1≤dAt qsAll schedNs (3+i) := by
      have h := stage_ok_at qsAll schedNs good_qsAll (3+i) (by rw [qsAll_length]; omega)
      omega
    have hm' := shift_moment v hv M
    have hm'' : ∑ j∈range M,conv geom v j*8^j≤16/9*μ :=
      hm'.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
    have h1 := cst_tail_bound 45 M (tAt qsAll schedNs (3+i)) _ 1 v hM hd hv μ hm
    have h4 := cst_tail_bound 45 M (tAt qsAll schedNs (3+i)) _ 4 v hM hd hv μ hm
    have h5 := cst_tail_bound 45 M (tAt qsAll schedNs (3+i)) _ 5 (conv geom v) hM hd
      (fun j=>conv_nonneg _ _ geom_nonneg hv j) (16/9*μ) hm''
    dsimp only [heavyStage]
    split_ifs <;> norm_num at h1 h4 h5 ⊢ <;> linarith
  have hsum : (∑ i∈range 2498,heavyStage schedNs qsAll M c i)-
      (∑ i∈range 2498,heavyStage schedNs qsAll 45 c i)≤2498*(20*μ/4^45) := by
    rw [← sum_sub_distrib]
    have hh := sum_le_sum (s:=range 2498) (g:=fun _=>20*μ/4^45) (fun i hi=>h i (mem_range.1 hi))
    simpa using hh
  rw [← heavyEx_fLaw M c,← heavyEx_fLaw 45 c] at hsum
  have hc1 := MLarge.heavy_bound c hc3 hc
  have hW' : (Wsc:ℝ)=10^42 := by rw [Wsc_eq]; norm_num
  rw [← hW'] at hc1
  have hmul := mul_le_mul_of_nonneg_left hsum hW.le
  have hn : (Wsc:ℝ)*(2498*(20*μ/4^45))≤10^33/2 := by
    dsimp [μ]
    rw [Wsc_eq]
    norm_num [momentN]
  linarith

end NDCS.ListInst

