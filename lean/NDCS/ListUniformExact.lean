import NDCS.ListUniform

namespace NDCS.ListInst
open Finset GridCase GridBridge GridRun GridCert CertStep ListProg ListProg.Run ListMath
set_option maxHeartbeats 3000000

theorem noSkip_get (T qs : List ℕ) (k₀ i : ℕ) (hi : i<qs.length) :
    (stagesOf [] T qs k₀).getD i (0,0,0) =
      (qs.getD i 0, stageT T (k₀+i) (stageP (qs.getD i 0)),stageD T (k₀+i) (qs.getD i 0)) := by
  induction qs generalizing k₀ i with
  | nil => simp at hi
  | cons q qs ih =>
    cases i with
    | zero => simp [stagesOf]
    | succ i =>
      have hii : i<qs.length := by simp at hi; omega
      simp only [stagesOf,List.not_mem_nil,if_false,List.getD_cons_succ]
      rw [ih (k₀+1) i hii,show k₀+1+i=k₀+(i+1) by omega]

theorem noSkip_length (T qs : List ℕ) (k₀ : ℕ) :
    (stagesOf [] T qs k₀).length = qs.length := by
  rw [InstTwo.stagesOf_length]
  simp

theorem unifExact_eq (T qs : List ℕ) (q P t : ℕ→ℕ)
    (hq : ∀ i<qs.length, q i=qs.getD i 0)
    (hP : ∀ i<qs.length,P i=stageP (q i))
    (ht : ∀ i<qs.length,t i=stageT T (3+i) (P i))
    (htP : ∀ i<qs.length,t i≤P i)
    (s : Finset ℕ) :
    exactCapOn onlyRow [] T 0 (fun _ _=>false) s qs 3 GridCert.delta0 =
      ∑ k∈range qs.length, ∑ j∈s, iterConv (fullLaw q P t) k j *
        rowPhi (t k) (2*P k-t k) 0 4 j := by
  rw [exactCapOn_eq_capList _ [] T _ _ (fun _ _=>false) _ qs 3 0 GridCert.delta0 (by simp),
    capList_eq_sum, noSkip_length]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.1 hk
  set st := stagesOf [] T qs 3
  have hh : ∀ i<qs.length, std st i=2*P i-t i := by
    intro i hi
    unfold std st
    rw [noSkip_get T qs 3 i hi,← hq i hi,← hP i hi, ht i hi]
    rw [hP i hi]
    rfl
  have hst : stt st k=t k := by
    unfold stt st
    rw [noSkip_get T qs 3 k hk',← hq k hk',← hP k hk',ht k hk']
  have hlaw : iterConvV (stLaw st) GridCert.delta0 k=iterConv (fullLaw q P t) k := by
    rw [← iterConv_eq]
    apply iterConv_congr
    intro i hi
    have hi' : i<qs.length := by omega
    unfold stLaw fullLaw
    rw [hh i hi']
    unfold GridCase.sq st
    rw [noSkip_get T qs 3 i hi',← hq i hi',← hP i hi']
  rw [hlaw,hh k hk',hst]
  simp [onlyRow,rowsExactOn,CRow.toRow]

theorem exact_to_uniform (T qs : List ℕ) (q P t : ℕ→ℕ)
    (hq : ∀ i<qs.length, q i=qs.getD i 0)
    (hP : ∀ i<qs.length,P i=stageP (q i))
    (ht : ∀ i<qs.length,t i=stageT T (3+i) (P i))
    (htP : ∀ i<qs.length,t i≤P i)
    (L M : ℕ) :
    exactCapOn onlyRow [] T 0 (fun _ _=>false) (Ico L M) qs 3 GridCert.delta0 =
      ∑ k∈range qs.length, ∑ j∈range M, iterConv (fullLaw q P t) k j *
        unifPay (P k) (t k) L ((2:ℝ)^j) := by
  rw [unifExact_eq T qs q P t hq hP ht htP]
  apply sum_congr rfl
  intro k hk
  simp_rw [unifPay_pow _ _ _ _ (htP k (mem_range.1 hk)),mul_ite,mul_zero]
  rw [← sum_filter]
  congr 1
  ext j
  simp [and_comm]

theorem massAfter_eq_iterConvV (T qs : List ℕ) (k₀ : ℕ) (v : ℕ→ℝ) :
    massAfter [] T qs k₀ v = iterConvV (stLaw (stagesOf [] T qs k₀)) v qs.length := by
  induction qs generalizing k₀ v with
  | nil => rfl
  | cons q qs ih =>
    simp only [massAfter,List.not_mem_nil,if_false,stagesOf,List.length_cons,iterConvV_succ]
    rw [ih]
    congr 2


end NDCS.ListInst


