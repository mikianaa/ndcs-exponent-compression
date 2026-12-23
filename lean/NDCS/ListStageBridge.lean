import NDCS.ListLawBridge
import NDCS.ListWeightActual
import NDCS.ListRunDefs

namespace NDCS.ListInst
open Finset GridCase GridBridge ListMath ListProg CertStep ListProg.Run
set_option maxHeartbeats 3000000

theorem Pf_shift (k : ℕ) : Pf (k+3) = (range k).image (fun i=>i+3) := by
  ext i
  simp only [Pf,List.mem_toFinset,before,List.mem_range',mem_image,mem_range]
  constructor
  · intro h
    exact ⟨i-3,by omega,by omega⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j,by omega,by omega⟩

theorem image_shift_inj : Function.Injective (fun S : Finset ℕ => S.image fun i => i+3) := by
  intro S T h
  change S.image (fun i=>i+3) = T.image (fun i=>i+3) at h
  ext i
  constructor
  · intro hi
    have hh := mem_image_of_mem (fun i=>i+3) hi
    rw [h] at hh
    obtain ⟨j,hj,he⟩ := mem_image.1 hh
    change j+3 = i+3 at he
    have : j=i := by omega
    simpa [this] using hj
  · intro hi
    have hh := mem_image_of_mem (fun i=>i+3) hi
    rw [← h] at hh
    obtain ⟨j,hj,he⟩ := mem_image.1 hh
    change j+3 = i+3 at he
    have : j=i := by omega
    simpa [this] using hj

theorem nFull_shift (w v : Finset ℕ→ℕ) (k : ℕ) (y : ℕ→ℕ)
    (h : ∀ S⊆range k,w S=v (S.image fun i=>i+3)) :
    nFull w (range k) (fun i=>y (i+3)) = nFull v (Pf (k+3)) y := by
  unfold nFull
  rw [Pf_shift,powerset_image,sum_image (fun _ _ _ _ he=>image_shift_inj he)]
  apply sum_congr rfl
  intro S hS
  rw [h S (mem_powerset.1 hS),prod_image (fun a _ b _ he=>by omega)]

theorem phi_eq_cR (P t N : ℕ) (ht : t≤P) : phi P t N = cR t (2*P-t) N := by
  unfold phi cR NDCS.pos
  rw [Nat.cast_sub (show t≤2*P by omega)]
  push_cast
  by_cases h : t≤2*N
  · rw [Nat.cast_sub h]
    push_cast
    have hh : (t:ℝ)≤2*(N:ℝ) := by exact_mod_cast h
    rw [max_eq_left (by linarith)]
  · have h' : 2*N≤t := by omega
    rw [Nat.sub_eq_zero_of_le h']
    simp only [Nat.cast_zero,zero_div]
    have hh : 2*(N:ℝ)≤(t:ℝ) := by exact_mod_cast h'
    rw [max_eq_right (by linarith),zero_div]

theorem listStage_fullK (q P t R : ℕ→ℕ) (qs0 T : List ℕ) (H k : ℕ)
    (hH : 2≤H) (hR : ∀ i,R i≤H)
    (hq2 : ∀ i≤k,2≤q i) (hP : ∀ i≤k,1≤P i) (ht : ∀ i≤k,t i≤P i)
    (hqa : ∀ i≤k,q i=qAt qs0 (i+3)) (hPa : ∀ i≤k,P i=PAt qs0 (i+3))
    (hta : ∀ i≤k,t i=tAt qs0 T (i+3)) (hRe : ∀ i≤k,R i=if q i=P i then 1 else H)
    (w v : Finset ℕ→ℕ) (hw : ∀ S⊆range k,w S=v (S.image fun i=>i+3)) :
    CaseInst.listStageCost q P t R w k = fullK (piTr qs0 T H) (H+1) qs0 T v (k+3) := by
  unfold CaseInst.listStageCost fullK
  have hπ : ∀ i < k, lawT (lawY q P t R) R i = piTr qs0 T H (i+3) := fun i hi =>
    lawT_eq_piTr qs0 T q P t R H i hH (hq2 i hi.le) (hP i hi.le) (ht i hi.le)
      (hqa i hi.le) (hPa i hi.le) (hta i hi.le) (hRe i hi.le)
  have he := ex_eq_EY_shift (lawY q P t R) R (piTr qs0 T H) H hR k hπ
    (fun v' => phi (P k) (t k) (listPoly w (range k) v')) (fun _=>0)
  simp only [pow_zero] at he
  rw [he]
  have hperm : (before (k+3)).Perm (revPos 3 k) := by simpa using before_perm (k+3)
  rw [EY_perm _ _ hperm (before_nodup _)]
  apply EY_congr
  intro z _
  rw [listPoly_pow,nFull_shift w v k z hw,phi_eq_cR _ _ _ (ht k le_rfl)]
  rw [hPa k le_rfl,hta k le_rfl,dAt]

theorem qsAll_pos (i : ℕ) (hi : i<2498) :
    pos (qsAll.getD i 0) = i+3 := by
  rw [qsAll_eq,GridRun.stagePrimes,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_drop,Sieve.primes2500_length]; omega),Option.getD_some,
    List.getElem_drop,Sieve.primes2500_eq_nth (2+i) (by omega)]
  unfold pos
  rw [Nat.count_nth_of_infinite Nat.infinite_setOf_prime]
  omega

end NDCS.ListInst

