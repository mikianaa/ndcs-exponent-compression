import NDCS.ListHybridActual
import NDCS.MixedLemmas

namespace NDCS.ListInst
open Finset GridCase GridBridge CaseInst Slice
set_option maxHeartbeats 3000000
variable {ι : Type*}

theorem hybLaw_nonneg (q e P t R : ℕ→ℕ) (keep : ℕ→Bool)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) (i y : ℕ) :
    0≤hybLaw q e R (Slice.aq q (deltaS P t)) keep i y := by
  have ha := aq_bound q P t i (hq i) (hp i) (ht i)
  unfold hybLaw
  split_ifs
  · simp only [lawX]
    have hh := tailU_antitone _ ha.1 ha.2 (q i) (e i) (by have := hq i; omega)
    linarith [hh (Nat.le_succ y)]
  · apply piY_nonneg _ _ ha.1 ha.2 (by positivity)
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq i)

theorem stage_tripled_avg_hybrid (I : Finset ι) (tag : ι→Fin 4) (n : ι→ℕ)
    (q e P t R : ℕ→ℕ) (keep : ℕ→Bool) (K k : ℕ)
    (hP : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) (hq : ∀ i,2≤q i) :
    hybridStageCost q e P t R keep (supportWeight (listKeys I tag n q K k) (range k)) k ≤
      (hybridStageCost q e P t R keep (tripledWeight I tag n q K 1 k) k +
       hybridStageCost q e P t R keep (tripledWeight I tag n q K 2 k) k +
       hybridStageCost q e P t R keep (tripledWeight I tag n q K 3 k) k)/3 := by
  let a := fun (u : Fin 4) S => supportAtTag I tag n q K k S u
  have he : supportWeight (listKeys I tag n q K k) (range k) = fun S=>a 0 S+a 1 S+a 2 S+a 3 S := by
    funext S; rw [supportWeight_tag_decompose,Fin.sum_univ_four]
  unfold hybridStageCost
  rw [← Ex_add,← Ex_add,Ex_div]
  apply Ex_mono_pt
  · intro i b _
    exact hybLaw_nonneg q e P t R keep hq hP ht i b
  · intro β _
    have htrip : ∀ u, tripledWeight I tag n q K u k = (fun S=>a 0 S+3*a u S) := fun _=>rfl
    rw [he,htrip 1,htrip 2,htrip 3]
    simp only [listPoly_add,listPoly_mul,Nat.cast_ofNat]
    exact MixedInst.phi_avg3 (P k) (t k) (den_pos _ _ (hP k) (ht k)) _ _ _ _

theorem centred_tag_support (I : Finset ι) (tag : ι→Fin 4) (n : ι→ℕ) (q : ℕ→ℕ)
    (K c k : ℕ) (u : Fin 4) (S : Finset ℕ)
    (hc : c<K) (hqp : (q c).Prime) (hn : ∀ l∈I,n l≠0)
    (hcen : ∀ l∈I,tag l=u→q c ∣ n l)
    (hw : supportAtTag I tag n q K k S u ≠ 0) :
    c≤k ∧ (c<k→c∈S) := by
  classical
  unfold supportAtTag at hw
  split_ifs at hw with h
  · obtain ⟨e,he,hS⟩ := h
    obtain ⟨l,hl,heq⟩ := mem_image.1 he
    obtain ⟨hlI,hst⟩ := mem_filter.1 hl
    have htag : tag l=u := congrArg Prod.fst heq
    have hf : (fun i=>if i<k then (n l).factorization (q i) else 0)=e := congrArg Prod.snd heq
    have hdiv := hcen l hlI htag
    have hle := stg_max q K hst hc hdiv
    refine ⟨hle,fun hlt=>?_⟩
    rw [← hS]
    refine mem_filter.2 ⟨mem_range.2 hlt,?_⟩
    rw [← hf]
    dsimp only
    rw [if_pos hlt]
    have hpos := (hqp.dvd_iff_one_le_factorization (hn l hlI)).1 hdiv
    omega
  · contradiction

noncomputable def centreEnv (c k : ℕ) (v : ℕ→ℝ) : ℝ :=
  if k<c then ∏ i∈range k,v i else if k=c then 4*∏ i∈range k,v i
  else (1+4*(v c-1))*∏ i∈(range k).erase c,v i

theorem listPoly_le_weight (w w' : Finset ℕ→ℕ) (k : ℕ) (v : ℕ→ℝ)
    (hw : ∀ S⊆range k,w S≤w' S) (hv : ∀ i<k,1≤v i) :
    listPoly w (range k) v ≤ listPoly w' (range k) v := by
  unfold listPoly
  apply sum_le_sum
  intro S hS
  have hs := mem_powerset.1 hS
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw S hs)
    (prod_nonneg fun i hi=>sub_nonneg.2 (hv i (mem_range.1 (hs hi))))

theorem listPoly_one (k : ℕ) (v : ℕ→ℝ) :
    listPoly (fun _=>1) (range k) v = ∏ i∈range k,v i := by
  unfold listPoly
  simp only [Nat.cast_one,one_mul]
  rw [← prod_one_add]
  apply prod_congr rfl
  intro i _; ring

theorem listPoly_contains (c k : ℕ) (v : ℕ→ℝ) (hc : c<k) :
    listPoly (fun S=>if c∈S then 1 else 0) (range k) v =
      (v c-1)*∏ i∈(range k).erase c,v i := by
  classical
  unfold listPoly
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul]
  rw [← sum_filter]
  have h : ((range k).powerset.filter fun S=>c∈S) =
      (((range k).erase c).powerset.image (insert c)) := by
    ext S
    constructor
    · intro hS
      obtain ⟨hS,hcS⟩ := mem_filter.1 hS
      refine mem_image.2 ⟨S.erase c,mem_powerset.2 (erase_subset_erase c (mem_powerset.1 hS)),insert_erase hcS⟩
    · rintro hS
      obtain ⟨T,hT,rfl⟩ := mem_image.1 hS
      exact mem_filter.2 ⟨mem_powerset.2 (insert_subset (mem_range.2 hc) ((mem_powerset.1 hT).trans (erase_subset _ _))),mem_insert_self _ _⟩
  rw [h,sum_image (fun A hA B hB he=>by
    have hAn : c∉A := fun hcA=>(notMem_erase c (range k)) ((mem_powerset.1 hA) hcA)
    have hBn : c∉B := fun hcB=>(notMem_erase c (range k)) ((mem_powerset.1 hB) hcB)
    have hh := congrArg (erase · c) he
    simpa [hAn,hBn] using hh)]
  have hh : ∑ S∈((range k).erase c).powerset,∏ i∈S,(v i-1) = ∏ i∈(range k).erase c,v i := by
    rw [← prod_one_add]
    apply prod_congr rfl
    intro i _; ring
  rw [← hh,mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [prod_insert (fun hcT=>(notMem_erase c (range k)) ((mem_powerset.1 hT) hcT))]

theorem tripledPoly_le_centre (I : Finset ι) (tag : ι→Fin 4) (n : ι→ℕ) (q : ℕ→ℕ)
    (K c k : ℕ) (u : Fin 4) (hc : c<K) (hqp : (q c).Prime)
    (hn : ∀ l∈I,n l≠0) (hcen : ∀ l∈I,tag l=u→q c∣n l)
    (v : ℕ→ℝ) (hv : ∀ i<k,1≤v i) :
    listPoly (tripledWeight I tag n q K u k) (range k) v ≤ centreEnv c k v := by
  unfold centreEnv
  by_cases hlt : k<c
  · rw [if_pos hlt,← listPoly_one]
    apply listPoly_le_weight _ _ _ _ (fun S hs=>?_) hv
    unfold tripledWeight
    have hz : supportAtTag I tag n q K k S u=0 := by
      by_contra hh
      have := (centred_tag_support I tag n q K c k u S hc hqp hn hcen hh).1
      omega
    rw [hz,mul_zero,add_zero]
    exact supportAtTag_le _ _ _ _ _ _ _ _
  · rw [if_neg hlt]
    by_cases heq : k=c
    · rw [if_pos heq]
      exact listPoly_le_four _ _ _ (fun S _=>tripledWeight_le _ _ _ _ _ _ _ _) hv
    · rw [if_neg heq]
      have hc' : c<k := by omega
      have hb := listPoly_le_weight (tripledWeight I tag n q K u k) (fun S=>1+3*(if c∈S then 1 else 0)) k v
        (fun S hs=>by
          unfold tripledWeight
          have h0 := supportAtTag_le I tag n q K k S 0
          have h1 := supportAtTag_le I tag n q K k S u
          dsimp only
          by_cases hcs : c∈S
          · rw [if_pos hcs]; omega
          · rw [if_neg hcs]
            have hz : supportAtTag I tag n q K k S u=0 := by
              by_contra hh
              exact hcs ((centred_tag_support I tag n q K c k u S hc hqp hn hcen hh).2 hc')
            omega) hv
      refine hb.trans (le_of_eq ?_)
      rw [listPoly_add,listPoly_mul,listPoly_one,listPoly_contains c k v hc']
      rw [← mul_prod_erase (range k) v (mem_range.2 hc')]
      push_cast; ring

end NDCS.ListInst

