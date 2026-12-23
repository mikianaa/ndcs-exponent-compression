import NDCS.ListFreeBound
import NDCS.MixedInstMix

namespace NDCS.ListInst
open Finset GridCase GridBridge CaseInst ListMath ListProg
set_option maxHeartbeats 3000000
variable {ι : Type*}

noncomputable def supportAtTag (I : Finset ι) (tag : ι→Fin 4) (n : ι→ℕ) (q : ℕ→ℕ) (K k : ℕ) (S : Finset ℕ) (u : Fin 4) : ℕ :=
  open Classical in if ∃ e, (u,e) ∈ listKeys I tag n q K k ∧ (range k).filter (fun i=>e i≠0)=S then 1 else 0
theorem supportAtTag_eq (I : Finset ι) (tag : ι → Fin 4) (n : ι → ℕ)
    (q : ℕ → ℕ) (K k : ℕ) (S : Finset ℕ) (u : Fin 4)
    (hn : ∀ l∈I,n l≠0) (hq : ∀ i<K,(q i).Prime)
    (hqinj : ∀ i<K,∀ j<K,q i=q j→i=j) (hqs : ∀ i<K,∀ j<K,i<j→q i<q j)
    (hp : ∀ l∈I,∀ p∈(n l).primeFactors,∃ i<K,q i=p)
    (hk : k<K) (hpos : ∀ i≤k,pos (q i)=i+3) (hS : S⊆range k) :
    supportAtTag I tag n q K k S u = weightAt I n tag u (k+3) (S.image fun i=>i+3) := by
  classical
  unfold supportAtTag weightAt
  congr 1
  apply propext
  constructor
  · rintro ⟨e,he,hS'⟩
    obtain ⟨l,hl,heq⟩ := mem_image.1 he
    obtain ⟨hlI,hst⟩ := mem_filter.1 hl
    have htag : tag l=u := congrArg Prod.fst heq
    have heq' : (fun i => if i<k then (n l).factorization (q i) else 0)=e := congrArg Prod.snd heq
    refine ⟨l,hlI,htag,?_⟩
    rw [support_eq_indices (n l) q K k (hn l hlI) hq hqinj (hp l hlI) hst hpos, ← hS', ← heq']
    congr 2
    apply filter_congr
    intro i hi
    simp [mem_range.1 hi]
  · rintro ⟨l,hl,htag,hsp⟩
    have hst := pos_support_implies_stage (n l) q K k S hq hqinj hqs (hp l hl) hk (hpos k le_rfl) hS hsp
    let e := fun i => if i < k then (n l).factorization (q i) else 0
    refine ⟨e,mem_image.2 ⟨l,mem_filter.2 ⟨hl,hst⟩,Prod.ext htag rfl⟩,?_⟩
    have he := support_eq_indices (n l) q K k (hn l hl) hq hqinj (hp l hl) hst hpos
    rw [hsp] at he
    have he' : ((range k).filter fun i => e i ≠ 0) = ((range k).filter fun i => (n l).factorization (q i) ≠ 0) := by
      apply filter_congr; intro i hi; simp [e,mem_range.1 hi]
    rw [he']
    ext i
    constructor
    · intro hi
      have hmem : i+3 ∈ insert (k+3) (((range k).filter fun i => (n l).factorization (q i) ≠ 0).image fun i => i+3) := mem_insert.2 (Or.inr (mem_image_of_mem (fun i=>i+3) hi))
      rw [← he] at hmem
      rcases mem_insert.1 hmem with h|h
      · have hi' := mem_range.1 (mem_filter.1 hi).1; omega
      · obtain ⟨j,hj,heq⟩ := mem_image.1 h
        have : j=i := by omega
        simpa [← this] using hj
    · intro hi
      have hmem : i+3 ∈ insert (k+3) (S.image fun i=>i+3) := mem_insert.2 (Or.inr (mem_image_of_mem (fun i=>i+3) hi))
      rw [he] at hmem
      rcases mem_insert.1 hmem with h|h
      · have hi' := mem_range.1 (hS hi); omega
      · obtain ⟨j,hj,heq⟩ := mem_image.1 h
        have : j=i := by omega
        simpa [← this] using hj


theorem supportAtTag_le (I : Finset ι) (tag : ι→Fin 4) (n : ι→ℕ) (q : ℕ→ℕ) (K k : ℕ) (S : Finset ℕ) (u : Fin 4) :
    supportAtTag I tag n q K k S u≤1 := by
  classical
  unfold supportAtTag
  split_ifs <;> omega

theorem supportWeight_tag_decompose (I : Finset ι) (tag : ι→Fin 4) (n : ι→ℕ) (q : ℕ→ℕ) (K k : ℕ) (S : Finset ℕ) :
    supportWeight (listKeys I tag n q K k) (range k) S =
      ∑ u : Fin 4,supportAtTag I tag n q K k S u := by
  classical
  rw [supportWeight,card_eq_sum_ones,sum_filter]
  rfl

noncomputable def tripledWeight (I : Finset ι) (tag : ι→Fin 4) (n : ι→ℕ) (q : ℕ→ℕ) (K : ℕ)
    (u : Fin 4) (k : ℕ) (S : Finset ℕ) : ℕ :=
  supportAtTag I tag n q K k S 0 + 3*supportAtTag I tag n q K k S u

theorem tripledWeight_le (I : Finset ι) (tag : ι→Fin 4) (n : ι→ℕ) (q : ℕ→ℕ) (K : ℕ)
    (u : Fin 4) (k : ℕ) (S : Finset ℕ) : tripledWeight I tag n q K u k S≤4 := by
  unfold tripledWeight
  have := supportAtTag_le I tag n q K k S 0
  have := supportAtTag_le I tag n q K k S u
  omega

theorem listPoly_add (w w' : Finset ℕ→ℕ) (S : Finset ℕ) (v : ℕ→ℝ) :
    listPoly (fun T=>w T+w' T) S v=listPoly w S v+listPoly w' S v := by
  unfold listPoly
  push_cast
  simp_rw [add_mul,Finset.sum_add_distrib]

theorem listPoly_mul (w : Finset ℕ→ℕ) (m : ℕ) (S : Finset ℕ) (v : ℕ→ℝ) :
    listPoly (fun T=>m*w T) S v=m*listPoly w S v := by
  unfold listPoly
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro T _; ring

/-- All four actual lists split pointwise by convexity into the tripled individual list costs. -/
theorem stage_tripled_avg (I : Finset ι) (tag : ι→Fin 4) (n : ι→ℕ) (q P t R : ℕ→ℕ) (K k : ℕ)
    (hP : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) (hq : ∀ i,2≤q i) :
    listStageCost q P t R (supportWeight (listKeys I tag n q K k) (range k)) k ≤
      (listStageCost q P t R (tripledWeight I tag n q K 1 k) k +
       listStageCost q P t R (tripledWeight I tag n q K 2 k) k +
       listStageCost q P t R (tripledWeight I tag n q K 3 k) k)/3 := by
  let a := fun (u : Fin 4) S => supportAtTag I tag n q K k S u
  let f := fun u : Fin 4 => fun v=>phi (P k) (t k) (listPoly (tripledWeight I tag n q K u k) (range k) v)
  have he : supportWeight (listKeys I tag n q K k) (range k) = fun S=>a 0 S+a 1 S+a 2 S+a 3 S := by
    funext S
    rw [supportWeight_tag_decompose,Fin.sum_univ_four]
  unfold listStageCost
  rw [← Ex_add,← Ex_add,Ex_div]
  apply Ex_mono_pt
  · intro i b hb
    have h := lawT_lawY_nonneg q P t R i (hP i) (ht i) (hq i) b
    simpa [lawT,show b≤R i by have := mem_range.1 hb; omega] using h
  · intro β _
    have htrip : ∀ u, tripledWeight I tag n q K u k = (fun S=>a 0 S+3*a u S) := fun _=>rfl
    rw [he,htrip 1,htrip 2,htrip 3]
    simp only [listPoly_add,listPoly_mul,Nat.cast_ofNat]
    exact MixedInst.phi_avg3 (P k) (t k) (den_pos _ _ (hP k) (ht k)) _ _ _ _

end NDCS.ListInst

