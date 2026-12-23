import NDCS.ListLawBridge
import NDCS.ListInstPrime
import NDCS.ListInstLists

namespace NDCS.ListInst
open Finset GridCase CaseInst ListMath ListProg
set_option maxHeartbeats 3000000
variable {ι : Type*}

/-- Presence of an actual support, separately for each of the four lists. -/
noncomputable def weightAt (I : Finset ι) (n : ι → ℕ) (tag : ι → Fin 4) (u : Fin 4)
    (k : ℕ) (S : Finset ℕ) : ℕ := open Classical in
  if ∃ l ∈ I, tag l = u ∧ (n l).primeFactors.image pos = insert k S then 1 else 0

theorem weightAt_le (I : Finset ι) (n : ι → ℕ) (tag : ι → Fin 4) (u : Fin 4)
    (k : ℕ) (S : Finset ℕ) : weightAt I n tag u k S ≤ 1 := by
  classical
  unfold weightAt
  split_ifs <;> omega

open Classical in
theorem weightAt_extra (I : Finset ι) (n : ι → ℕ) (tag : ι → Fin 4) (u : Fin 4)
    (r : Rule ℕ) (h : ∀ l∈I,tag l=u → r.Permits (n l).primeFactors) (k : ℕ) (S : Finset ℕ) :
    weightAt I n tag u k S ≤ if (ruleMap pos r).Permits (insert k S) then 1 else 0 := by
  classical
  unfold weightAt
  by_cases he : ∃ l ∈ I, tag l = u ∧ (n l).primeFactors.image pos = insert k S
  · obtain ⟨l,hl,ht,hs⟩ := he
    have hinj : Set.InjOn pos (n l).primeFactors := by
      intro x hx y hy he
      exact pos_injOn (Nat.mem_primeFactors.1 (mem_coe.1 hx)).1 (Nat.mem_primeFactors.1 (mem_coe.1 hy)).1 he
    have hp := hs ▸ permits_ruleMap pos r _ hinj (h l hl ht)
    rw [if_pos ⟨l,hl,ht,hs⟩,if_pos hp]
  · rw [if_neg he]; split_ifs <;> omega

theorem support_eq_indices (n : ℕ) (q : ℕ → ℕ) (K k : ℕ)
    (hn : n ≠ 0) (hq : ∀ i<K,(q i).Prime) (hqinj : ∀ i<K,∀ j<K,q i=q j→i=j)
    (hp : ∀ p∈n.primeFactors,∃ i<K,q i=p)
    (hs : stg q K n=some k) (hpos : ∀ i ≤ k, pos (q i) = i+3) :
    n.primeFactors.image pos =
      insert (k+3) (((range k).filter fun i => (n.factorization (q i)) ≠ 0).image fun i => i+3) := by
  classical
  have hk := (stg_spec q K hs).1
  ext j
  constructor
  · intro hj
    obtain ⟨p,hp',rfl⟩ := mem_image.1 hj
    obtain ⟨i,hi,rfl⟩ := hp p hp'
    have hle := stg_max q K hs hi (Nat.dvd_of_mem_primeFactors hp')
    rw [hpos i hle]
    rcases hle.lt_or_eq with hi' | rfl
    · exact mem_insert_of_mem (mem_image.2 ⟨i,mem_filter.2 ⟨mem_range.2 hi',by
        rwa [← Nat.support_factorization,Finsupp.mem_support_iff] at hp'⟩,rfl⟩)
    · exact mem_insert_self _ _
  · intro hj
    rcases mem_insert.1 hj with rfl | hj
    · exact mem_image.2 ⟨q k, Nat.mem_primeFactors.2 ⟨hq k hk,(stg_spec q K hs).2,hn⟩,hpos k le_rfl⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.1 hj
      obtain ⟨hi,hv⟩ := mem_filter.1 hi
      have hi' := mem_range.1 hi
      refine mem_image.2 ⟨q i,?_,hpos i hi'.le⟩
      rwa [← Nat.support_factorization,Finsupp.mem_support_iff]

theorem pos_support_implies_stage (n : ℕ) (q : ℕ → ℕ) (K k : ℕ) (S : Finset ℕ)
    (hq : ∀ i<K,(q i).Prime) (hqinj : ∀ i<K,∀ j<K,q i=q j→i=j)
    (hqs : ∀ i<K,∀ j<K,i<j → q i<q j)
    (hp : ∀ p∈n.primeFactors,∃ i<K,q i=p)
    (hk : k<K) (hpos : pos (q k)=k+3)
    (hS : S ⊆ range k)
    (he : n.primeFactors.image pos = insert (k+3) (S.image fun i => i+3)) :
    stg q K n=some k := by
  classical
  have hpk : q k ∈ n.primeFactors := by
    have hh : pos (q k) ∈ n.primeFactors.image pos := by rw [he,hpos]; exact mem_insert_self _ _
    obtain ⟨p,hp',hpEq⟩ := mem_image.1 hh
    have hpq := pos_injOn (Nat.mem_primeFactors.1 hp').1 (hq k hk) hpEq
    rwa [← hpq]
  have hd := Nat.dvd_of_mem_primeFactors hpk
  have hm : ∀ i<K, q i ∣ n → i ≤ k := by
    intro i hi hdiv
    by_contra h
    have hi' : k < i := by omega
    have hn : n ≠ 0 := (Nat.mem_primeFactors.1 hpk).2.2
    have hpi := Nat.mem_primeFactors.2 ⟨hq i hi,hdiv,hn⟩
    have hmem := mem_image_of_mem pos hpi
    rw [he] at hmem
    have hlt : pos (q k)<pos (q i) := pos_lt (hq k hk) (hqs k hk i hi hi')
    rcases mem_insert.1 hmem with hEq | hmem
    · omega
    · obtain ⟨j,hj,hjEq⟩ := mem_image.1 hmem
      have hjk := mem_range.1 (hS hj)
      omega
  unfold stg
  rw [if_pos ⟨k,hk,hd⟩]
  have h1 := Nat.findGreatest_spec (P := fun i => i<K ∧ q i ∣ n) hk.le ⟨hk,hd⟩
  have h2 := Nat.le_findGreatest (P := fun i => i<K ∧ q i ∣ n) hk.le ⟨hk,hd⟩
  have h3 := hm _ h1.1 h1.2
  congr 1
  omega

theorem supportWeight_eq_sum (I : Finset ι) (tag : ι → Fin 4) (n : ι → ℕ)
    (q : ℕ → ℕ) (K k : ℕ) (S : Finset ℕ)
    (hn : ∀ l∈I,n l≠0) (hq : ∀ i<K,(q i).Prime)
    (hqinj : ∀ i<K,∀ j<K,q i=q j→i=j) (hqs : ∀ i<K,∀ j<K,i<j→q i<q j)
    (hp : ∀ l∈I,∀ p∈(n l).primeFactors,∃ i<K,q i=p)
    (hk : k<K) (hpos : ∀ i≤k,pos (q i)=i+3) (hS : S⊆range k) :
    supportWeight (listKeys I tag n q K k) (range k) S =
      ∑ u : Fin 4, weightAt I n tag u (k+3) (S.image fun i=>i+3) := by
  classical
  rw [supportWeight,card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro u _
  unfold weightAt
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

end NDCS.ListInst

