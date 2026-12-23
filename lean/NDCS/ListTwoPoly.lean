import NDCS.ListTwoStarSmall

namespace NDCS.ListInst
open Finset GridCase GridBridge CaseInst Slice
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

variable {ι : Type*}

def twoAllowed (c k : ℕ) (S : Finset ℕ) : Prop := c=k∨c∈S

noncomputable def twoWeight (c d k : ℕ) (S : Finset ℕ) : ℕ :=
  open Classical in (if twoAllowed c k S then 2 else 1)*(if twoAllowed d k S then 2 else 1)

theorem supportWeight_two_le (I : Finset ι) (tag : ι→Fin 4) (n : ι→ℕ) (q : ℕ→ℕ)
    (K c d k : ℕ) (S : Finset ℕ) (hc : c<K) (hd : d<K) (hqc : (q c).Prime)
    (hqd : (q d).Prime) (hn : ∀ l∈I,n l≠0)
    (hA : ∀ l∈I,tag l=1→q c∣n l) (hB : ∀ l∈I,tag l=2→q d∣n l)
    (hC : ∀ l∈I,tag l=3→q c∣n l∧q d∣n l) :
    supportWeight (listKeys I tag n q K k) (range k) S≤twoWeight c d k S := by
  classical
  have h0 := supportAtTag_le I tag n q K k S 0
  have h1 := supportAtTag_le I tag n q K k S 1
  have h2 := supportAtTag_le I tag n q K k S 2
  have h3 := supportAtTag_le I tag n q K k S 3
  have ha : supportAtTag I tag n q K k S 1≠0→twoAllowed c k S := by
    intro hh
    obtain ⟨h,h'⟩ := centred_tag_support I tag n q K c k 1 S hc hqc hn hA hh
    exact (eq_or_lt_of_le h).elim Or.inl (fun hlt=>Or.inr (h' hlt))
  have hb : supportAtTag I tag n q K k S 2≠0→twoAllowed d k S := by
    intro hh
    obtain ⟨h,h'⟩ := centred_tag_support I tag n q K d k 2 S hd hqd hn hB hh
    exact (eq_or_lt_of_le h).elim Or.inl (fun hlt=>Or.inr (h' hlt))
  have hcc : supportAtTag I tag n q K k S 3≠0→twoAllowed c k S ∧ twoAllowed d k S := by
    intro hh
    obtain ⟨h,h'⟩ := centred_tag_support I tag n q K c k 3 S hc hqc hn (fun l hl he=>(hC l hl he).1) hh
    obtain ⟨g,g'⟩ := centred_tag_support I tag n q K d k 3 S hd hqd hn (fun l hl he=>(hC l hl he).2) hh
    exact ⟨(eq_or_lt_of_le h).elim Or.inl (fun hlt=>Or.inr (h' hlt)),
      (eq_or_lt_of_le g).elim Or.inl (fun hlt=>Or.inr (g' hlt))⟩
  rw [supportWeight_tag_decompose,Fin.sum_univ_four]
  unfold twoWeight
  by_cases hcs : twoAllowed c k S <;> by_cases hds : twoAllowed d k S
  · simp [hcs,hds]; omega
  · have hz2 : supportAtTag I tag n q K k S 2=0 := by by_contra h; exact hds (hb h)
    have hz3 : supportAtTag I tag n q K k S 3=0 := by by_contra h; exact hds (hcc h).2
    simp [hcs,hds,hz2,hz3]; omega
  · have hz1 : supportAtTag I tag n q K k S 1=0 := by by_contra h; exact hcs (ha h)
    have hz3 : supportAtTag I tag n q K k S 3=0 := by by_contra h; exact hcs (hcc h).1
    simp [hcs,hds,hz1,hz3]; omega
  · have hz1 : supportAtTag I tag n q K k S 1=0 := by by_contra h; exact hcs (ha h)
    have hz2 : supportAtTag I tag n q K k S 2=0 := by by_contra h; exact hds (hb h)
    have hz3 : supportAtTag I tag n q K k S 3=0 := by by_contra h; exact hcs (hcc h).1
    simp [hcs,hds,hz1,hz2,hz3]; omega

theorem prod_indicator_two (S : Finset ℕ) (c : ℕ) :
    ∏ i∈S,(if i=c then (2:ℕ) else 1)=if c∈S then 2 else 1 := by
  classical
  by_cases hc : c∈S
  · rw [← mul_prod_erase S (fun i=>if i=c then (2:ℕ) else 1) hc,if_pos rfl,if_pos hc]
    rw [prod_eq_one fun i hi=>if_neg (ne_of_mem_erase hi)]
    simp
  · rw [if_neg hc]
    exact prod_eq_one fun i hi=>if_neg (show i≠c from fun he=>hc (he ▸ hi))

theorem twoWeight_prod (c d k : ℕ) (S : Finset ℕ) (hS : S⊆range k) (hcd : c≠d) :
    twoWeight c d k S =
      ((if c=k then 2 else 1)*(if d=k then 2 else 1))*
        ∏ i∈S,(if i=c∨i=d then 2 else 1) := by
  classical
  have he : ∀ i,(if i=c∨i=d then (2:ℕ) else 1)=(if i=c then 2 else 1)*(if i=d then 2 else 1) := by
    intro i; by_cases h1 : i=c <;> by_cases h2 : i=d <;> simp_all
  simp_rw [he,prod_mul_distrib,prod_indicator_two]
  have hh : ∀ a,(if twoAllowed a k S then (2:ℕ) else 1)=(if a=k then 2 else 1)*(if a∈S then 2 else 1) := by
    intro a
    by_cases hak : a=k
    · subst a
      have hn : k∉S := fun hn=>by have := mem_range.1 (hS hn); omega
      simp [twoAllowed,hn]
    · simp [twoAllowed,hak]
  unfold twoWeight
  rw [hh,hh]
  ring

noncomputable def twoEnv (c d k : ℕ) (v : ℕ→ℝ) : ℝ :=
  (if c=k then 2 else 1)*(if d=k then 2 else 1)*
    ∏ i∈range k,(if i=c∨i=d then 1+2*(v i-1) else v i)

theorem twoPoly_eq (c d k : ℕ) (v : ℕ→ℝ) (hcd : c≠d) :
    listPoly (twoWeight c d k) (range k) v=twoEnv c d k v := by
  classical
  let A : ℝ := (if c=k then 2 else 1)*(if d=k then 2 else 1)
  let f := fun i=>((if i=c∨i=d then 2 else 1):ℝ)*(v i-1)
  have he : listPoly (twoWeight c d k) (range k) v =
      ∑ S∈(range k).powerset,A*∏ i∈S,f i := by
    unfold listPoly
    apply sum_congr rfl
    intro S hS
    rw [twoWeight_prod c d k S (mem_powerset.1 hS) hcd]
    push_cast
    unfold A f
    rw [prod_mul_distrib]
    ring
  rw [he,← mul_sum,← prod_one_add]
  unfold twoEnv A f
  congr 1
  apply prod_congr rfl
  intro i hi
  split_ifs <;> ring

end NDCS.ListInst

