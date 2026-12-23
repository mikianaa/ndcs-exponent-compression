/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Simultaneous normalization of the two small-centre coordinates.
-/
import NDCS.InstTwoCharge

namespace NDCS
namespace InstTwo

open Finset Assembly CaseInst GridCase GridBridge Slice InstOne Inst35

variable {ι τ : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (tag : ι → τ)
variable (p r : ℕ) (A B : Finset ℕ)

open Classical in
noncomputable def twoI : Finset (ι ⊕ (ℕ ⊕ ℕ)) :=
  (I.filter fun l => keepP n b p A l ∧ keepP n b r B l).disjSum
    (((range p).filter fun j => j ∉ A).disjSum ((range r).filter fun j => j ∉ B))

def twoN : ι ⊕ (ℕ ⊕ ℕ) → ℕ := Sum.elim n (Sum.elim (fun _ => p) (fun _ => r))
def twoB : ι ⊕ (ℕ ⊕ ℕ) → ℤ := Sum.elim b (Sum.elim (fun j => (j:ℤ)) (fun j => (j:ℤ)))
def twoTag : ι ⊕ (ℕ ⊕ ℕ) → τ ⊕ (ℕ ⊕ ℕ) := Sum.elim (fun l => Sum.inl (tag l)) Sum.inr

theorem twoI_orig {l : ι} (hl : Sum.inl l ∈ twoI I n b p r A B) :
    l ∈ I ∧ keepP n b p A l ∧ keepP n b r B l := by
  classical
  exact mem_filter.mp (inl_mem_disjSum.mp hl)

theorem twoI_left {j : ℕ} (hj : Sum.inr (Sum.inl j) ∈ twoI I n b p r A B) :
    j < p ∧ j ∉ A := by
  obtain ⟨h1,h2⟩ := mem_filter.mp (inl_mem_disjSum.mp (inr_mem_disjSum.mp hj))
  exact ⟨mem_range.mp h1,h2⟩

theorem twoI_right {j : ℕ} (hj : Sum.inr (Sum.inr j) ∈ twoI I n b p r A B) :
    j < r ∧ j ∉ B := by
  obtain ⟨h1,h2⟩ := mem_filter.mp (inr_mem_disjSum.mp (inr_mem_disjSum.mp hj))
  exact ⟨mem_range.mp h1,h2⟩

theorem two_covers (hp : 0 < p) (hr : 0 < r) (hcov : CoversFam I n b) :
    CoversFam (twoI I n b p r A B) (twoN n p r) (twoB b) := by
  classical
  intro x
  obtain ⟨l,hl,hx⟩ := hcov x
  by_cases hA : keepP n b p A l
  · by_cases hB : keepP n b r B l
    · exact ⟨Sum.inl l, inl_mem_disjSum.mpr (mem_filter.mpr ⟨hl,hA,hB⟩), hx⟩
    · unfold keepP at hB
      push Not at hB
      obtain ⟨hrn,hd⟩ := hB
      refine ⟨Sum.inr (Sum.inr (digit b r l)), inr_mem_disjSum.mpr (inr_mem_disjSum.mpr
        (mem_filter.mpr ⟨mem_range.mpr (digit_lt b r hr l),hd⟩)), ?_⟩
      exact (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hrn) hx).trans (modEq_digit b r hr l)
  · unfold keepP at hA
    push Not at hA
    obtain ⟨hpn,hd⟩ := hA
    refine ⟨Sum.inr (Sum.inl (digit b p l)), inr_mem_disjSum.mpr (inl_mem_disjSum.mpr
      (mem_filter.mpr ⟨mem_range.mpr (digit_lt b p hp l),hd⟩)), ?_⟩
    exact (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hpn) hx).trans (modEq_digit b p hp l)

theorem two_stage_orig (q : ℕ → ℕ) (K : ℕ) (hp : p.Prime) (hr : r.Prime)
    (hqP : ∀ k < K, (q k).Prime) (hq : ∀ k < K, q k ≠ p ∧ q k ≠ r)
    {l : ι ⊕ (ℕ ⊕ ℕ)} (hl : l ∈ twoI I n b p r A B)
    {k : ℕ} (hs : stg q K (twoN n p r l) = some k) :
    ∃ j ∈ I, l = Sum.inl j := by
  rcases l with l | l
  · exact ⟨l,(twoI_orig I n b p r A B hl).1,rfl⟩
  · rcases l with l | l
    · obtain ⟨hk,hd⟩ := stg_spec q K hs
      exact False.elim ((hq k hk).1 ((Nat.prime_dvd_prime_iff_eq (hqP k hk) hp).1 hd))
    · obtain ⟨hk,hd⟩ := stg_spec q K hs
      exact False.elim ((hq k hk).2 ((Nat.prime_dvd_prime_iff_eq (hqP k hk) hr).1 hd))

theorem two_moduli_gt (hp : p.Prime) (hr : r.Prime) (hn : ∀ l ∈ I, 1 < n l) :
    ∀ l ∈ twoI I n b p r A B, 1 < twoN n p r l := by
  intro l hl
  rcases l with l | l
  · exact hn l (twoI_orig I n b p r A B hl).1
  · rcases l with l | l
    · exact hp.one_lt
    · exact hr.one_lt

theorem two_tag_inj (htag : ∀ l ∈ I, ∀ l' ∈ I, tag l = tag l' → n l=n l' → l=l') :
    ∀ l ∈ twoI I n b p r A B, ∀ l' ∈ twoI I n b p r A B,
      twoTag tag l = twoTag tag l' → twoN n p r l = twoN n p r l' → l=l' := by
  intro l hl l' hl' ht hn
  rcases l with l | l <;> rcases l' with l' | l'
  · exact congrArg Sum.inl (htag l (twoI_orig I n b p r A B hl).1
      l' (twoI_orig I n b p r A B hl').1 (Sum.inl.inj ht) hn)
  · cases ht
  · cases ht
  · exact congrArg Sum.inr (Sum.inr.inj ht)

theorem two_stage_exp (q e : ℕ → ℕ) (K : ℕ) (hp : p.Prime) (hr : r.Prime)
    (hq : ∀ k < K, q k ≠ p ∧ q k ≠ r)
    (he : ∀ l ∈ I, ∀ k < K, (n l).factorization (q k) ≤ e k) :
    ∀ l ∈ twoI I n b p r A B, ∀ k < K, (twoN n p r l).factorization (q k) ≤ e k := by
  intro l hl k hk
  rcases l with l | l
  · exact he l (twoI_orig I n b p r A B hl).1 k hk
  · rcases l with l | l
    · change p.factorization (q k) ≤ e k
      rw [hp.factorization,Finsupp.single_eq_of_ne (hq k hk).1]
      exact Nat.zero_le _
    · change r.factorization (q k) ≤ e k
      rw [hr.factorization,Finsupp.single_eq_of_ne (hq k hk).2]
      exact Nat.zero_le _

theorem two_prime_factors (q : ℕ → ℕ) (K : ℕ) (hp : p.Prime) (hr : r.Prime)
    (hprimes : ∀ l ∈ I, ∀ s ∈ (n l).primeFactors, s=p ∨ s=r ∨ ∃ k<K, q k=s) :
    ∀ l ∈ twoI I n b p r A B, ∀ s ∈ (twoN n p r l).primeFactors, s=p ∨ s=r ∨ ∃ k<K, q k=s := by
  intro l hl s hs
  rcases l with l | l
  · exact hprimes l (twoI_orig I n b p r A B hl).1 s hs
  · rcases l with l | l
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hs) hp).1 (Nat.dvd_of_mem_primeFactors hs))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hs) hr).1 (Nat.dvd_of_mem_primeFactors hs)))

theorem two_core_exp (hp : p.Prime) (hr : r.Prime) (hne : p≠r)
    (hsmall : ∀ l ∈ I, (n l).factorization p ≤ 1 ∧ (n l).factorization r ≤ 1) :
    ∀ l ∈ twoI I n b p r A B, ∀ i < 2, (twoN n p r l).factorization (pcTwo p r i) ≤ 1 := by
  intro l hl i hi
  rcases l with l | l
  · obtain ⟨h1,h2⟩ := hsmall l (twoI_orig I n b p r A B hl).1
    interval_cases i <;> simpa [pcTwo] using ‹(n l).factorization _ ≤ 1›
  · rcases l with l | l <;> interval_cases i <;> simp [pcTwo,twoN,hp.factorization,hr.factorization,
        Finsupp.single_eq_of_ne hne,Finsupp.single_eq_of_ne hne.symm]

theorem two_hmult [DecidableEq τ] (q : ℕ → ℕ) (K : ℕ) (hp : p.Prime) (hr : r.Prime)
    (hqP : ∀ k < K, (q k).Prime) (hq : ∀ k < K, q k ≠ p ∧ q k ≠ r)
    (mult : Finset ℕ → ℕ)
    (hmult : ∀ k < K, ∀ m : ℕ, ((I.filter fun l => stg q K (n l) = some k ∧
        n l / q k ^ (n l).factorization (q k) = m).image tag).card ≤
          if cS (pcTwo p r) 2 m = ∅ then 1 else mult (cS (pcTwo p r) 2 m)) :
    ∀ k < K, ∀ m : ℕ, (((twoI I n b p r A B).filter fun l => stg q K (twoN n p r l) = some k ∧
        twoN n p r l / q k ^ (twoN n p r l).factorization (q k) = m).image (twoTag tag)).card ≤
          if cS (pcTwo p r) 2 m = ∅ then 1 else mult (cS (pcTwo p r) 2 m) := by
  classical
  intro k hk m
  let s := (I.filter fun l => stg q K (n l) = some k ∧ n l / q k ^ (n l).factorization (q k) = m).image tag
  have hsub : (((twoI I n b p r A B).filter fun l => stg q K (twoN n p r l) = some k ∧
        twoN n p r l / q k ^ (twoN n p r l).factorization (q k) = m).image (twoTag tag)) ⊆
      s.map Function.Embedding.inl := by
    intro u hu
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
    obtain ⟨hlI,hs,hm⟩ := mem_filter.mp hl
    obtain ⟨j,hj,rfl⟩ := two_stage_orig I n b p r A B q K hp hr hqP hq hlI hs
    exact mem_map.mpr ⟨tag j, mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hs,hm⟩,rfl⟩,rfl⟩
  exact (card_le_card hsub).trans (by rw [card_map]; exact hmult k hk m)

end InstTwo
end NDCS


