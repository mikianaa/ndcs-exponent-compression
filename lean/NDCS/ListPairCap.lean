import NDCS.ListWeightActual
import NDCS.InstOneSlice

namespace NDCS.ListInst
open Finset Assembly GridCase
set_option maxHeartbeats 3000000

theorem pair_form_of_support (n p q : ℕ) (hn : n≠0) (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hS : n.primeFactors = {p,q}) (h1 : n.factorization p ≤ 1) :
    1 ≤ n.factorization q ∧ n = p * q ^ n.factorization q := by
  have hp' : p ∈ n.primeFactors := by simp [hS]
  have hq' : q ∈ n.primeFactors := by simp [hS]
  have hexp : n.factorization p = 1 := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hp'; omega
  have hqpos : 1≤n.factorization q := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hq'; omega
  refine ⟨hqpos,?_⟩
  apply Nat.eq_of_factorization_eq hn (Nat.mul_ne_zero hp.ne_zero (pow_ne_zero _ hq.ne_zero))
  intro r
  rw [Nat.factorization_mul hp.ne_zero (pow_ne_zero _ hq.ne_zero), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, hp.factorization,hq.factorization,Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases hr : r=p
  · subst r; simp [hpq.symm,hexp]
  · by_cases hr' : r=q
    · subst r; simp [hpq]
    · have hz : n.factorization r=0 := by
        by_contra h
        have hh : r∈n.primeFactors := by rwa [← Nat.support_factorization,Finsupp.mem_support_iff]
        simp [hS,hr,hr'] at hh
      simp [hr,hr',hz,Ne.symm hr,Ne.symm hr']

variable {ι : Type*} [DecidableEq ι]
open Classical in
noncomputable def allPairPrimes (I : Finset ι) (n : ι → ℕ) (p : ℕ) : Finset ℕ :=
  ((I.filter fun l => ∃ q a, q.Prime ∧ q≠p ∧ 1≤a ∧ n l=p*q^a).image (InstOne.pairOut n p))

theorem allPairPrimes_card (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (p : ℕ)
    (hp : p.Prime) (hND : IsNDFam I n b) (hsing : ∃ j∈I,n j=p) :
    (allPairPrimes I n p).card ≤ p-1 := by
  classical
  let W := I.filter fun l => ∃ q a, q.Prime ∧ q≠p ∧ 1≤a ∧ n l=p*q^a
  let out := InstOne.pairOut n p
  let e := fun l => (n l / p).factorization (out l)
  have hform : ∀ l∈W, (out l).Prime ∧ 1≤e l ∧ n l=p*out l^e l := by
    intro l hl
    obtain ⟨_,q,a,hq,hqp,ha,hn⟩ := mem_filter.1 hl
    have heq := InstOne.pairOut_eq n p hp.pos l q a hq ha hn
    change (out l).Prime ∧ 1 ≤ (n l/p).factorization (out l) ∧ n l=p*out l^((n l/p).factorization (out l))
    rw [show out l=q from heq,hn,Nat.mul_div_cancel_left _ hp.pos,Nat.factorization_pow_self hq]
    exact ⟨hq,ha,rfl⟩
  have hc := cap_card_digits I n b hND {p} (by simp [hp]) (singleton_nonempty _)
    W (filter_subset _ _) out e (fun l hl => (hform l hl).1) (fun l hl => (hform l hl).2.1)
    (fun l hl => by simpa using (hform l hl).2.2)
  rw [prod_singleton] at hc
  obtain ⟨j,hj,hjp⟩ := hsing
  have hmem : b j % (p : ℤ) ∈ usedDigits I n b p := mem_image.2 ⟨j,mem_filter.2 ⟨hj,hjp⟩,rfl⟩
  have hcard := Finset.card_pos.2 ⟨_,hmem⟩
  change (W.image out).card ≤ p-1
  exact hc.trans (by omega)

theorem pair_weight_zero (I : Finset ι) (n : ι → ℕ) (tag : ι→Fin 4) (u : Fin 4)
    (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : pos p < k)
    (hn : ∀ l∈I,n l≠0) (h1 : ∀ l∈I,(n l).factorization p ≤ 1)
    (habs : k ∉ (allPairPrimes I n p).image pos) :
    weightAt I n tag u k {pos p}=0 := by
  classical
  unfold weightAt
  apply if_neg
  rintro ⟨l,hl,_,hS⟩
  have hpk : pos p ∈ (n l).primeFactors.image pos := by rw [hS]; simp
  have hqk : k ∈ (n l).primeFactors.image pos := by rw [hS]; simp
  obtain ⟨p',hp',hep⟩ := mem_image.1 hpk
  obtain ⟨q,hq',heq⟩ := mem_image.1 hqk
  have hq := (Nat.mem_primeFactors.1 hq').1
  have hpp : p'=p := pos_injOn (Nat.mem_primeFactors.1 hp').1 hp hep
  subst p'
  have hpq : p≠q := by intro hh; rw [← hh] at heq; omega
  have hs : (n l).primeFactors={p,q} := by
    ext r
    constructor
    · intro hr
      have hh := mem_image_of_mem pos hr
      rw [hS,mem_insert,mem_singleton] at hh
      rcases hh with h|h
      · exact mem_insert_of_mem (mem_singleton.2 (pos_injOn (Nat.mem_primeFactors.1 hr).1 hq (h.trans heq.symm)))
      · exact mem_insert.2 (Or.inl (pos_injOn (Nat.mem_primeFactors.1 hr).1 hp h))
    · intro hr
      rcases mem_insert.1 hr with rfl | hr
      · exact hp'
      · rw [mem_singleton.1 hr]; exact hq'
  obtain ⟨ha,hform⟩ := pair_form_of_support (n l) p q (hn l hl) hp hq hpq hs (h1 l hl)
  have hqmem : q ∈ allPairPrimes I n p := mem_image.2 ⟨l,
    mem_filter.2 ⟨hl,q,(n l).factorization q,hq,hpq.symm,ha,hform⟩,
    InstOne.pairOut_eq n p hp.pos l q _ hq ha hform⟩
  exact habs (mem_image.2 ⟨q,hqmem,heq⟩)

end NDCS.ListInst

