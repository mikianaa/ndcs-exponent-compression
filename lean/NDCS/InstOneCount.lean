/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 5: the capped count for one small centre

Paper, Section 5: "For the parts where a cap is used, put `R = ∑ z_S`, summing only capped parts, and
`M = H 2^{J'} - R`. Start with `φ_q(M)`. If a capped part is present at this stage, add …". For one
core position (the centre `p`, part `S = {0}`, `z_S = m I_0`) the count behind this is:

> at a stage `q_k` at which no class has modulus `p q_k^b` (the capped part is *absent*), the number
> of eligible keys is at most `H ∏_{i<k} (1 + β_i) - m I_0`.

Indeed the keys without `p` are determined by their ordinary part (they all lie in the base list), at
most `∏ (1 + β_i)` of them; the keys with `p` have an ordinary part `o ≠ 1` (`o = 1` would be the
modulus `p q_k^b`) and at most `m` lists each, at most `m I_0 (∏ (1 + β_i) - 1)` of them.

This file proves this count (`count_absent`) for the family of `NDCS/CaseInstGeneric.lean` with one
core position `pc = fun _ => p`, from:

* `hcore1`: `v_p(n_l) ≤ 1`; `hprimes`: every prime factor of a modulus is `p` or a stage prime;
* `hbase`: all staged classes with `p ∤ n_l` carry one tag `t₀` (the extras are centred at `p`);
* `htags`: the staged classes with `p ∣ n_l` carry at most `m` tags (the lists of the slice).

`count_present` is the uncapped count under the same hypotheses (`CaseInst.count_of`, with the
multiplicity hypothesis derived from `hbase`, `htags`).
-/
import NDCS.CaseInstCount

namespace NDCS

namespace InstOne

open Finset CaseInst GridCase

set_option linter.unusedSectionVars false

section count

variable {ι : Type*} {τ : Type*} [DecidableEq τ]
variable (p : ℕ) (q : ℕ → ℕ) (K : ℕ) (n : ι → ℕ) (tag : ι → τ) (I : Finset ι)

/-- The core part of a number for one core position `p`. -/
theorem cS_one (m : ℕ) [Decidable (p ∣ m)] :
    cS (fun _ => p) 1 m = if p ∣ m then {0} else ∅ := by
  classical
  unfold cS
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hi, hd⟩
    have : i = 0 := by omega
    subst this; simp [hd]
  · intro h
    split_ifs at h with hd
    · simp at h; subst h; exact ⟨by omega, hd⟩
    · simp at h

/-- **The multiplicity hypothesis** of `CaseInst.count_of` for one small centre. -/
theorem hmult_one (hp : p.Prime) (mult : Finset ℕ → ℕ) (mm : ℕ) (hmm : mult {0} = mm)
    (hqcs : ∀ k < K, q k ≠ p) (hn : ∀ l ∈ I, n l ≠ 0)
    (t₀ : τ) (hbase : ∀ l ∈ I, stg q K (n l) ≠ none → ¬ p ∣ n l → tag l = t₀)
    (Tset : Finset τ) (hT : Tset.card ≤ mm) (htags : ∀ l ∈ I, stg q K (n l) ≠ none → p ∣ n l → tag l ∈ Tset) :
    ∀ k < K, ∀ m : ℕ,
      ((I.filter fun l => stg q K (n l) = some k ∧ n l / q k ^ (n l).factorization (q k) = m).image
        tag).card ≤ if cS (fun _ => p) 1 m = ∅ then 1 else mult (cS (fun _ => p) 1 m) := by
  classical
  intro k hk m
  -- `p` divides the remaining factor iff it divides the modulus
  have hdiv : ∀ l ∈ I, (p ∣ n l / q k ^ (n l).factorization (q k) ↔ p ∣ n l) := by
    intro l hl
    constructor
    · intro h; exact h.trans (Nat.ordCompl_dvd _ _)
    · intro h
      rw [hp.dvd_iff_one_le_factorization (Nat.ordCompl_pos _ (hn l hl)).ne',
        fact_ordCompl_ne _ (hqcs k hk).symm]
      exact (hp.dvd_iff_one_le_factorization (hn l hl)).1 h
  rw [cS_one]
  by_cases hpm : p ∣ m
  · rw [if_pos hpm, if_neg (by simp), hmm]
    refine le_trans (card_le_card ?_) hT
    intro t ht
    obtain ⟨l, hl, rfl⟩ := mem_image.1 ht
    obtain ⟨hlI, hst, hm⟩ := mem_filter.1 hl
    exact htags l hlI (by rw [hst]; simp) ((hdiv l hlI).1 (hm ▸ hpm))
  · rw [if_neg hpm, if_pos rfl]
    rw [card_le_one]
    intro t ht t' ht'
    obtain ⟨l, hl, rfl⟩ := mem_image.1 ht
    obtain ⟨l', hl', rfl⟩ := mem_image.1 ht'
    obtain ⟨hlI, hst, hm⟩ := mem_filter.1 hl
    obtain ⟨hlI', hst', hm'⟩ := mem_filter.1 hl'
    rw [hbase l hlI (by rw [hst]; simp) (fun h => hpm (hm ▸ (hdiv l hlI).2 h)),
      hbase l' hlI' (by rw [hst']; simp) (fun h => hpm (hm' ▸ (hdiv l' hlI').2 h))]

/-- The remaining factor of a class at stage `k`: its prime factors are `p` and earlier stage
primes, with the exponents of the modulus. -/
theorem stage_facts (hqP : ∀ k < K, (q k).Prime) (hqcs : ∀ k < K, q k ≠ p)
    (hn : ∀ l ∈ I, n l ≠ 0)
    (hprimes : ∀ l ∈ I, ∀ r ∈ (n l).primeFactors, r = p ∨ ∃ i < K, q i = r)
    {k : ℕ} (hk : k < K) {l : ι} (hl : l ∈ I) (hs : stg q K (n l) = some k) :
    n l / q k ^ (n l).factorization (q k) ≠ 0 ∧
    (∀ r ∈ (n l / q k ^ (n l).factorization (q k)).primeFactors, r = p ∨ ∃ i < k, q i = r) ∧
    (∀ r, r ≠ q k → (n l / q k ^ (n l).factorization (q k)).factorization r =
      (n l).factorization r) := by
  refine ⟨(Nat.ordCompl_pos _ (hn l hl)).ne', ?_, fun r hr => fact_ordCompl_ne _ hr⟩
  intro r hr
  have hrk : r ≠ q k := by
    intro h
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, h, Nat.factorization_ordCompl,
      Finsupp.erase_same] at hr
    exact hr rfl
  have hrn : r ∈ (n l).primeFactors := by
    rw [Nat.mem_primeFactors] at hr ⊢
    exact ⟨hr.1, hr.2.1.trans (Nat.ordCompl_dvd _ _), hn l hl⟩
  rcases hprimes l hl r hrn with h | ⟨i, hi, rfl⟩
  · exact Or.inl h
  · have hik := stg_max q K hs hi (Nat.dvd_of_mem_primeFactors hrn)
    exact Or.inr ⟨i, by
      rcases lt_or_eq_of_le hik with h | h
      · exact h
      · exact absurd (by rw [h]) hrk, rfl⟩

/-- **The capped count for one small centre.** At a stage `k` at which no class has remaining
factor exactly `p` (no modulus `p q_k^b`: the capped part is absent), the number of eligible keys
is at most `H ∏_{i<k} (1 + β_i) - m I_0` with `H = 1 + m I_0`. -/
theorem count_absent (hp : p.Prime) (hqP : ∀ k < K, (q k).Prime)
    (hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k) (hqcs : ∀ k < K, q k ≠ p)
    (hn : ∀ l ∈ I, n l ≠ 0) (hcore1 : ∀ l ∈ I, (n l).factorization p ≤ 1)
    (hprimes : ∀ l ∈ I, ∀ r ∈ (n l).primeFactors, r = p ∨ ∃ i < K, q i = r)
    (mm : ℕ) (t₀ : τ) (hbase : ∀ l ∈ I, stg q K (n l) ≠ none → ¬ p ∣ n l → tag l = t₀)
    (Tset : Finset τ) (hT : Tset.card ≤ mm) (htags : ∀ l ∈ I, stg q K (n l) ≠ none → p ∣ n l → tag l ∈ Tset)
    {k : ℕ} (hk : k < K) (βc β : ℕ → ℕ) (hβc : ∀ c, βc c ≤ 1)
    (habs : ∀ l ∈ I, stg q K (n l) = some k → n l / q k ^ (n l).factorization (q k) ≠ p) :
    ((((I.filter fun l => stg q K (n l) = some k).filter fun l =>
          (∀ i < k, (n l).factorization (q i) ≤ β i) ∧
            ∀ c ∈ cpart (fun _ => p) 1 n l, 1 ≤ βc c).image (keyOf q K tag n)).card : ℝ) ≤
      (1 + (mm : ℝ) * (βc 0 : ℝ)) * ∏ i ∈ range k, (1 + (β i : ℝ)) - (mm : ℝ) * (βc 0 : ℝ) := by
  classical
  set s := (I.filter fun l => stg q K (n l) = some k).filter fun l =>
    (∀ i < k, (n l).factorization (q i) ≤ β i) ∧ ∀ c ∈ cpart (fun _ => p) 1 n l, 1 ≤ βc c
    with hs_def
  set Pk := s.image (keyOf q K tag n)
  set O := (range k).image q
  set G := ordGrid O (Xq q k β)
  have hmem : ∀ l ∈ s, l ∈ I ∧ stg q K (n l) = some k ∧
      (∀ i < k, (n l).factorization (q i) ≤ β i) ∧ ∀ c ∈ cpart (fun _ => p) 1 n l, 1 ≤ βc c := by
    intro l hl
    obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
    obtain ⟨hl3, hl4⟩ := mem_filter.1 hl1
    exact ⟨hl3, hl4, hl2⟩
  set mr : ι → ℕ := fun l => n l / q k ^ (n l).factorization (q k)
  have hkey : ∀ l ∈ s, keyOf q K tag n l = (tag l, mr l) :=
    fun l hl => keyOf_of_stage q K tag n (hmem l hl).2.1
  have hpk : p ≠ q k := (hqcs k hk).symm
  have hmem_ne : ∀ l ∈ s, mr l ≠ 0 := fun l hl => (Nat.ordCompl_pos _ (hn l (hmem l hl).1)).ne'
  -- the ordinary part of the remaining factor lies in the grid
  have hG : ∀ l ∈ s, (mr l) / p ^ (mr l).factorization p ∈ G := by
    intro l hl
    obtain ⟨hlI, hst, hβ, -⟩ := hmem l hl
    obtain ⟨hne, hpf, hfac⟩ := stage_facts p q K n I hqP hqcs hn hprimes hk hlI hst
    have hne' : mr l ≠ 0 := hne
    refine mem_ordGrid O (Xq q k β) (Nat.ordCompl_pos _ hne').ne' ?_ ?_
    · intro r hr
      have hrp : r ≠ p := by
        intro h
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, h, Nat.factorization_ordCompl,
          Finsupp.erase_same] at hr
        exact hr rfl
      have hr' : r ∈ (mr l).primeFactors := by
        rw [Nat.mem_primeFactors] at hr ⊢
        exact ⟨hr.1, hr.2.1.trans (Nat.ordCompl_dvd _ _), hne'⟩
      rcases hpf r hr' with h | ⟨i, hi, rfl⟩
      · exact absurd h hrp
      · exact mem_image.2 ⟨i, mem_range.2 hi, rfl⟩
    · intro r
      rw [Nat.factorization_ordCompl]
      by_cases hrp : r = p
      · rw [hrp, Finsupp.erase_same]; exact Nat.zero_le _
      rw [Finsupp.erase_ne hrp]
      by_cases hr : r ∈ (mr l).primeFactors
      · rcases hpf r hr with h | ⟨i, hi, rfl⟩
        · exact absurd h hrp
        · rw [Xq_eq hqinj hk.le β hi]
          have hik : q i ≠ q k := fun h => by have := hqinj i (by omega) k hk h; omega
          show (mr l).factorization (q i) ≤ β i
          rw [hfac (q i) hik]
          exact hβ i hi
      · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hr
        rw [hr]; exact Nat.zero_le _
  -- `p` divides the remaining factor iff it divides the modulus
  have hdiv : ∀ l ∈ s, (p ∣ mr l ↔ p ∣ n l) := by
    intro l hl
    obtain ⟨hlI, -, -, -⟩ := hmem l hl
    show p ∣ n l / q k ^ (n l).factorization (q k) ↔ p ∣ n l
    rw [hp.dvd_iff_one_le_factorization (Nat.ordCompl_pos _ (hn l hlI)).ne',
      fact_ordCompl_ne _ hpk, hp.dvd_iff_one_le_factorization (hn l hlI)]
  have hfp : ∀ l ∈ s, (mr l).factorization p = (n l).factorization p := by
    intro l hl; exact fact_ordCompl_ne _ hpk
  -- split the keys
  set P0 := Pk.filter fun x => ¬ p ∣ x.2
  set P1 := Pk.filter fun x => p ∣ x.2
  have hsplit : Pk.card = P1.card + P0.card := (card_filter_add_card_filter_not _).symm
  have hP0 : P0.card ≤ G.card := by
    refine card_le_card_of_injOn (fun x => x.2 / p ^ x.2.factorization p) ?_ ?_
    · intro x hx
      obtain ⟨hxP, -⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hxP
      rw [hkey l hl]
      exact mem_coe.2 (hG l hl)
    · intro x hx y hy hxy
      obtain ⟨hxP, hxp⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨hyP, hyp⟩ := mem_filter.1 (mem_coe.1 hy)
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hxP
      obtain ⟨l', hl', rfl⟩ := mem_image.1 hyP
      rw [hkey l hl] at hxp hxy ⊢
      rw [hkey l' hl'] at hyp hxy ⊢
      simp only at hxp hyp hxy
      have h0 : (mr l).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hxp
      have h0' : (mr l').factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hyp
      have he : mr l = mr l' := eq_of_ordCompl hxy (by rw [h0, h0'])
      rw [hbase l (hmem l hl).1 (by rw [(hmem l hl).2.1]; simp) (fun h => hxp ((hdiv l hl).2 h)),
        hbase l' (hmem l' hl').1 (by rw [(hmem l' hl').2.1]; simp) (fun h => hyp ((hdiv l' hl').2 h)),
        he]
  have hP1 : P1.card ≤ mm * βc 0 * (G.card - 1) := by
    rcases P1.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
    · rw [h, card_empty]; exact Nat.zero_le _
    have hb : βc 0 = 1 := by
      obtain ⟨hxP, hxp⟩ := mem_filter.1 hx0
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hxP
      rw [hkey l hl] at hxp
      have h0 : 0 ∈ cpart (fun _ => p) 1 n l := by
        unfold cpart; exact mem_filter.2 ⟨mem_range.2 (by omega), (hdiv l hl).1 hxp⟩
      have := (hmem l hl).2.2.2 0 h0
      have := hβc 0
      omega
    rw [hb, mul_one]
    calc P1.card ≤ (Tset ×ˢ G.erase 1).card := by
          refine card_le_card_of_injOn (fun x => (x.1, x.2 / p ^ x.2.factorization p)) ?_ ?_
          · intro x hx
            obtain ⟨hxP, hxp⟩ := mem_filter.1 (mem_coe.1 hx)
            obtain ⟨l, hl, rfl⟩ := mem_image.1 hxP
            rw [hkey l hl] at hxp ⊢
            simp only at hxp
            refine mem_coe.2 (mem_product.2 ⟨htags l (hmem l hl).1 (by rw [(hmem l hl).2.1]; simp) ((hdiv l hl).1 hxp),
              mem_erase.2 ⟨?_, hG l hl⟩⟩)
            intro h1
            simp only at h1
            apply habs l (hmem l hl).1 (hmem l hl).2.1
            have hv : (mr l).factorization p = 1 := by
              have := hcore1 l (hmem l hl).1
              rw [← hfp l hl] at this
              have := (hp.dvd_iff_one_le_factorization (hmem_ne l hl)).1 hxp
              omega
            rw [hv] at h1
            have := Nat.ordProj_mul_ordCompl_eq_self (mr l) p
            rw [hv, h1, pow_one, mul_one] at this
            exact this.symm
          · intro x hx y hy hxy
            obtain ⟨hxP, hxp⟩ := mem_filter.1 (mem_coe.1 hx)
            obtain ⟨hyP, hyp⟩ := mem_filter.1 (mem_coe.1 hy)
            obtain ⟨l, hl, rfl⟩ := mem_image.1 hxP
            obtain ⟨l', hl', rfl⟩ := mem_image.1 hyP
            rw [hkey l hl] at hxp hxy ⊢
            rw [hkey l' hl'] at hyp hxy ⊢
            simp only [Prod.mk.injEq] at hxp hyp hxy
            have h1 : (mr l).factorization p = 1 := by
              have := hcore1 l (hmem l hl).1
              rw [← hfp l hl] at this
              have := (hp.dvd_iff_one_le_factorization (hmem_ne l hl)).1 hxp
              omega
            have h1' : (mr l').factorization p = 1 := by
              have := hcore1 l' (hmem l' hl').1
              rw [← hfp l' hl'] at this
              have := (hp.dvd_iff_one_le_factorization (hmem_ne l' hl')).1 hyp
              omega
            rw [hxy.1, eq_of_ordCompl hxy.2 (by rw [h1, h1'])]
      _ = Tset.card * (G.card - 1) := by
          rw [card_product, card_erase_of_mem]
          exact mem_ordGrid O (Xq q k β) one_ne_zero (by simp) (by simp)
      _ ≤ mm * (G.card - 1) := Nat.mul_le_mul_right _ hT
  -- the grid
  have hG1 : 1 ≤ G.card := Finset.card_pos.2 ⟨1, mem_ordGrid O (Xq q k β) one_ne_zero (by simp) (by simp)⟩
  have hGle : G.card ≤ ∏ i ∈ range k, (1 + β i) := by
    refine (card_ordGrid_le O (Xq q k β)).trans (le_of_eq ?_)
    rw [prod_image fun i hi j hj h => hqinj i (by simp at hi; omega) j (by simp at hj; omega) h]
    exact prod_congr rfl fun i hi => by rw [Xq_eq hqinj hk.le β (mem_range.1 hi)]
  have hb1 := hβc 0
  have hcard : (Pk.card : ℝ) ≤ (G.card : ℝ) + mm * βc 0 * ((G.card : ℝ) - 1) := by
    have h := hsplit ▸ Nat.add_le_add hP1 hP0
    have h' : ((Pk.card : ℕ) : ℝ) ≤ ((mm * βc 0 * (G.card - 1) + G.card : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hG1] at h'
    push_cast at h'
    linarith
  have hGr : (G.card : ℝ) ≤ ∏ i ∈ range k, (1 + (β i : ℝ)) := by
    have : ((G.card : ℕ) : ℝ) ≤ ((∏ i ∈ range k, (1 + β i) : ℕ) : ℝ) := by exact_mod_cast hGle
    push_cast at this
    exact this
  have hm0 : (0 : ℝ) ≤ (mm : ℝ) * (βc 0 : ℝ) := by positivity
  nlinarith

end count

end InstOne

end NDCS
