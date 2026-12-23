/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 5.1: the grid bound for one small centre, from a covering family

Paper, Section 5: "For a small centre, normalize the specified number of copies of its prime modulus
by adding unused digits and deleting contained classes. This preserves ND and coverage without
increasing other multiplicities. … Avoid these prime classes at the outset. With `r_i` remaining
digits use independent core indicators of probabilities `1/r_i`." and Section 5.1 (one small centre
`p`, multiplicity `m`, remaining digits `r`, omitted ordinary position `p`, cap `c`).

This file proves the **one-centre grid bound** (`one_centre`) for an abstract covering family
`b_l (mod n_l)`, `l ∈ I`, with tags (the list of each class), a small centre `p` and a set `Rset` of
`r` digits modulo `p`:

> there are a selection `sel` with the cap counts of `GridRun` on the stages `p_3, …, p_2500` and a
> list `l₃` of primes beyond `2^25` such that every bound `B` of
> `(0 + exactCapOn (ctables [r] [m] [some c]) [p] T 1 sel (range M) (qsOf l₃) 3 δ₀) / r` for all `M`
> satisfies `1 ≤ B`.

The quantity is literally the one bounded by `GridChain.total_bound_<key>` (`totalCost` unfolds to
`exactCapOn … (stagePrimes ++ (stagesN ++ (stagesJ ++ l₃))) 3 delta0`, and `qsOf l₃` is that list).

## The normalization (`nI`, `nN`, `nB`, `nTag`)

The classes with `p ∣ n_l` whose digit `b_l mod p` lies outside `Rset` are deleted, and for every
digit `j ∉ Rset` the class `j (mod p)` is added (index `Sum.inr j`). The new family covers `ℤ`
(`norm_covers`): a point covered by a deleted class has its digit outside `Rset` and is covered by
the added class at that digit. On the core grid (digits in `Rset`) no core-only class survives
(`coreMass_norm`), so the initial charge is `0`, as in `GRIDS` (`core = 0` for `5t`, `5f`, `7f`).

## Hypotheses on the family

* `hcov`: the family covers `ℤ`; `hn1`: moduli `> 1`; `hnE`: moduli `≤ E` (for the choice of `l₃`);
* `hsmall`: exponent at most one at primes `< 17` (Theorem 4's hypothesis); `hfac5`: the prime
  factors are `≥ 5` (moduli on a ternary slice are prime to `6`); `hp`, `hp5`, `hp17`: `p` is a prime
  in `[5, 17)`;
* `hcore0`: a class of modulus `p` has its digit outside `Rset` (`Rset` avoids the copies of `p`);
* `htag`: within one list the moduli are distinct;
* `hbase`, `htags`: the classes without `p` are in one list `t₀`; those with `p` are in at most
  `m` lists (the multiplicity `m` of Section 5.1);
* `hcap`: at most `c` distinct outside primes `s` occur in moduli `p s^e` whose digit lies in `Rset`.
-/
import NDCS.InstOneStages
import NDCS.InstOneCount
import NDCS.GridBridge
import NDCS.GridChainKeys

namespace NDCS

namespace InstOne

open Finset CaseInst GridCase GridRun GridBridge Slice

set_option linter.unusedSectionVars false

/-! ## The normalized family -/

section norm

variable {ι : Type*} {τ : Type*}
variable (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (tag : ι → τ) (p : ℕ) (Rset : Finset ℕ)

/-- The digit of a class modulo `p`. -/
def digit (l : ι) : ℕ := (b l % (p : ℤ)).toNat

/-- A class is kept unless it contains `p` with a digit outside `Rset`. -/
def keepP (l : ι) : Prop := p ∣ n l → digit b p l ∈ Rset

open Classical in
/-- The normalized family: the kept classes, and the classes `j (mod p)` for the digits
`j ∉ Rset`. -/
noncomputable def nI : Finset (ι ⊕ ℕ) :=
  (I.filter (keepP n b p Rset)).disjSum ((range p).filter fun j => j ∉ Rset)

/-- The moduli of the normalized family. -/
def nN : ι ⊕ ℕ → ℕ := Sum.elim n (fun _ => p)

/-- The residues of the normalized family. -/
def nB : ι ⊕ ℕ → ℤ := Sum.elim b (fun j => (j : ℤ))

/-- The tags of the normalized family (the added classes get their own tags). -/
def nTag : ι ⊕ ℕ → τ ⊕ ℕ := Sum.elim (fun l => Sum.inl (tag l)) Sum.inr

theorem digit_lt (hp : 0 < p) (l : ι) : digit b p l < p := by
  unfold digit
  have h0 : (0 : ℤ) ≤ b l % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h1 : b l % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  omega

theorem digit_cast (hp : 0 < p) (l : ι) : ((digit b p l : ℕ) : ℤ) = b l % (p : ℤ) := by
  unfold digit
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))

theorem modEq_digit (hp : 0 < p) (l : ι) : b l ≡ ((digit b p l : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
  rw [digit_cast b p hp]
  exact (Int.mod_modEq _ _).symm

/-- Two numbers below `p` congruent modulo `p` are equal. -/
theorem eq_of_modEq_lt {x y : ℕ} (hx : x < p) (hy : y < p) (h : (x : ℤ) ≡ (y : ℤ) [ZMOD (p : ℤ)]) :
    x = y := by
  rw [Int.natCast_modEq_iff] at h
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

/-- **The normalized family covers `ℤ`.** -/
theorem norm_covers (hp : 0 < p) (hcov : CoversFam I n b) :
    CoversFam (nI I n b p Rset) (nN n p) (nB b) := by
  classical
  intro x
  obtain ⟨l, hl, hx⟩ := hcov x
  by_cases hk : keepP n b p Rset l
  · exact ⟨Sum.inl l, inl_mem_disjSum.2 (mem_filter.2 ⟨hl, hk⟩), hx⟩
  · unfold keepP at hk
    push Not at hk
    obtain ⟨hpn, hd⟩ := hk
    refine ⟨Sum.inr (digit b p l), inr_mem_disjSum.2 (mem_filter.2
      ⟨mem_range.2 (digit_lt b p hp l), hd⟩), ?_⟩
    show x ≡ ((digit b p l : ℕ) : ℤ) [ZMOD (p : ℤ)]
    have h1 : x ≡ b l [ZMOD (p : ℤ)] := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hpn) hx
    exact h1.trans (modEq_digit b p hp l)

/-- A nontrivial modulus with no ordinary stage prime and core exponent at most one
is exactly the core prime. -/
theorem eq_core_of_stage_none (q : ℕ → ℕ) (K m : ℕ) (hp : p.Prime)
    (hm : 1 < m) (hsmall : m.factorization p ≤ 1)
    (hprimes : ∀ r ∈ m.primeFactors, r = p ∨ ∃ i < K, q i = r)
    (hst : stg q K m = none) : m = p := by
  classical
  have hno : ¬ ∃ i < K, q i ∣ m := by
    intro hex
    simp [stg, hex] at hst
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (n := m) (p := p) (by omega)
    (fun {r} hr hrd => by
      rcases hprimes r (Nat.mem_primeFactors.2 ⟨hr, hrd, by omega⟩) with h | ⟨i, hi, heq⟩
      · exact h
      · exact (hno ⟨i, hi, heq ▸ hrd⟩).elim)
  have hlen : m.primeFactorsList.length ≤ 1 := by
    have hs := hsmall
    nth_rw 1 [hpow] at hs
    rwa [Nat.factorization_pow_self hp] at hs
  have hpos : 0 < m.primeFactorsList.length := by
    by_contra h
    have hz : m.primeFactorsList.length = 0 := by omega
    rw [hz, pow_zero] at hpow
    omega
  have hone : m.primeFactorsList.length = 1 := by omega
  simpa [hone] using hpow
/-- All core-only classes in the normalized family have modulus `p` and a digit outside
`Rset`; hence none covers a remaining core point. -/
theorem norm_core_only (q : ℕ → ℕ) (K : ℕ) (hp : p.Prime)
    (hn : ∀ l ∈ I, 1 < n l) (hsmall : ∀ l ∈ I, (n l).factorization p ≤ 1)
    (hprimes : ∀ l ∈ I, ∀ r ∈ (n l).primeFactors, r = p ∨ ∃ i < K, q i = r)
    (hcore0 : ∀ l ∈ I, n l = p → digit b p l ∉ Rset) :
    ∀ l ∈ nI I n b p Rset, stg q K (nN n p l) = none →
      nN n p l = p ∧ digit (nB b) p l ∉ Rset := by
  classical
  intro l hl hst
  rcases l with l | j
  · have hlI := (mem_filter.1 (inl_mem_disjSum.1 hl)).1
    change stg q K (n l) = none at hst
    have heq := eq_core_of_stage_none p q K (n l) hp (hn l hlI) (hsmall l hlI)
      (hprimes l hlI) hst
    exact ⟨heq, hcore0 l hlI heq⟩
  · obtain ⟨hj, hjR⟩ := mem_filter.1 (inr_mem_disjSum.1 hl)
    refine ⟨rfl, ?_⟩
    change ((j : ℤ) % (p : ℤ)).toNat ∉ Rset
    have hmod : (j : ℤ) % (p : ℤ) = j := Int.emod_eq_of_lt (by positivity)
      (by exact_mod_cast mem_range.1 hj)
    simpa [hmod] using hjR
/-- Normalization preserves nontrivial moduli. -/
theorem norm_moduli_gt (hp : p.Prime) (hn : ∀ l ∈ I, 1 < n l) :
    ∀ l ∈ nI I n b p Rset, 1 < nN n p l := by
  classical
  intro l hl
  rcases l with l | j
  · exact hn l (mem_filter.1 (inl_mem_disjSum.1 hl)).1
  · exact hp.one_lt

/-- Normalization preserves distinctness of moduli within each tag. Added prime classes
receive separate tags, so they do not introduce repeated moduli within a list. -/
theorem norm_tag_inj (htag : ∀ l ∈ I, ∀ l' ∈ I, tag l = tag l' → n l = n l' → l = l') :
    ∀ l ∈ nI I n b p Rset, ∀ l' ∈ nI I n b p Rset,
      nTag tag l = nTag tag l' → nN n p l = nN n p l' → l = l' := by
  classical
  intro l hl l' hl' ht hm
  rcases l with l | j <;> rcases l' with l' | j'
  · exact congrArg Sum.inl (htag l (mem_filter.1 (inl_mem_disjSum.1 hl)).1
      l' (mem_filter.1 (inl_mem_disjSum.1 hl')).1 (Sum.inl.inj ht) hm)
  · cases ht
  · cases ht
  · exact congrArg Sum.inr (Sum.inr.inj ht)

/-- New prime classes do not increase the exponent of any ordinary stage prime. -/
theorem norm_stage_exp (q e : ℕ → ℕ) (K : ℕ) (hp : p.Prime)
    (hqcs : ∀ k < K, q k ≠ p)
    (hexp : ∀ l ∈ I, ∀ k < K, (n l).factorization (q k) ≤ e k) :
    ∀ l ∈ nI I n b p Rset, ∀ k < K, (nN n p l).factorization (q k) ≤ e k := by
  classical
  intro l hl k hk
  rcases l with l | j
  · exact hexp l (mem_filter.1 (inl_mem_disjSum.1 hl)).1 k hk
  · change p.factorization (q k) ≤ e k
    rw [hp.factorization, Finsupp.single_eq_of_ne (hqcs k hk)]
    exact Nat.zero_le _
/-- Every staged class of the normalized family is a retained original class: newly inserted
prime classes have no ordinary stage. -/
theorem norm_staged_original (q : ℕ → ℕ) (K : ℕ) (hp : p.Prime)
    (hqP : ∀ k < K, (q k).Prime) (hqcs : ∀ k < K, q k ≠ p)
    {l : ι ⊕ ℕ} (hl : l ∈ nI I n b p Rset) (hst : stg q K (nN n p l) ≠ none) :
    ∃ j ∈ I, l = Sum.inl j := by
  classical
  rcases l with j | j
  · exact ⟨j, (mem_filter.1 (inl_mem_disjSum.1 hl)).1, rfl⟩
  · exfalso
    apply hst
    change stg q K p = none
    unfold stg
    rw [if_neg]
    rintro ⟨k, hk, hd⟩
    exact hqcs k hk ((Nat.prime_dvd_prime_iff_eq (hqP k hk) hp).1 hd)

/-- The stage tags remain in the original base list or among the original centre lists. -/
theorem norm_stage_tags [DecidableEq τ] (q : ℕ → ℕ) (K : ℕ) (hp : p.Prime)
    (hqP : ∀ k < K, (q k).Prime) (hqcs : ∀ k < K, q k ≠ p)
    (t₀ : τ) (Tset : Finset τ)
    (hbase : ∀ l ∈ I, stg q K (n l) ≠ none → ¬ p ∣ n l → tag l = t₀)
    (htags : ∀ l ∈ I, stg q K (n l) ≠ none → p ∣ n l → tag l ∈ Tset) :
    (∀ l ∈ nI I n b p Rset, stg q K (nN n p l) ≠ none →
      ¬ p ∣ nN n p l → nTag tag l = Sum.inl t₀) ∧
    (∀ l ∈ nI I n b p Rset, stg q K (nN n p l) ≠ none →
      p ∣ nN n p l → nTag tag l ∈ Tset.map ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩) := by
  classical
  constructor
  · intro l hl hs hd
    obtain ⟨j, hj, rfl⟩ := norm_staged_original I n b p Rset q K hp hqP hqcs hl hs
    exact congrArg Sum.inl (hbase j hj hs hd)
  · intro l hl hs hd
    obtain ⟨j, hj, rfl⟩ := norm_staged_original I n b p Rset q K hp hqP hqcs hl hs
    exact mem_map.2 ⟨tag j, htags j hj hs hd, rfl⟩

/-- Normalization does not introduce prime factors other than the core or the stage primes. -/
theorem norm_prime_factors (q : ℕ → ℕ) (K : ℕ) (hp : p.Prime)
    (hprimes : ∀ l ∈ I, ∀ r ∈ (n l).primeFactors, r = p ∨ ∃ i < K, q i = r) :
    ∀ l ∈ nI I n b p Rset, ∀ r ∈ (nN n p l).primeFactors, r = p ∨ ∃ i < K, q i = r := by
  classical
  intro l hl r hr
  rcases l with l | j
  · exact hprimes l (mem_filter.1 (inl_mem_disjSum.1 hl)).1 r hr
  · change r ∈ p.primeFactors at hr
    obtain ⟨hrP, hrd, -⟩ := Nat.mem_primeFactors.1 hr
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hrP hp).1 hrd)
/-- The normalized family satisfies the multiplicity premise for the one-centre grid count. -/
theorem norm_hmult [DecidableEq τ] (q : ℕ → ℕ) (K : ℕ) (hp : p.Prime)
    (hqP : ∀ k < K, (q k).Prime) (hqcs : ∀ k < K, q k ≠ p)
    (hn : ∀ l ∈ I, 1 < n l) (mult : Finset ℕ → ℕ) (mm : ℕ) (hmm : mult {0} = mm)
    (t₀ : τ) (Tset : Finset τ) (hT : Tset.card ≤ mm)
    (hbase : ∀ l ∈ I, stg q K (n l) ≠ none → ¬ p ∣ n l → tag l = t₀)
    (htags : ∀ l ∈ I, stg q K (n l) ≠ none → p ∣ n l → tag l ∈ Tset) :
    ∀ k < K, ∀ m : ℕ,
      (((nI I n b p Rset).filter fun l => stg q K (nN n p l) = some k ∧
        nN n p l / q k ^ (nN n p l).factorization (q k) = m).image (nTag tag)).card ≤
      if cS (fun _ => p) 1 m = ∅ then 1 else mult (cS (fun _ => p) 1 m) := by
  classical
  obtain ⟨hb, ht⟩ := norm_stage_tags I n b tag p Rset q K hp hqP hqcs t₀ Tset hbase htags
  exact hmult_one p q K (nN n p) (nTag tag) (nI I n b p Rset) hp mult mm hmm hqcs
    (fun l hl => by have := norm_moduli_gt I n b p Rset hp hn l hl; omega) (Sum.inl t₀) hb
    (Tset.map ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩) (by simpa using hT) ht
open Classical in
/-- Stage indices where the capped core part occurs: a staged modulus has ordinary
quotient exactly the centre prime. -/
noncomputable def presOne (p : ℕ) (q : ℕ → ℕ) (K : ℕ) (J : Finset ι) (N : ι → ℕ) : Finset ℕ :=
  (range K).filter fun k => ∃ l ∈ J, stg q K (N l) = some k ∧
    N l / q k ^ (N l).factorization (q k) = p

theorem presOne_subset (q : ℕ → ℕ) (K : ℕ) (J : Finset ι) (N : ι → ℕ) :
    presOne p q K J N ⊆ range K := by
  classical
  exact filter_subset _ _

/-- Outside the presence set, the exact hypothesis of `count_absent` holds. -/
theorem presOne_absent (q : ℕ → ℕ) (K : ℕ) (J : Finset ι) (N : ι → ℕ)
    {k : ℕ} (hk : k < K) (ha : k ∉ presOne p q K J N) :
    ∀ l ∈ J, stg q K (N l) = some k → N l / q k ^ (N l).factorization (q k) ≠ p := by
  classical
  intro l hl hs he
  exact ha (mem_filter.2 ⟨mem_range.2 hk, l, hl, hs, he⟩)

/-- The number of present cap stages is at most the number of allowed outside primes.
Every such normalized class is a retained original class with its core digit in `Rset`. -/
theorem norm_pres_card (q : ℕ → ℕ) (K : ℕ) (hp : p.Prime)
    (hqP : ∀ k < K, (q k).Prime) (hqcs : ∀ k < K, q k ≠ p)
    (hqinj : ∀ i < K, ∀ j < K, q i = q j → i = j) (Q : Finset ℕ)
    (hcap : ∀ l ∈ I, ∀ k < K, stg q K (n l) = some k →
      n l / q k ^ (n l).factorization (q k) = p → digit b p l ∈ Rset → q k ∈ Q) :
    (presOne p q K (nI I n b p Rset) (nN n p)).card ≤ Q.card := by
  classical
  refine card_le_card_of_injOn q ?_ ?_
  · intro k hk
    obtain ⟨hkK, l, hl, hs, he⟩ := mem_filter.1 (mem_coe.1 hk)
    have hk' := mem_range.1 hkK
    have hs' : stg q K (nN n p l) ≠ none := by rw [hs]; simp
    obtain ⟨j, hj, rfl⟩ := norm_staged_original I n b p Rset q K hp hqP hqcs hl hs'
    have hkeep := (mem_filter.1 (inl_mem_disjSum.1 hl)).2
    change n j / q k ^ (n j).factorization (q k) = p at he
    have hdiv : p ∣ n j := by rw [← he]; exact Nat.ordCompl_dvd _ _
    exact mem_coe.2 (hcap j hj k hk' hs he (hkeep hdiv))
  · intro i hi j hj he
    exact hqinj i (mem_range.1 (presOne_subset p q K _ _ (mem_coe.1 hi))) j
      (mem_range.1 (presOne_subset p q K _ _ (mem_coe.1 hj))) he
end norm

/-! ## The core mass vanishes -/

section core

variable {κ : Type*}
variable (p : ℕ) (Rset : Finset ℕ)

/-- The core digits: the elements of `Rset`. -/
abbrev RcT (Rset : Finset ℕ) (_ : ℕ) : Type := {x // x ∈ Rset}

/-- The residue of a core digit. -/
def cresT (Rset : Finset ℕ) (i : ℕ) (x : RcT Rset i) : ℕ := x.val

variable [hRn : Nonempty {x // x ∈ Rset}]

instance instNonemptyRcT (i : ℕ) : Nonempty (RcT Rset i) := hRn

variable (q e : ℕ → ℕ) [∀ k, NeZero (q k ^ e k)] (K : ℕ)

/-- **No core-only class on the core grid.** If every class without a stage prime has modulus `p`
and a digit outside `Rset`, the core mass is zero. -/
theorem coreMass_zero (hpP : p.Prime) (hRsub : Rset ⊆ range p)
    (J : Finset κ) (N : κ → ℕ) (B : κ → ℤ)
    (hcore : ∀ l ∈ J, stg q K (N l) = none → N l = p ∧ digit B p l ∉ Rset) :
    coreMass (mCore (RcT Rset) 1) J (cls (RcT Rset) (fun _ => p) (cresT Rset) 1 q e K N B) = 0 := by
  classical
  unfold coreMass
  apply sum_eq_zero
  intro ω _
  rw [if_neg]
  rintro ⟨l, hl, hst, hF⟩
  obtain ⟨hNp, hd⟩ := hcore l hl hst
  simp only [cls, crtF, mem_filter, mem_univ, true_and, cprimes] at hF
  have h := hF p (by simp)
  rw [hNp, hpP.factorization_self, pow_one] at h
  have hr : (ω.2.val : ℤ) ≡ B l [ZMOD (p : ℤ)] := by
    simpa [coreRes, resVec, cresT] using h
  have heq := eq_of_modEq_lt p (mem_range.1 (hRsub ω.2.property))
    (digit_lt B p hpP.pos l) (hr.trans (modEq_digit B p hpP.pos l))
  exact hd (heq ▸ ω.2.property)

/-- The normalized family has zero initial charge on the remaining core digits. -/
theorem coreMass_norm {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (hp : p.Prime) (hRsub : Rset ⊆ range p)
    (hn : ∀ l ∈ I, 1 < n l) (hsmall : ∀ l ∈ I, (n l).factorization p ≤ 1)
    (hprimes : ∀ l ∈ I, ∀ r ∈ (n l).primeFactors, r = p ∨ ∃ i < K, q i = r)
    (hcore0 : ∀ l ∈ I, n l = p → digit b p l ∉ Rset) :
    coreMass (mCore (RcT Rset) 1) (nI I n b p Rset)
      (cls (RcT Rset) (fun _ => p) (cresT Rset) 1 q e K (nN n p) (nB b)) = 0 := by
  exact coreMass_zero p Rset q e K hp hRsub _ _ _
    (norm_core_only I n b p Rset q K hp hn hsmall hprimes hcore0)
end core


/-! ## The normalized family satisfies the grid hypotheses -/

section grid

variable {ι τ : Type*} [DecidableEq τ]
variable (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (tag : ι → τ)
variable (p : ℕ) (Rset : Finset ℕ) [Nonempty {x // x ∈ Rset}]
variable (q e : ℕ → ℕ) [∀ k, NeZero (q k ^ e k)] (K : ℕ)

theorem norm_core_exp (hp : p.Prime)
    (hsmall : ∀ l ∈ I, (n l).factorization p ≤ 1) :
    ∀ l ∈ nI I n b p Rset, (nN n p l).factorization p ≤ 1 := by
  classical
  intro l hl
  rcases l with l | j
  · exact hsmall l (mem_filter.1 (inl_mem_disjSum.1 hl)).1
  · change p.factorization p ≤ 1
    rw [hp.factorization_self]

/-- The structural and uncapped count hypotheses of the grid, after normalization. -/
theorem norm_gridHyp (P t R : ℕ → ℕ) (mult : Finset ℕ → ℕ)
    (hp : p.Prime) (hRsub : Rset ⊆ range p)
    (hcov : CoversFam I n b) (hn : ∀ l ∈ I, 1 < n l)
    (hsmall : ∀ l ∈ I, (n l).factorization p ≤ 1)
    (hprimes : ∀ l ∈ I, ∀ r ∈ (n l).primeFactors, r = p ∨ ∃ i < K, q i = r)
    (hq2 : ∀ k, 2 ≤ q k) (hqP : ∀ k < K, (q k).Prime)
    (hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k)
    (hqcs : ∀ k < K, q k ≠ p)
    (hexp : ∀ l ∈ I, ∀ k < K, (n l).factorization (q k) ≤ e k)
    (htag : ∀ l ∈ I, ∀ l' ∈ I, tag l = tag l' → n l = n l' → l = l')
    (hP : ∀ i, P i = q i ∨ P i + 1 = q i) (ht : ∀ i, t i ≤ P i)
    (hexp1 : ∀ i, q i = P i → e i ≤ 1) (hR : ∀ i, e i + 1 ≤ 2 ^ R i)
    (mm : ℕ) (hmm : mult {0} = mm) (t₀ : τ) (Tset : Finset τ)
    (hT : Tset.card ≤ mm)
    (hbase : ∀ l ∈ I, stg q K (n l) ≠ none → ¬ p ∣ n l → tag l = t₀)
    (htags : ∀ l ∈ I, stg q K (n l) ≠ none → p ∣ n l → tag l ∈ Tset) :
    GridHyp (RcT Rset) (Yq q e) 1 K (nI I n b p Rset)
      (cls (RcT Rset) (fun _ => p) (cresT Rset) 1 q e K (nN n p) (nB b))
      q e P t R (keyOf q K (nTag tag) (nN n p))
      (Acore (RcT Rset) (fun _ => p) (cresT Rset) (nN n p) (nB b))
      (cpart (fun _ => p) 1 (nN n p)) ((range 1).powerset.erase ∅) mult := by
  classical
  refine gridHyp_of_mult (fun _ => p) 1 (nN n p) (nI I n b p Rset)
    (nTag tag) (RcT Rset) (cresT Rset) e (nB b) P t R mult
    (norm_covers I n b p Rset hp.pos hcov)
    (fun l hl => by have := norm_moduli_gt I n b p Rset hp hn l hl; omega)
    (fun _ _ => hp) (fun i hi j hj _ => by omega) ?_
    hq2 hqP hqinj (fun k hk _ _ => hqcs k hk)
    (norm_stage_exp I n b p Rset q e K hp hqcs hexp)
    (norm_tag_inj I n b tag p Rset htag) hP ht hexp1 hR
    (fun l hl _ _ => norm_core_exp I n b p Rset hp hsmall l hl) ?_
    (norm_hmult I n b tag p Rset q K hp hqP hqcs hn mult mm hmm t₀ Tset hT hbase htags)
  · intro i hi x y hxy
    apply Subtype.ext
    have hx : x.val < p := mem_range.1 (hRsub x.property)
    have hy : y.val < p := mem_range.1 (hRsub y.property)
    simpa only [cresT, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hxy
  · intro l hl r hr
    rcases norm_prime_factors I n b p Rset q K hp hprimes l hl r hr with h | h
    · exact Or.inl ⟨0, by decide, h.symm⟩
    · exact Or.inr h


/-- Add the one exceptional capped part `{0}` to the ordinary normalized grid.
The cap is witnessed by the set of outside primes supporting moduli `p*q^a`. -/
theorem norm_cap_of_gridHyp (P t R : ℕ → ℕ) (mult : Finset ℕ → ℕ)
    (hp : p.Prime) (hn : ∀ l ∈ I, 1 < n l)
    (hsmall : ∀ l ∈ I, (n l).factorization p ≤ 1)
    (hprimes : ∀ l ∈ I, ∀ r ∈ (n l).primeFactors, r = p ∨ ∃ i < K, q i = r)
    (hqP : ∀ k < K, (q k).Prime)
    (hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k)
    (hqcs : ∀ k < K, q k ≠ p)
    (mm : ℕ) (hmm : mult {0} = mm) (t₀ : τ) (Tset : Finset τ)
    (hT : Tset.card ≤ mm)
    (hbase : ∀ l ∈ I, stg q K (n l) ≠ none → ¬ p ∣ n l → tag l = t₀)
    (htags : ∀ l ∈ I, stg q K (n l) ≠ none → p ∣ n l → tag l ∈ Tset)
    (Q : Finset ℕ) (c : ℕ) (hQ : Q.card ≤ c)
    (hcap : ∀ l ∈ I, ∀ k < K, stg q K (n l) = some k →
      n l / q k ^ (n l).factorization (q k) = p → digit b p l ∈ Rset → q k ∈ Q)
    (h : GridHyp (RcT Rset) (Yq q e) 1 K (nI I n b p Rset)
      (cls (RcT Rset) (fun _ => p) (cresT Rset) 1 q e K (nN n p) (nB b))
      q e P t R (keyOf q K (nTag tag) (nN n p))
      (Acore (RcT Rset) (fun _ => p) (cresT Rset) (nN n p) (nB b))
      (cpart (fun _ => p) 1 (nN n p)) ((range 1).powerset.erase ∅) mult) :
    GridCapHyp (RcT Rset) (Yq q e) 1 K (nI I n b p Rset)
      (cls (RcT Rset) (fun _ => p) (cresT Rset) 1 q e K (nN n p) (nB b))
      q e P t R (keyOf q K (nTag tag) (nN n p))
      (Acore (RcT Rset) (fun _ => p) (cresT Rset) (nN n p) (nB b))
      (cpart (fun _ => p) 1 (nN n p)) ((range 1).powerset.erase ∅) mult
      {{0}} (fun _ => presOne p q K (nI I n b p Rset) (nN n p)) (fun _ => c) := by
  classical
  refine gridCapHyp_of (RcT Rset) (fun _ => p) (cresT Rset) 1 q e K
    (nN n p) (nB b) (nTag tag) (nI I n b p Rset) {{0}}
    (fun _ => presOne p q K (nI I n b p Rset) (nN n p)) (fun _ => c) h
    (by decide) (fun _ _ => presOne_subset p q K _ _)
    (fun _ _ => (norm_pres_card I n b p Rset q K hp hqP hqcs hqinj Q hcap).trans hQ) ?_
  intro k hk βc β hβc
  have hparts : (range 1).powerset.erase ∅ = ({{0}} : Finset (Finset ℕ)) := by decide
  by_cases hkpres : k ∈ presOne p q K (nI I n b p Rset) (nN n p)
  · have hh := h.count k hk βc β hβc
    simpa [hkpres, Rcap] using hh
  · obtain ⟨hb, ht⟩ := norm_stage_tags I n b tag p Rset q K hp hqP hqcs t₀ Tset hbase htags
    have hh := count_absent p q K (nN n p) (nTag tag) (nI I n b p Rset)
      hp hqP hqinj hqcs
      (fun l hl => by have := norm_moduli_gt I n b p Rset hp hn l hl; omega)
      (norm_core_exp I n b p Rset hp hsmall)
      (norm_prime_factors I n b p Rset q K hp hprimes)
      mm (Sum.inl t₀) hb (Tset.map ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩)
      (by simpa using hT) ht hk βc β hβc (presOne_absent p q K _ _ hk hkpres)
    rw [hparts]
    simpa [Hr, Rcap, zS, hmm, hkpres, cls] using hh



/-- The singleton core position is exactly the part encoded by mask 1. -/
theorem one_parts : partsOf 1 1 = (range 1).powerset.erase ∅ := by decide

theorem one_mult (m : ℕ) : multOf 1 [m] {0} = m := by
  have hm : pmask 1 0 = ({0} : Finset ℕ) := by decide
  have hf : (range [m].length).filter (fun i => pmask 1 i = {0}) = {0} := by
    ext i
    simp only [List.length_cons, List.length_nil, Nat.zero_add, mem_filter, mem_range, mem_singleton]
    constructor
    · intro h; omega
    · intro h; subst i; exact ⟨by decide, hm⟩
  rw [multOf, hf]
  simp

theorem one_Kc (m c : ℕ) : KcOf 1 [m] [some c] = ({{0}} : Finset (Finset ℕ)) := by
  have hm : pmask 1 0 = ({0} : Finset ℕ) := by decide
  have hi : capIdx [m] [some c] = {0} := by
    ext i
    simp only [capIdx, List.length_cons, List.length_nil, Nat.zero_add, min_self,
      mem_filter, mem_range, mem_singleton]
    constructor
    · intro h; omega
    · intro h; subst i; exact ⟨by decide, rfl⟩
  rw [KcOf, hi, image_singleton, hm]

/-- A capped one-centre grid with no initial charge forces any bound from the
numerical certificate to be at least one. -/
theorem one_cert_lower (r m c : ℕ) (hr : Rset.card = r)
    (P t R : ℕ → ℕ) (T l₃ : List ℕ)
    (hK : K = (stagesOf [p] T (qsOf l₃) 3).length)
    (hq : ∀ k < K, q k = sq (stagesOf [p] T (qsOf l₃) 3) k)
    (hP : ∀ k < K, P k = GridCert.stageP (q k))
    (ht : ∀ k < K, t k = stt (stagesOf [p] T (qsOf l₃) 3) k)
    (hR : ∀ k < K, q k = P k → R k = 1)
    (h : GridCapHyp (RcT Rset) (Yq q e) 1 K (nI I n b p Rset)
      (cls (RcT Rset) (fun _ => p) (cresT Rset) 1 q e K (nN n p) (nB b))
      q e P t R (keyOf q K (nTag tag) (nN n p))
      (Acore (RcT Rset) (fun _ => p) (cresT Rset) (nN n p) (nB b))
      (cpart (fun _ => p) 1 (nN n p)) ((range 1).powerset.erase ∅) (multOf 1 [m])
      {{0}} (fun _ => presOne p q K (nI I n b p Rset) (nN n p)) (fun _ => c))
    (hcore : coreMass (mCore (RcT Rset) 1) (nI I n b p Rset)
      (cls (RcT Rset) (fun _ => p) (cresT Rset) 1 q e K (nN n p) (nB b)) = 0)
    (B : ℝ)
    (hB : ∀ (sel : ℕ → ℕ → Bool),
      (∀ i < 1, keep (ctables [r] [m] [some c]) i = true →
        activeCount [p] sel i stagePrimes 3 ≤ ([c] : List ℕ).getD i 0) →
      ∀ M : ℕ, GridChain.totalCost (ctables [r] [m] [some c]) [p] T 1 sel M
        (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃)) / (r : ℝ) ≤ B) :
    1 ≤ B := by
  classical
  have hc : GridCapHyp (RcT Rset) (Yq q e) [r].length K (nI I n b p Rset)
      (cls (RcT Rset) (fun _ => p) (cresT Rset) [r].length q e K (nN n p) (nB b))
      q e P t R (keyOf q K (nTag tag) (nN n p))
      (Acore (RcT Rset) (fun _ => p) (cresT Rset) (nN n p) (nB b))
      (cpart (fun _ => p) [r].length (nN n p)) (partsOf [r].length [m].length)
      (multOf [r].length [m]) (KcOf [r].length [m] [some c])
      (fun _ => presOne p q K (nI I n b p Rset) (nN n p)) (fun _ => c) := by
    simpa only [List.length_cons, List.length_nil, Nat.zero_add, one_parts, one_Kc] using h
  let pres : Finset ℕ → Finset ℕ := fun _ => presOne p q K (nI I n b p Rset) (nN n p)
  let sel := selOf [r].length pres [p] (qsOf l₃) 3
  have hcap : ∀ i ∈ capIdx [m] [some c],
      (fun _ : Finset ℕ => c) (pmask [r].length i) ≤
        (([some c] : List (Option ℕ)).getD i none).getD 0 := by
    intro i hi
    have : i = 0 := by
      have := mem_range.1 (capIdx_sub [m] [some c] hi)
      simp at this; omega
    subst i; simp
  have hsel : ∀ i < 1, keep (ctables [r] [m] [some c]) i = true →
      activeCount [p] sel i stagePrimes 3 ≤ ([c] : List ℕ).getD i 0 := by
    intro i hi hk
    have hh := activeCount_selOf_prefix [r] [m] [some c] hc hcap [p] T stagePrimes
      (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃)) 3 hK i hk
    have hi0 : i = 0 := by omega
    subst i
    simpa [sel, pres, qsOf, capSizes_getD] using hh
  have hrs : ∀ i < [r].length, Fintype.card (RcT Rset i) = [r].getD i 0 := by
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst i
    simpa [RcT] using hr
  have hnorm : normR [r] [r].length = r := by simp [normR]
  have hh := grid_cap_bridge [r] [m] [some c] hc (by simp) hrs [p] T (qsOf l₃) 3
    hK hq hP ht hR B 0 (fun M _ => by
      rw [hnorm]
      exact hB sel hsel M)
  rw [show [r].length = 1 from rfl, hcore, zero_add] at hh
  exact hh


end grid


theorem stt_le_one (skip T qs : List ℕ) (k₀ : ℕ) {i : ℕ}
    (hi : i < (stagesOf skip T qs k₀).length) :
    stt (stagesOf skip T qs k₀) i ≤ GridCert.stageP (GridCase.sq (stagesOf skip T qs k₀) i) := by
  unfold stt GridCase.sq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact GridCase.stagesOf_t skip T qs k₀ _ (List.getElem_mem hi)

/-- Abstract one-centre certificate instantiation. It constructs the finite stage list covering
every prime divisor of the moduli, bounds all stage exponents, and proves the numerical lower
bound without assuming a separate grid or count hypothesis. -/
theorem one_centre {ι τ : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (tag : ι → τ)
    (p : ℕ) (Rset : Finset ℕ) [Nonempty {x // x ∈ Rset}]
    (r mm c : ℕ) (T : List ℕ) (hp : p.Prime) (hp17 : p < 17)
    (hr : Rset.card = r) (hRsub : Rset ⊆ range p)
    (hcov : CoversFam I n b) (hn : ∀ l ∈ I, 1 < n l)
    (hsmall : ∀ l ∈ I, ∀ s, s.Prime → s < 17 → (n l).factorization s ≤ 1)
    (hfac5 : ∀ l ∈ I, ∀ s ∈ (n l).primeFactors, 5 ≤ s)
    (hcore0 : ∀ l ∈ I, n l = p → digit b p l ∉ Rset)
    (htag : ∀ l ∈ I, ∀ l' ∈ I, tag l = tag l' → n l = n l' → l = l')
    (t₀ : τ) (Tset : Finset τ) (hT : Tset.card ≤ mm)
    (hbase : ∀ l ∈ I, ¬ p ∣ n l → tag l = t₀)
    (htags : ∀ l ∈ I, p ∣ n l → tag l ∈ Tset)
    (Q : Finset ℕ) (hQ : Q.card ≤ c)
    (hcap : ∀ l ∈ I, ∀ s a : ℕ, s.Prime → s ≠ p → 1 ≤ a →
      n l = p * s ^ a → digit b p l ∈ Rset → s ∈ Q)
    (B : ℝ)
    (hB : ∀ l₃ : List ℕ, L3OK l₃ → ∀ sel : ℕ → ℕ → Bool,
      (∀ i < 1, keep (ctables [r] [mm] [some c]) i = true →
        activeCount [p] sel i stagePrimes 3 ≤ ([c] : List ℕ).getD i 0) →
      ∀ M : ℕ, GridChain.totalCost (ctables [r] [mm] [some c]) [p] T 1 sel M
        (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃)) / (r : ℝ) ≤ B) :
    1 ≤ B := by
  classical
  let E := I.sup n
  let l₃ := l3Of E
  let st := stagesOf [p] T (qsOf l₃) 3
  let K := st.length
  let q : ℕ → ℕ := fun i => if i < K then sq st i else 2
  let P : ℕ → ℕ := fun i => GridCert.stageP (q i)
  let t : ℕ → ℕ := fun i => if i < K then stt st i else 0
  let e : ℕ → ℕ := fun i => if q i < 17 then 1 else I.sup (fun l => (n l).factorization (q i))
  let R : ℕ → ℕ := fun i => if q i < 17 then 1 else e i
  have h₃ : L3OK l₃ := l3Of_ok E
  have hq : ∀ i < K, q i = sq st i := fun i hi => if_pos hi
  have hqP : ∀ i < K, (q i).Prime := by
    intro i hi
    rw [hq i hi]
    exact (qsOf_prime h₃ _ (sq_mem [p] T (qsOf l₃) 3 i hi).1).1
  have hq2 : ∀ i, 2 ≤ q i := by
    intro i
    by_cases hi : i < K
    · exact (hqP i hi).two_le
    · simp [q, hi]
  letI : ∀ k, NeZero (q k ^ e k) := fun k => ⟨pow_ne_zero _ (by have := hq2 k; omega)⟩
  have hqcs : ∀ i < K, q i ≠ p := by
    intro i hi
    rw [hq i hi]
    have hs := (sq_mem [p] T (qsOf l₃) 3 i hi).2
    simpa using hs
  have hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k := by
    intro j hj k hk he
    rw [hq j hj, hq k hk] at he
    exact sq_inj [p] T (qsOf l₃) 3 (qsOf_sorted h₃).nodup j k hj hk he
  have hprimes : ∀ l ∈ I, ∀ s ∈ (n l).primeFactors, s = p ∨ ∃ i < K, q i = s := by
    intro l hl s hs
    by_cases hsp : s = p
    · exact Or.inl hsp
    have hsP := (Nat.mem_primeFactors.1 hs).1
    have hsE : s ≤ E := (Nat.le_of_dvd (by have := hn l hl; omega)
      (Nat.dvd_of_mem_primeFactors hs)).trans (le_sup hl)
    have hsqs := mem_qsOf_l3Of E hsP (hfac5 l hl s hs) hsE
    obtain ⟨i, hi, he⟩ := exists_sq [p] T (qsOf l₃) 3 s hsqs (by simp [hsp])
    exact Or.inr ⟨i, hi, (hq i hi).trans he⟩
  have hexp : ∀ l ∈ I, ∀ k < K, (n l).factorization (q k) ≤ e k := by
    intro l hl k hk
    change (n l).factorization (q k) ≤ (if q k < 17 then 1 else
        I.sup (fun l => (n l).factorization (q k)))
    by_cases hs : q k < 17
    · rw [if_pos hs]
      exact hsmall l hl (q k) (hqP k hk) hs
    · rw [if_neg hs]
      exact Finset.le_sup (f := fun l => (n l).factorization (q k)) hl
  have hP : ∀ i, P i = q i ∨ P i + 1 = q i := fun i => (stageP_eq (q i) (hq2 i)).1
  have hless : ∀ i, q i = P i → q i < 17 := fun i hi =>
    (stageP_eq (q i) (hq2 i)).2 hi.symm
  have ht : ∀ i, t i ≤ P i := by
    intro i
    by_cases hi : i < K
    · change (if i < K then stt st i else 0) ≤
        GridCert.stageP (if i < K then GridCase.sq st i else 2)
      rw [if_pos hi, if_pos hi]
      exact stt_le_one [p] T (qsOf l₃) 3 hi
    · change (if i < K then stt st i else 0) ≤ P i
      rw [if_neg hi]; exact Nat.zero_le _
  have hexp1 : ∀ i, q i = P i → e i ≤ 1 := fun i hi => by simp [e, hless i hi]
  have hR1 : ∀ i, q i = P i → R i = 1 := fun i hi => if_pos (hless i hi)
  have heR : ∀ i, e i + 1 ≤ 2 ^ R i := by
    intro i
    by_cases hi : q i < 17
    · simp [e, R, hi]
    · rw [show R i = e i from if_neg hi]
      exact Nat.lt_two_pow_self
  have hcsmall : ∀ l ∈ I, (n l).factorization p ≤ 1 := fun l hl => hsmall l hl p hp hp17
  have hb0 : ∀ l ∈ I, stg q K (n l) ≠ none → ¬ p ∣ n l → tag l = t₀ :=
    fun l hl _ hd => hbase l hl hd
  have ht0 : ∀ l ∈ I, stg q K (n l) ≠ none → p ∣ n l → tag l ∈ Tset :=
    fun l hl _ hd => htags l hl hd
  have hcap' : ∀ l ∈ I, ∀ k < K, stg q K (n l) = some k →
      n l / q k ^ (n l).factorization (q k) = p → digit b p l ∈ Rset → q k ∈ Q := by
    intro l hl k hk hs he hd
    have hne : n l ≠ 0 := by have := hn l hl; omega
    have ha := ((hqP k hk).dvd_iff_one_le_factorization hne).1 (stg_spec q K hs).2
    have hm := Nat.ordProj_mul_ordCompl_eq_self (n l) (q k)
    rw [he, mul_comm] at hm
    exact hcap l hl (q k) _ (hqP k hk) (hqcs k hk) ha hm.symm hd
  have hg := norm_gridHyp I n b tag p Rset q e K P t R (multOf 1 [mm])
    hp hRsub hcov hn hcsmall hprimes hq2 hqP hqinj hqcs hexp htag hP ht hexp1 heR
    mm (one_mult mm) t₀ Tset hT hb0 ht0
  have hgc := norm_cap_of_gridHyp I n b tag p Rset q e K P t R (multOf 1 [mm])
    hp hn hcsmall hprimes hqP hqinj hqcs mm (one_mult mm) t₀ Tset hT hb0 ht0 Q c hQ hcap' hg
  have hcm := coreMass_norm p Rset q e K I n b hp hRsub hn hcsmall hprimes hcore0
  exact one_cert_lower I n b tag p Rset q e K r mm c hr P t R T l₃ rfl hq
    (fun _ _ => rfl) (fun i hi => if_pos hi) (fun i _ => hR1 i) hgc hcm B (hB l₃ h₃)



/-- The three ordinary capped one-centre certificates (5t, 5f, 7f) contradict coverage.
This exposes only the concrete residue-family and cap conditions, not any numerical
or grid hypothesis. -/
theorem one_centre_contra {ι τ : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (tag : ι → τ)
    (p : ℕ) (Rset : Finset ℕ) [Nonempty {x // x ∈ Rset}]
    (r mm c : ℕ) (T : List ℕ)
    (hkey : (p = 5 ∧ r = 2 ∧ mm = 3 ∧ c = 2 ∧ T = GridCert.schedPlain) ∨
      (p = 5 ∧ r = 3 ∧ mm = 4 ∧ c = 2 ∧ T = GridCert.sched5f) ∨
      (p = 7 ∧ r = 4 ∧ mm = 4 ∧ c = 3 ∧ T = GridCert.sched7f))
    (hp : p.Prime) (hp17 : p < 17)
    (hr : Rset.card = r) (hRsub : Rset ⊆ range p)
    (hcov : CoversFam I n b) (hn : ∀ l ∈ I, 1 < n l)
    (hsmall : ∀ l ∈ I, ∀ s, s.Prime → s < 17 → (n l).factorization s ≤ 1)
    (hfac5 : ∀ l ∈ I, ∀ s ∈ (n l).primeFactors, 5 ≤ s)
    (hcore0 : ∀ l ∈ I, n l = p → digit b p l ∉ Rset)
    (htag : ∀ l ∈ I, ∀ l' ∈ I, tag l = tag l' → n l = n l' → l = l')
    (t₀ : τ) (Tset : Finset τ) (hT : Tset.card ≤ mm)
    (hbase : ∀ l ∈ I, ¬ p ∣ n l → tag l = t₀)
    (htags : ∀ l ∈ I, p ∣ n l → tag l ∈ Tset)
    (Q : Finset ℕ) (hQ : Q.card ≤ c)
    (hcap : ∀ l ∈ I, ∀ s a : ℕ, s.Prime → s ≠ p → 1 ≤ a →
      n l = p * s ^ a → digit b p l ∈ Rset → s ∈ Q) :
    False := by
  have hh : 1 ≤ (999 / 1000 : ℝ) := one_centre I n b tag p Rset r mm c T hp hp17 hr hRsub
    hcov hn hsmall hfac5 hcore0 htag t₀ Tset hT hbase htags Q hQ hcap (999 / 1000) (by
      intro l₃ h₃ sel hsel M
      rcases hkey with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · have hb := GridChain.total_bound_5t sel hsel l₃ h₃.1 h₃.2 M
        rw [zero_add] at hb
        exact hb.trans (by norm_num)
      · have hb := GridChain.total_bound_5f sel hsel l₃ h₃.1 h₃.2 M
        rw [zero_add] at hb
        exact hb.trans (by norm_num)
      · have hb := GridChain.total_bound_7f sel hsel l₃ h₃.1 h₃.2 M
        rw [zero_add] at hb
        exact hb.trans (by norm_num))
  norm_num at hh


end InstOne

end NDCS
