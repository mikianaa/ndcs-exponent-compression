/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 5: the count `H ∏ (1 + X_i)` for the constructed slice, from list multiplicities

`NDCS/CaseInstGeneric.lean` proves every field of `GridCase.GridHyp` for the slice built from a
covering family `b_l (mod n_l)`, except the count. This file reduces the count to the combinatorial
statement of the paper (Section 5, "For each nonempty core part `S` let `m_S` bound its multiplicity
for any remaining factor. The empty part has multiplicity one."):

> **`hmult`.** For every stage `k` and every modulus `m` (a modulus of the family with its `q_k`-part
> removed), the number of lists (`tag`s) having a class at stage `k` with remaining factor `m` is at
> most `m_S`, `S` the core part of `m`, and at most one when `S = ∅`.

Together with
* `hcore1`: core primes occur to exponent at most one (`v_{pc_i}(n_l) ≤ 1`), and
* `hprimes`: every prime factor of a modulus is a core prime or a stage prime `q_i`, `i < K`,

the envelope `NDCS.envelope` (`NDCS/GridEnvelope.lean`) gives `GridHyp.count` with
`parts = (range nC).powerset.erase ∅` (`count_of`). The key fact (`ordCompl_eq_of`) is that for
classes at stage `k` the remaining factor is determined by its core part and its exponents at the
earlier stage primes.

## Results

* `count_of`: the count for the constructed slice.
* `gridHyp_of_mult`: `GridHyp` from the hypotheses of `gridHyp_of` with the count replaced by
  `hcore1`, `hprimes`, `hmult`.
* `grid_criterion_of_mult`: the grid criterion `1 ≤ coreMass + ∑ stageCost` for the constructed
  slice under these hypotheses.

## What remains per case

`hmult` (with the case's `m_S`: one small centre `m ∈ {3, 4}`; two centres `(2, 2, 4)`; `3,5` grids
`(1, 2, 2)` / `(0, 2, 2)`) must be derived from the list structure of `NDCS.ternary_slice` and the
routing facts of `NDCS/Routing.lean` (e.g. the empty core part occurs only in the base list because
the other lists are centred). `hcore1` and `hprimes` come from Theorem 4's exponent hypotheses and the
choice of `K`. This is not done here.
-/
import NDCS.CaseInstGeneric
import NDCS.GridEnvelope

namespace NDCS

namespace CaseInst

open Finset Slice GridCase

set_option linter.unusedSectionVars false

section count

variable (pc : ℕ → ℕ) (nC : ℕ) (q : ℕ → ℕ) (K : ℕ)

open Classical in
/-- The core part of a number: the core positions whose prime divides it. -/
noncomputable def cS (m : ℕ) : Finset ℕ := (range nC).filter fun i => pc i ∣ m

/-- The ordinary part of `m` over the first `k` stage primes. -/
def ordQ (k m : ℕ) : ℕ := ∏ i ∈ range k, q i ^ m.factorization (q i)

/-- The exponent bound at the prime `p` (the bound `β i` at `p = q i`). -/
def Xq (k : ℕ) (β : ℕ → ℕ) (p : ℕ) : ℕ := ∑ i ∈ range k, if q i = p then β i else 0

theorem stg_max {n k : ℕ} (h : stg q K n = some k) {i : ℕ} (hi : i < K) (hd : q i ∣ n) : i ≤ k := by
  classical
  unfold stg at h
  split_ifs at h with hex
  cases h
  exact Nat.le_findGreatest (P := fun k => k < K ∧ q k ∣ n) hi.le ⟨hi, hd⟩

variable {q K}

theorem Xq_eq (hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k) {k : ℕ} (hk : k ≤ K) (β : ℕ → ℕ)
    {i : ℕ} (hi : i < k) : Xq q k β (q i) = β i := by
  unfold Xq
  rw [sum_eq_single i]
  · simp
  · intro j hj hji
    rw [if_neg]
    intro h; exact hji (hqinj j (by simp at hj; omega) i (by omega) h)
  · intro h; exact absurd (mem_range.2 hi) h

theorem ordQ_fact (hqP : ∀ k < K, (q k).Prime) {k : ℕ} (hk : k ≤ K) (m p : ℕ) :
    (ordQ q k m).factorization p = ∑ j ∈ range k, if q j = p then m.factorization (q j) else 0 := by
  unfold ordQ
  rw [Nat.factorization_prod fun j hj => pow_ne_zero _ (hqP j (by simp at hj; omega)).ne_zero]
  rw [Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro j hj
  rw [Nat.factorization_pow, (hqP j (by simp at hj; omega)).factorization, Finsupp.smul_apply,
    Finsupp.single_apply]
  split_ifs <;> simp

theorem ordQ_fact_q (hqP : ∀ k < K, (q k).Prime) (hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k)
    {k : ℕ} (hk : k ≤ K) (m : ℕ) {i : ℕ} (hi : i < k) :
    (ordQ q k m).factorization (q i) = m.factorization (q i) := by
  rw [ordQ_fact hqP hk, sum_eq_single i]
  · simp
  · intro j hj hji
    rw [if_neg]
    intro h; exact hji (hqinj j (by simp at hj; omega) i (by omega) h)
  · intro h; exact absurd (mem_range.2 hi) h

theorem ordQ_ne_zero (hqP : ∀ k < K, (q k).Prime) {k : ℕ} (hk : k ≤ K) (m : ℕ) : ordQ q k m ≠ 0 := by
  unfold ordQ
  rw [prod_ne_zero_iff]
  intro j hj
  exact pow_ne_zero _ (hqP j (by simp at hj; omega)).ne_zero

theorem ordQ_primeFactors (hqP : ∀ k < K, (q k).Prime) {k : ℕ} (hk : k ≤ K) (m : ℕ) :
    (ordQ q k m).primeFactors ⊆ (range k).image q := by
  intro p hp
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, ordQ_fact hqP hk] at hp
  obtain ⟨j, hj, hne⟩ := exists_ne_zero_of_sum_ne_zero hp
  rw [ne_eq, ite_eq_right_iff, not_forall] at hne
  obtain ⟨hjp, -⟩ := hne
  exact mem_image.2 ⟨j, hj, hjp⟩

variable {ι : Type*} (n : ι → ℕ) (I : Finset ι)

/-- The exponent of a core prime in the remaining factor. -/
theorem fact_ordCompl_ne {k p : ℕ} (m : ℕ) (hp : p ≠ q k) :
    (m / q k ^ m.factorization (q k)).factorization p = m.factorization p := by
  rw [Nat.factorization_ordCompl, Finsupp.erase_ne hp]

/-- The core part of the remaining factor is the core part of the modulus. -/
theorem cS_ordCompl (hpc : ∀ i < nC, (pc i).Prime) (hcs : ∀ k < K, ∀ i < nC, q k ≠ pc i) {k m : ℕ}
    (hk : k < K) (hm : m ≠ 0) : cS pc nC (m / q k ^ m.factorization (q k)) = cS pc nC m := by
  classical
  unfold cS
  apply filter_congr
  intro i hi
  have hir := mem_range.1 hi
  rw [(hpc i hir).dvd_iff_one_le_factorization (Nat.ordCompl_pos _ hm).ne',
    (hpc i hir).dvd_iff_one_le_factorization hm, fact_ordCompl_ne m (fun h => hcs k hk i hir h.symm)]

/-- **The remaining factor is determined by its core part and its earlier exponents.** -/
theorem ordCompl_eq_of (hn : ∀ l ∈ I, n l ≠ 0) (hpc : ∀ i < nC, (pc i).Prime)
    (hcore1 : ∀ l ∈ I, ∀ i < nC, (n l).factorization (pc i) ≤ 1)
    (hprimes : ∀ l ∈ I, ∀ p ∈ (n l).primeFactors, (∃ i < nC, pc i = p) ∨ ∃ i < K, q i = p)
    {k : ℕ} {l l' : ι} (hl : l ∈ I) (hl' : l' ∈ I) (hk : stg q K (n l) = some k)
    (hk' : stg q K (n l') = some k)
    (hS : cS pc nC (n l / q k ^ (n l).factorization (q k)) =
      cS pc nC (n l' / q k ^ (n l').factorization (q k)))
    (hexp : ∀ i < k, (n l).factorization (q i) = (n l').factorization (q i)) :
    n l / q k ^ (n l).factorization (q k) = n l' / q k ^ (n l').factorization (q k) := by
  classical
  have hkK := (stg_spec q K hk).1
  apply Nat.eq_of_factorization_eq (Nat.ordCompl_pos _ (hn l hl)).ne'
    (Nat.ordCompl_pos _ (hn l' hl')).ne'
  intro p
  by_cases hpk : p = q k
  · subst hpk
    rw [Nat.factorization_ordCompl, Nat.factorization_ordCompl, Finsupp.erase_same,
      Finsupp.erase_same]
  rw [fact_ordCompl_ne _ hpk, fact_ordCompl_ne _ hpk]
  -- the exponent is zero for a prime outside the core and stage primes, and at later stages
  have hzero : ∀ l ∈ I, stg q K (n l) = some k → ¬ (∃ i < nC, pc i = p) →
      ¬ (∃ i < k, q i = p) → (n l).factorization p = 0 := by
    intro l hl hk hc hs
    by_contra hne
    have hpf : p ∈ (n l).primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne
    rcases hprimes l hl p hpf with h | ⟨i, hi, rfl⟩
    · exact hc h
    · have hdvd : q i ∣ n l := Nat.dvd_of_mem_primeFactors hpf
      have hik := stg_max q K hk hi hdvd
      rcases lt_or_eq_of_le hik with h | h
      · exact hs ⟨i, h, rfl⟩
      · exact hpk (by rw [h])
  by_cases hc : ∃ i < nC, pc i = p
  · obtain ⟨i, hi, rfl⟩ := hc
    have hmem : i ∈ cS pc nC (n l / q k ^ (n l).factorization (q k)) ↔
        i ∈ cS pc nC (n l' / q k ^ (n l').factorization (q k)) := by rw [hS]
    simp only [cS, mem_filter, mem_range, hi, true_and] at hmem
    rw [(hpc i hi).dvd_iff_one_le_factorization (Nat.ordCompl_pos _ (hn l hl)).ne',
      (hpc i hi).dvd_iff_one_le_factorization (Nat.ordCompl_pos _ (hn l' hl')).ne',
      fact_ordCompl_ne _ hpk, fact_ordCompl_ne _ hpk] at hmem
    have h1 := hcore1 l hl i hi
    have h2 := hcore1 l' hl' i hi
    omega
  by_cases hs : ∃ i < k, q i = p
  · obtain ⟨i, hi, rfl⟩ := hs
    exact hexp i hi
  rw [hzero l hl hk hc hs, hzero l' hl' hk' hc hs]

variable {τ : Type*} [DecidableEq τ] (tag : ι → τ)

/-- **The count for the constructed slice.** -/
theorem count_of (mult : Finset ℕ → ℕ)
    (hn : ∀ l ∈ I, n l ≠ 0) (hpc : ∀ i < nC, (pc i).Prime)
    (hqP : ∀ k < K, (q k).Prime) (hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k)
    (hcs : ∀ k < K, ∀ i < nC, q k ≠ pc i)
    (hcore1 : ∀ l ∈ I, ∀ i < nC, (n l).factorization (pc i) ≤ 1)
    (hprimes : ∀ l ∈ I, ∀ p ∈ (n l).primeFactors, (∃ i < nC, pc i = p) ∨ ∃ i < K, q i = p)
    (hmult : ∀ k < K, ∀ m : ℕ,
      ((I.filter fun l => stg q K (n l) = some k ∧ n l / q k ^ (n l).factorization (q k) = m).image
        tag).card ≤ if cS pc nC m = ∅ then 1 else mult (cS pc nC m)) :
    ∀ k < K, ∀ βc β : ℕ → ℕ, (∀ c, βc c ≤ 1) →
      ((((I.filter fun l => stg q K (n l) = some k).filter fun l =>
          (∀ i < k, (n l).factorization (q i) ≤ β i) ∧
            ∀ c ∈ cpart pc nC n l, 1 ≤ βc c).image (keyOf q K tag n)).card : ℝ) ≤
        Hr ((range nC).powerset.erase ∅) mult (fun c => (βc c : ℝ)) *
          ∏ i ∈ range k, (1 + (β i : ℝ)) := by
  classical
  intro k hk βc β hβc
  set s := (I.filter fun l => stg q K (n l) = some k).filter fun l =>
    (∀ i < k, (n l).factorization (q i) ≤ β i) ∧ ∀ c ∈ cpart pc nC n l, 1 ≤ βc c with hs_def
  set Pk := s.image (keyOf q K tag n)
  -- facts about the members of `s`
  have hmem : ∀ l ∈ s, l ∈ I ∧ stg q K (n l) = some k ∧
      (∀ i < k, (n l).factorization (q i) ≤ β i) ∧ ∀ c ∈ cpart pc nC n l, 1 ≤ βc c := by
    intro l hl
    obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
    obtain ⟨hl3, hl4⟩ := mem_filter.1 hl1
    exact ⟨hl3, hl4, hl2⟩
  have hkey : ∀ l ∈ s, keyOf q K tag n l = (tag l, n l / q k ^ (n l).factorization (q k)) :=
    fun l hl => keyOf_of_stage q K tag n (hmem l hl).2.1
  have hcSl : ∀ l ∈ s, cS pc nC (n l / q k ^ (n l).factorization (q k)) = cpart pc nC n l := by
    intro l hl
    have := cS_ordCompl pc nC hpc hcs hk (hn l (hmem l hl).1)
    rw [this]; rfl
  have hord_l : ∀ l ∈ s, ∀ i < k,
      (ordQ q k (n l / q k ^ (n l).factorization (q k))).factorization (q i) =
        (n l).factorization (q i) := by
    intro l _ i hi
    rw [ordQ_fact_q hqP hqinj hk.le _ hi,
      fact_ordCompl_ne _ (fun h => by have := hqinj i (by omega) k hk h; omega)]
  -- the envelope
  have henv := envelope Pk (fun x => cS pc nC x.2) (fun x => ordQ q k x.2) (range nC)
    ((range k).image q) (Xq q k β) βc mult
    (fun x _ => filter_subset _ _)
    (fun x _ => ⟨ordQ_ne_zero hqP hk.le _, ordQ_primeFactors hqP hk.le _⟩)
    ?_ ?_
  rotate_left
  · -- nonempty core part
    intro S hS0 o
    rcases (Pk.filter fun x => cS pc nC x.2 = S ∧ ordQ q k x.2 = o).eq_empty_or_nonempty with h | ⟨x0, hx0⟩
    · rw [h, card_empty]; exact Nat.zero_le _
    obtain ⟨hx0P, hx0S, hx0o⟩ := mem_filter.1 hx0
    obtain ⟨l0, hl0, rfl⟩ := mem_image.1 hx0P
    set m0 := n l0 / q k ^ (n l0).factorization (q k)
    have hle := hmult k hk m0
    rw [hkey l0 hl0] at hx0S
    simp only at hx0S
    rw [if_neg (by rw [hx0S]; exact hS0), hx0S] at hle
    refine le_trans (card_le_card_of_injOn (fun x => x.1) ?_ ?_) hle
    · intro x hx
      obtain ⟨hxP, hxS, hxo⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hxP
      refine mem_coe.2 (mem_image.2 ⟨l, mem_filter.2 ⟨(hmem l hl).1, (hmem l hl).2.1, ?_⟩, ?_⟩)
      · rw [hkey l hl] at hxS hxo
        rw [hkey l0 hl0] at hx0o
        exact ordCompl_eq_of pc nC n I hn hpc hcore1 hprimes (hmem l hl).1 (hmem l0 hl0).1
          (hmem l hl).2.1 (hmem l0 hl0).2.1 (hxS.trans hx0S.symm)
          (fun i hi => by rw [← hord_l l hl i hi, ← hord_l l0 hl0 i hi]; simp only at hxo hx0o; rw [hxo, hx0o])
      · rw [hkey l hl]
    · intro x hx y hy hxy
      obtain ⟨hxP, hxS, hxo⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨hyP, hyS, hyo⟩ := mem_filter.1 (mem_coe.1 hy)
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hxP
      obtain ⟨l', hl', rfl⟩ := mem_image.1 hyP
      have e1 := hkey l hl
      have e2 := hkey l' hl'
      rw [e1, e2] at hxy ⊢
      rw [e1] at hxS hxo
      rw [e2] at hyS hyo
      simp only at hxy hxS hyS hxo hyo
      rw [hxy, ordCompl_eq_of pc nC n I hn hpc hcore1 hprimes (hmem l hl).1 (hmem l' hl').1
        (hmem l hl).2.1 (hmem l' hl').2.1 (hxS.trans hyS.symm)
        (fun i hi => by rw [← hord_l l hl i hi, ← hord_l l' hl' i hi, hxo, hyo])]
  · -- empty core part
    intro o
    rcases (Pk.filter fun x => cS pc nC x.2 = ∅ ∧ ordQ q k x.2 = o).eq_empty_or_nonempty with h | ⟨x0, hx0⟩
    · rw [h, card_empty]; exact Nat.zero_le _
    obtain ⟨hx0P, hx0S, hx0o⟩ := mem_filter.1 hx0
    obtain ⟨l0, hl0, rfl⟩ := mem_image.1 hx0P
    set m0 := n l0 / q k ^ (n l0).factorization (q k)
    have hle := hmult k hk m0
    rw [hkey l0 hl0] at hx0S
    simp only at hx0S
    rw [if_pos hx0S] at hle
    refine le_trans (card_le_card_of_injOn (fun x => x.1) ?_ ?_) hle
    · intro x hx
      obtain ⟨hxP, hxS, hxo⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hxP
      refine mem_coe.2 (mem_image.2 ⟨l, mem_filter.2 ⟨(hmem l hl).1, (hmem l hl).2.1, ?_⟩, ?_⟩)
      · rw [hkey l hl] at hxS hxo
        rw [hkey l0 hl0] at hx0o
        exact ordCompl_eq_of pc nC n I hn hpc hcore1 hprimes (hmem l hl).1 (hmem l0 hl0).1
          (hmem l hl).2.1 (hmem l0 hl0).2.1 (hxS.trans hx0S.symm)
          (fun i hi => by rw [← hord_l l hl i hi, ← hord_l l0 hl0 i hi]; simp only at hxo hx0o; rw [hxo, hx0o])
      · rw [hkey l hl]
    · intro x hx y hy hxy
      obtain ⟨hxP, hxS, hxo⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨hyP, hyS, hyo⟩ := mem_filter.1 (mem_coe.1 hy)
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hxP
      obtain ⟨l', hl', rfl⟩ := mem_image.1 hyP
      have e1 := hkey l hl
      have e2 := hkey l' hl'
      rw [e1, e2] at hxy ⊢
      rw [e1] at hxS hxo
      rw [e2] at hyS hyo
      simp only at hxy hxS hyS hxo hyo
      rw [hxy, ordCompl_eq_of pc nC n I hn hpc hcore1 hprimes (hmem l hl).1 (hmem l' hl').1
        (hmem l hl).2.1 (hmem l' hl').2.1 (hxS.trans hyS.symm)
        (fun i hi => by rw [← hord_l l hl i hi, ← hord_l l' hl' i hi, hxo, hyo])]
  -- every key is eligible
  have hall : Pk.filter (Eligible (fun x => cS pc nC x.2) (fun x => ordQ q k x.2) (Xq q k β) βc) = Pk := by
    apply filter_true_of_mem
    intro x hx
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hx
    obtain ⟨hlI, -, hβ, hβc'⟩ := hmem l hl
    rw [hkey l hl]
    refine ⟨fun p => ?_, fun c hc => ?_⟩
    · simp only
      rw [ordQ_fact hqP hk.le]
      unfold Xq
      apply sum_le_sum
      intro j hj
      split_ifs
      · rw [fact_ordCompl_ne _ (fun h => by
          have := hqinj j (by simp at hj; omega) k hk h; simp at hj; omega)]
        exact hβ j (by simpa using hj)
      · exact le_rfl
    · simp only at hc
      rw [hcSl l hl] at hc
      have := hβc' c hc
      have := hβc c
      omega
  rw [hall] at henv
  -- the product over the stage primes
  have hprod : ∏ p ∈ (range k).image q, (1 + Xq q k β p) = ∏ i ∈ range k, (1 + β i) := by
    rw [prod_image fun i hi j hj h => hqinj i (by simp at hi; omega) j (by simp at hj; omega) h]
    exact prod_congr rfl fun i hi => by rw [Xq_eq hqinj hk.le β (mem_range.1 hi)]
  rw [hprod] at henv
  have hc : (Pk.card : ℝ) ≤ (((1 + ∑ S ∈ (range nC).powerset.erase ∅, mult S * ∏ c ∈ S, βc c) *
      ∏ i ∈ range k, (1 + β i) : ℕ) : ℝ) := by exact_mod_cast henv
  refine hc.trans (le_of_eq ?_)
  unfold Hr
  push_cast
  rfl

/-- **`GridHyp` from list multiplicities.** The hypotheses of `gridHyp_of`, with the count replaced
by `hcore1`, `hprimes` and the multiplicity bound `hmult`, and `parts` all nonempty sets of core
positions. -/
theorem gridHyp_of_mult (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)]
    [∀ i, Nonempty (Rc i)] (cres : (i : ℕ) → Rc i → ℕ) (e : ℕ → ℕ) [∀ k, NeZero (q k ^ e k)]
    (b : ι → ℤ) (P t R : ℕ → ℕ) (mult : Finset ℕ → ℕ)
    (hcov : CoversFam I n b) (hn : ∀ l ∈ I, n l ≠ 0)
    (hpc : ∀ i < nC, (pc i).Prime) (hpcinj : ∀ i < nC, ∀ j < nC, pc i = pc j → i = j)
    (hcres : ∀ i < nC, ∀ r r' : Rc i, cres i r % pc i = cres i r' % pc i → r = r')
    (hq2 : ∀ k, 2 ≤ q k) (hqP : ∀ k < K, (q k).Prime)
    (hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k) (hcs : ∀ k < K, ∀ i < nC, q k ≠ pc i)
    (hexp : ∀ l ∈ I, ∀ k < K, (n l).factorization (q k) ≤ e k)
    (htag : ∀ l ∈ I, ∀ l' ∈ I, tag l = tag l' → n l = n l' → l = l')
    (hP : ∀ i, P i = q i ∨ P i + 1 = q i) (ht : ∀ i, t i ≤ P i) (hexp1 : ∀ i, q i = P i → e i ≤ 1)
    (hR : ∀ i, e i + 1 ≤ 2 ^ R i)
    (hcore1 : ∀ l ∈ I, ∀ i < nC, (n l).factorization (pc i) ≤ 1)
    (hprimes : ∀ l ∈ I, ∀ p ∈ (n l).primeFactors, (∃ i < nC, pc i = p) ∨ ∃ i < K, q i = p)
    (hmult : ∀ k < K, ∀ m : ℕ,
      ((I.filter fun l => stg q K (n l) = some k ∧ n l / q k ^ (n l).factorization (q k) = m).image
        tag).card ≤ if cS pc nC m = ∅ then 1 else mult (cS pc nC m)) :
    GridHyp Rc (Yq q e) nC K I (cls Rc pc cres nC q e K n b) q e P t R (keyOf q K tag n)
      (Acore Rc pc cres n b) (cpart pc nC n) ((range nC).powerset.erase ∅) mult :=
  gridHyp_of Rc pc cres nC q e K n b tag I P t R _ mult hcov hn hpc hpcinj hcres hq2 hqP hqinj hcs
    hexp htag hP ht hexp1 hR
    (fun _ hS => (mem_powerset.1 (mem_of_mem_erase hS)))
    (count_of pc nC n I tag mult hn hpc hqP hqinj hcs hcore1 hprimes hmult)

/-- **The grid criterion for the constructed slice, from list multiplicities.** -/
theorem grid_criterion_of_mult (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)]
    [∀ i, Nonempty (Rc i)] (cres : (i : ℕ) → Rc i → ℕ) (e : ℕ → ℕ) [∀ k, NeZero (q k ^ e k)]
    (b : ι → ℤ) (P t R : ℕ → ℕ) (mult : Finset ℕ → ℕ)
    (hcov : CoversFam I n b) (hn : ∀ l ∈ I, n l ≠ 0)
    (hpc : ∀ i < nC, (pc i).Prime) (hpcinj : ∀ i < nC, ∀ j < nC, pc i = pc j → i = j)
    (hcres : ∀ i < nC, ∀ r r' : Rc i, cres i r % pc i = cres i r' % pc i → r = r')
    (hq2 : ∀ k, 2 ≤ q k) (hqP : ∀ k < K, (q k).Prime)
    (hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k) (hcs : ∀ k < K, ∀ i < nC, q k ≠ pc i)
    (hexp : ∀ l ∈ I, ∀ k < K, (n l).factorization (q k) ≤ e k)
    (htag : ∀ l ∈ I, ∀ l' ∈ I, tag l = tag l' → n l = n l' → l = l')
    (hP : ∀ i, P i = q i ∨ P i + 1 = q i) (ht : ∀ i, t i ≤ P i) (hexp1 : ∀ i, q i = P i → e i ≤ 1)
    (hR : ∀ i, e i + 1 ≤ 2 ^ R i)
    (hcore1 : ∀ l ∈ I, ∀ i < nC, (n l).factorization (pc i) ≤ 1)
    (hprimes : ∀ l ∈ I, ∀ p ∈ (n l).primeFactors, (∃ i < nC, pc i = p) ∨ ∃ i < K, q i = p)
    (hmult : ∀ k < K, ∀ m : ℕ,
      ((I.filter fun l => stg q K (n l) = some k ∧ n l / q k ^ (n l).factorization (q k) = m).image
        tag).card ≤ if cS pc nC m = ∅ then 1 else mult (cS pc nC m)) :
    1 ≤ coreMass (mCore Rc nC) I (cls Rc pc cres nC q e K n b) +
      ∑ k ∈ range K, stageCost Rc nC q P t R ((range nC).powerset.erase ∅) mult k :=
  grid_criterion (gridHyp_of_mult pc nC n I tag Rc cres e b P t R mult hcov hn hpc hpcinj hcres hq2
    hqP hqinj hcs hexp htag hP ht hexp1 hR hcore1 hprimes hmult)

end count

end CaseInst

end NDCS
