/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 5: the count with caps (`GridCapHyp.count_cap`) for the constructed slice

`NDCS/CaseInstCount.lean` (`count_of`) proves the uncapped count `H ∏ (1 + X_i)` for the slice built
from a covering family by `NDCS/CaseInstGeneric.lean`. This file proves the **capped** count of the
paper (Section 5, "put `R = ∑ z_S` … and `M = H 2^{J'} - R` … if a capped part is present at this
stage, add …"), i.e. the field `count_cap` of `GridCase.GridCapHyp`, for the same construction, with
an explicit presence set:

* `presOf S`: the stages `k < K` at which some class at stage `k` has a remaining factor (the modulus
  with its `q_k`-part removed) with core part `S` and **no earlier stage prime** (`ordQ = 1`). Under
  `hcore1`, `hprimes` this remaining factor is `∏_{i ∈ S} pc_i`, i.e. the class is `(∏ S) q_k^e`: the
  part `S` occurs *alone* with the outside prime `q_k` (paper: "the distinct outside primes `q` for
  which a modulus with exactly that core part and outside factor `q^b` occurs").
* `count_cap_of`: under exactly the hypotheses of `count_of` and `Kc ⊆ parts`, the count of keys at
  stage `k` is at most `H ∏ (1 + β_i) - R + ∑_{S ∈ Kc, k ∈ presOf S} z_S`.
* `presOf_sub`: `presOf S ⊆ range K` (the field `pres_sub`).
* `presOf_card`: `|presOf S| ≤ |Q|` for any set `Q` of primes containing every outside prime `q_k`
  of a present stage (the field `pres_card` once `Q` is identified with the paper's alone primes;
  `NDCS/Inst35Case.lean` does this for the `3,5` grids with `Q = Assembly.alone D m`).

The proof is the proof of `count_of` with `NDCS.envelope` replaced by `Inst35.envelope_cap`.
-/
import NDCS.CaseInstCount
import NDCS.Inst35Env

namespace NDCS

namespace Inst35

open Finset Slice GridCase CaseInst

set_option linter.unusedSectionVars false

section count

variable (pc : ℕ → ℕ) (nC : ℕ) (q : ℕ → ℕ) (K : ℕ)
variable {ι : Type*} (n : ι → ℕ) (I : Finset ι)

open Classical in
/-- The stages at which the core part `S` occurs alone with the stage prime: some class at stage `k`
has remaining factor with core part `S` and no earlier stage prime. -/
noncomputable def presOf (S : Finset ℕ) : Finset ℕ :=
  (range K).filter fun k => ∃ l ∈ I, stg q K (n l) = some k ∧
    cS pc nC (n l / q k ^ (n l).factorization (q k)) = S ∧
    ordQ q k (n l / q k ^ (n l).factorization (q k)) = 1

theorem presOf_sub (S : Finset ℕ) : presOf pc nC q K n I S ⊆ range K := filter_subset _ _

/-- **The cap count.** If every stage prime `q_k` of a stage at which `S` is present lies in `Q`
(and the stage primes are injective), then `S` is present at no more than `|Q|` stages. -/
theorem presOf_card (S : Finset ℕ) (Q : Finset ℕ) (hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k)
    (hQ : ∀ k ∈ presOf pc nC q K n I S, q k ∈ Q) :
    (presOf pc nC q K n I S).card ≤ Q.card := by
  refine card_le_card_of_injOn q (fun k hk => hQ k hk) ?_
  intro j hj k hk h
  exact hqinj j (mem_range.1 (presOf_sub pc nC q K n I S (mem_coe.1 hj))) k
    (mem_range.1 (presOf_sub pc nC q K n I S (mem_coe.1 hk))) h

variable {q K}
variable {τ : Type*} [DecidableEq τ] (tag : ι → τ)

/-- **The count with caps for the constructed slice** (the field `count_cap` of
`GridCase.GridCapHyp`, with `parts` all nonempty sets of core positions and `pres = presOf`). -/
theorem count_cap_of (mult : Finset ℕ → ℕ) (Kc : Finset (Finset ℕ))
    (hKc : Kc ⊆ (range nC).powerset.erase ∅)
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
          ∏ i ∈ range k, (1 + (β i : ℝ)) - Rcap Kc mult (fun c => (βc c : ℝ)) +
          ∑ S ∈ Kc.filter (fun S => k ∈ presOf pc nC q K n I S),
            zS mult (fun c => (βc c : ℝ)) S := by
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
  set Ab := Kc.filter (fun S => k ∉ presOf pc nC q K n I S) with hAb_def
  have henv := envelope_cap Pk (fun x => cS pc nC x.2) (fun x => ordQ q k x.2) (range nC)
    ((range k).image q) (Xq q k β) βc mult Ab ((filter_subset _ _).trans hKc) hβc
    (fun x _ => filter_subset _ _)
    (fun x _ => ⟨ordQ_ne_zero hqP hk.le _, ordQ_primeFactors hqP hk.le _⟩)
    ?_ ?_ ?_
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
  · -- absent capped parts do not occur alone
    intro x hx hxAb hx1
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hx
    rw [hkey l hl] at hxAb hx1
    simp only at hxAb hx1
    obtain ⟨-, hnot⟩ := mem_filter.1 hxAb
    apply hnot
    exact mem_filter.2 ⟨mem_range.2 hk, l, (hmem l hl).1, (hmem l hl).2.1, rfl, hx1⟩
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
  have hc : ((Pk.card + ∑ S ∈ Ab, mult S * ∏ c ∈ S, βc c : ℕ) : ℝ) ≤
      (((1 + ∑ S ∈ (range nC).powerset.erase ∅, mult S * ∏ c ∈ S, βc c) *
      ∏ i ∈ range k, (1 + β i) : ℕ) : ℝ) := by exact_mod_cast henv
  push_cast at hc
  have hR : Rcap Kc mult (fun c => (βc c : ℝ)) =
      ∑ S ∈ Kc.filter (fun S => k ∈ presOf pc nC q K n I S), zS mult (fun c => (βc c : ℝ)) S +
      ∑ S ∈ Ab, zS mult (fun c => (βc c : ℝ)) S := by
    unfold Rcap
    rw [hAb_def, sum_filter_add_sum_filter_not]
  rw [hR]
  unfold Hr
  unfold zS
  linarith


end count

end Inst35

end NDCS
