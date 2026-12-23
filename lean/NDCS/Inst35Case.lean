/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 3.2: the case-specific hypotheses of the `3,5` grids (`35a*`, `35c*`)

Paper, Section 3.2 ("A single 3 and doubled 5 on the odd side"): "All doubled moduli contain `5`.
The remaining `3,5` grid has sizes `2,3`. Use parts `3,5,15` in that order. Let `a,b,c` count outside
primes occurring alone with those parts." In case `35a` ("No class modulo 15") the multiplicities are
`(1,2,2)` and the caps are given by `c`; in case `35c` ("Two classes modulo 15 at the same quinary
digit") the multiplicities are `(0,2,2)` and the caps are given by `b`.

This file proves, for the odd side of a normalized counterexample (`Assembly.ParityCtx`), the
hypotheses of the generic slice construction (`NDCS/CaseInstGeneric.lean`, `NDCS/CaseInstCount.lean`,
`NDCS/Inst35Count.lean`) that depend on the case. The family is the odd side itself:
index set `D.erase 2`, moduli `half d`, residues `b` (the parity residues), and the **list tag**
`d % 2` (first copies `d` odd, second copies `d` even). The core positions are `0 ↦ 3`, `1 ↦ 5`
(`pc35`); the core part with bit mask `i + 1` (`GridBridgeRows.pmask 2 i`) is `{0}` (part `3`),
`{1}` (part `5`), `{0,1}` (part `15`) for `i = 0, 1, 2`.

## Results

* `hn35`, `hcore1_35`, `htag35`, `hexp_small35`: moduli are nonzero; `3`, `5` occur to the first
  power at most; a list (tag) has distinct moduli; `7, 11, 13` occur to the first power at most
  (this is what `hexp1` of `gridHyp_of` needs for the primes with `P = q`).
* `hmult35a`, `hmult35c`: the multiplicity hypothesis `hmult` of `CaseInst.count_of` /
  `Inst35.count_cap_of` with `mult = multOf 2 [1,2,2]` resp. `multOf 2 [0,2,2]` (the certificate's
  weights). For `35a` this is "all doubled moduli contain `5`" (`C35Base`); for `35c` additionally
  "no part `3` alone can occur" (`Grid35.two15_no_part3`).
* `pres_alone35`: a stage at which the part `{0}`, `{1}` or `{0,1}` is present (`Inst35.presOf`) has
  its stage prime in `Assembly.alone D 3`, `alone D 5`, `alone D 15` respectively; hence
  `presOf_card_alone35`: `|presOf (pmask 2 i)| ≤ |alone D (3, 5, 15)|`.
* `counts35a`, `counts35c`: the counts `a ≤ 2, b ≤ 3, c ≤ a + 3(2-a), c ≤ b + 2(3-b)` resp.
  `b ≤ 2, c ≤ b + 2(2-b)` for the actual sets `alone D m` (from `Grid35.count35a`, `count35c`).
* `caps_35a0` … `caps_35a4`, `caps_35c0`, `caps_35c1`, `caps_35c2`: **the cap hypothesis of
  `GridBridge.activeCount_selOf`** for every capped part of the key, with the presence sets
  `presOf`: `∀ i ∈ capIdx weights caps, |presOf (pmask 2 i)| ≤ (caps.getD i none).getD 0`, with
  exactly the `weights` and `caps` of `total_bound_<key>` in `NDCS/GridChainKeys.lean`.

The stage primes `q 0, …, q (K-1)` are kept abstract (`Stages35`): distinct primes other than `3`
and `5` such that every other prime factor of a modulus is among them. In the certificate they are the
primes `7, 11, …` of `stagePrimes ++ stagesN ++ stagesJ ++ l₃` without the skipped `5`.
-/
import NDCS.Inst35Count
import NDCS.AssemblyC35
import NDCS.Grid35
import NDCS.GridBridgeRows

namespace NDCS

namespace Inst35

open Finset Assembly CaseInst GridBridge

set_option linter.unusedSectionVars false

/-! ## The data -/

/-- The core primes of the `3,5` grid: position `0` is `3`, position `1` is `5`. -/
def pc35 (i : ℕ) : ℕ := if i = 0 then 3 else 5

/-- The list tag of a class of the odd side: `1` for first copies (`d` odd), `0` for second copies. -/
def tag35 (d : ℕ) : ℕ := d % 2

/-- The stage primes of a `3,5` grid: distinct primes other than `3, 5` that contain every other prime
factor of a modulus of the odd side. -/
structure Stages35 (D : Finset ℕ) (q : ℕ → ℕ) (K : ℕ) : Prop where
  prime : ∀ k < K, (q k).Prime
  inj : ∀ j < K, ∀ k < K, q j = q k → j = k
  ne3 : ∀ k < K, q k ≠ 3
  ne5 : ∀ k < K, q k ≠ 5
  cover : ∀ d ∈ D.erase 2, ∀ p ∈ (half d).primeFactors, p = 3 ∨ p = 5 ∨ ∃ i < K, q i = p

variable {D : Finset ℕ} {a b : ℕ → ℤ} {q : ℕ → ℕ} {K : ℕ}

theorem pc35_prime : ∀ i < 2, (pc35 i).Prime := by
  intro i hi
  unfold pc35; split_ifs
  · exact Nat.prime_three
  · exact Nat.prime_five

theorem pc35_inj : ∀ i < 2, ∀ j < 2, pc35 i = pc35 j → i = j := by
  intro i hi j hj h
  unfold pc35 at h; split_ifs at h <;> omega

theorem Stages35.hcs (hS : Stages35 D q K) : ∀ k < K, ∀ i < 2, q k ≠ pc35 i := by
  intro k hk i _
  unfold pc35; split_ifs
  · exact hS.ne3 k hk
  · exact hS.ne5 k hk

theorem Stages35.hprimes (hS : Stages35 D q K) : ∀ l ∈ D.erase 2, ∀ p ∈ (half l).primeFactors,
    (∃ i < 2, pc35 i = p) ∨ ∃ i < K, q i = p := by
  intro l hl p hp
  rcases hS.cover l hl p hp with h | h | h
  · exact Or.inl ⟨0, by norm_num, by simp [pc35, h]⟩
  · exact Or.inl ⟨1, by norm_num, by simp [pc35, h]⟩
  · exact Or.inr h

/-! ## Elementary facts on the odd side -/

theorem half_pos_of (hP : ParityCtx D a b) {d : ℕ} (hd : d ∈ D.erase 2) :
    ¬ 2 ∣ half d ∧ 1 < half d := by
  obtain ⟨hd2, hdD⟩ := mem_erase.1 hd
  exact half_odd_gt d (hP.counter.gt d hdD) hd2 (hP.counter.not4 d hdD)

theorem hn35 (hP : ParityCtx D a b) : ∀ l ∈ D.erase 2, half l ≠ 0 := fun l hl => by
  have := (half_pos_of hP hl).2; omega

/-- A prime of `sixPrimes` occurs in `half d` to the first power at most. -/
theorem fact_le_one_six (hP : ParityCtx D a b) {d p : ℕ} (hd : d ∈ D.erase 2) (hp : p ∈ sixPrimes) :
    (half d).factorization p ≤ 1 := by
  by_contra h
  push Not at h
  have hpp : p.Prime := by
    simp only [sixPrimes, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h2 : p ^ 2 ∣ half d :=
    (hpp.pow_dvd_iff_le_factorization (hn35 hP d hd)).2 (by omega)
  exact hP.counter.sq p hp d (mem_erase.1 hd).2 (h2.trans (half_dvd d))

theorem hcore1_35 (hP : ParityCtx D a b) :
    ∀ l ∈ D.erase 2, ∀ i < 2, (half l).factorization (pc35 i) ≤ 1 := by
  intro l hl i _
  apply fact_le_one_six hP hl
  unfold pc35; split_ifs <;> simp [sixPrimes]

/-- `7, 11, 13` occur to the first power at most (needed for `e ≤ 1` where `P = q`). -/
theorem hexp_small35 (hP : ParityCtx D a b) {l : ℕ} (hl : l ∈ D.erase 2) {p : ℕ}
    (hp : p = 7 ∨ p = 11 ∨ p = 13) : (half l).factorization p ≤ 1 := by
  apply fact_le_one_six hP hl
  rcases hp with rfl | rfl | rfl <;> simp [sixPrimes]

theorem htag35 : ∀ l ∈ D.erase 2, ∀ l' ∈ D.erase 2, tag35 l = tag35 l' → half l = half l' →
    l = l' := by
  intro l _ l' _ ht hh
  unfold tag35 at ht
  unfold half at hh
  split_ifs at hh with h1 h2 h2 <;> omega

/-! ## The multiplicities -/

/-- The remaining factor at a stage prime `q ∉ {5}` keeps the divisibility by `5`. -/
theorem five_dvd_rem {N Q : ℕ} (hN : N ≠ 0) (hQ : Q ≠ 5) (h5 : 5 ∣ N) :
    5 ∣ N / Q ^ N.factorization Q := by
  rw [Nat.prime_five.dvd_iff_one_le_factorization (Nat.ordCompl_pos _ hN).ne',
    fact_ordCompl_ne (q := fun _ => Q) (k := 0) N (Ne.symm hQ)]
  exact (Nat.prime_five.dvd_iff_one_le_factorization hN).1 h5

theorem three_dvd_of_rem {N Q m : ℕ} (hm : N / Q ^ N.factorization Q = m) (h3 : 3 ∣ m) :
    3 ∣ N := by
  rw [← hm] at h3
  exact h3.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd N Q))

theorem five_dvd_of_rem {N Q m : ℕ} (hm : N / Q ^ N.factorization Q = m) (h5 : 5 ∣ m) :
    5 ∣ N := by
  rw [← hm] at h5
  exact h5.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd N Q))

theorem cS35_eq (m : ℕ) : cS pc35 2 m =
    (if 3 ∣ m then {0} else ∅) ∪ (if 5 ∣ m then {1} else ∅) := by
  ext i
  simp only [cS, mem_filter, mem_range, mem_union]
  constructor
  · rintro ⟨hi, hd⟩
    interval_cases i
    · left; simp only [pc35, if_true] at hd; simp [hd]
    · right; simp only [pc35, show (1 : ℕ) ≠ 0 by norm_num, if_false] at hd; simp [hd]
  · rintro (h | h)
    · split_ifs at h with h3
      · simp only [mem_singleton] at h; subst h; exact ⟨by norm_num, by simpa [pc35] using h3⟩
      · simp at h
    · split_ifs at h with h5
      · simp only [mem_singleton] at h; subst h; exact ⟨by norm_num, by simpa [pc35] using h5⟩
      · simp at h

/-- The tags are `0` and `1`. -/
theorem card_image_tag_le (s : Finset ℕ) : (s.image tag35).card ≤ 2 := by
  have : s.image tag35 ⊆ {0, 1} := by
    intro x hx
    obtain ⟨d, -, rfl⟩ := mem_image.1 hx
    simp only [tag35, mem_insert, mem_singleton]; omega
  exact (card_le_card this).trans (by decide)

/-- Without the prime `5` in the remaining factor, only first copies occur (all doubled moduli
contain `5`). -/
theorem card_image_tag_le_one (hbase : C35Base D) (hS : Stages35 D q K)
    (hP : ParityCtx D a b) {k m : ℕ} (hk : k < K) (h5 : ¬ 5 ∣ m) :
    (((D.erase 2).filter fun l => stg q K (half l) = some k ∧
        half l / q k ^ (half l).factorization (q k) = m).image tag35).card ≤ 1 := by
  have : ((D.erase 2).filter fun l => stg q K (half l) = some k ∧
      half l / q k ^ (half l).factorization (q k) = m).image tag35 ⊆ {1} := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
    obtain ⟨hdE, -, hm⟩ := mem_filter.1 hd
    simp only [tag35, mem_singleton]
    by_contra hodd
    have h2 : 2 ∣ d := by omega
    have h5d := hbase.2.2.2 d hdE h2
    exact h5 (hm ▸ five_dvd_rem (hn35 hP d hdE) (hS.ne5 k hk) h5d)
  exact (card_le_card this).trans (by simp)

/-- **`hmult` for `35a`** (multiplicities `(1,2,2)`). -/
theorem hmult35a (hP : ParityCtx D a b) (hbase : C35Base D) (hS : Stages35 D q K) :
    ∀ k < K, ∀ m : ℕ,
      (((D.erase 2).filter fun l => stg q K (half l) = some k ∧
          half l / q k ^ (half l).factorization (q k) = m).image tag35).card ≤
        if cS pc35 2 m = ∅ then 1 else GridBridge.multOf 2 [1, 2, 2] (cS pc35 2 m) := by
  intro k hk m
  rw [cS35_eq]
  by_cases h5 : 5 ∣ m
  · refine (card_image_tag_le _).trans ?_
    by_cases h3 : 3 ∣ m
    · rw [if_pos h3, if_pos h5]; decide
    · rw [if_neg h3, if_pos h5]; decide
  · refine (card_image_tag_le_one hbase hS hP hk h5).trans ?_
    by_cases h3 : 3 ∣ m
    · rw [if_pos h3, if_neg h5]; decide
    · rw [if_neg h3, if_neg h5]; decide

/-! ## The case `35c`: no part `3` alone -/

theorem odd_side_nd (hP : ParityCtx D a b) : IsNDFam (D.erase 2) half b :=
  (parity_family D a hP.counter.ndcs b hP.parity).1

theorem mem3 (hP : ParityCtx D a b) : (3 : ℕ) ∈ D.erase 2 :=
  mem_erase.2 ⟨by norm_num, hP.counter.mem_of_le5 Nat.prime_three (by norm_num)⟩

theorem mem5 (hbase : C35Base D) : (5 : ℕ) ∈ D.erase 2 := mem_erase.2 ⟨by norm_num, hbase.2.1⟩

theorem mem10 (hbase : C35Base D) : (10 : ℕ) ∈ D.erase 2 :=
  mem_erase.2 ⟨by norm_num, hbase.2.2.1⟩

/-- **`hmult` for `35c`** (multiplicities `(0,2,2)`): with two classes modulo `15` at the same
quinary digit no class at a stage has a remaining factor with core part `{3}`. -/
theorem hmult35c (hP : ParityCtx D a b) (h : C35c D b) (hS : Stages35 D q K) :
    ∀ k < K, ∀ m : ℕ,
      (((D.erase 2).filter fun l => stg q K (half l) = some k ∧
          half l / q k ^ (half l).factorization (q k) = m).image tag35).card ≤
        if cS pc35 2 m = ∅ then 1 else GridBridge.multOf 2 [0, 2, 2] (cS pc35 2 m) := by
  intro k hk m
  obtain ⟨hbase, h15, h30, h1530⟩ := h
  rw [cS35_eq]
  by_cases h5 : 5 ∣ m
  · refine (card_image_tag_le _).trans ?_
    by_cases h3 : 3 ∣ m
    · rw [if_pos h3, if_pos h5]; decide
    · rw [if_neg h3, if_pos h5]; decide
  · by_cases h3 : 3 ∣ m
    · -- no such class
      rw [if_pos h3, if_neg h5]
      have hempty : ((D.erase 2).filter fun l => stg q K (half l) = some k ∧
          half l / q k ^ (half l).factorization (q k) = m) = ∅ := by
        apply filter_eq_empty_iff.2
        rintro l hl ⟨hst, hm⟩
        have h3l := three_dvd_of_rem hm h3
        have h5l : ¬ 5 ∣ half l := fun h5l =>
          h5 (hm ▸ five_dvd_rem (hn35 hP l hl) (hS.ne5 k hk) h5l)
        have hl3 : l ≠ 3 := by
          rintro rfl
          have hqd := (stg_spec q K hst).2
          have h33 : half 3 = 3 := by decide
          rw [h33] at hqd
          rcases (Nat.dvd_prime Nat.prime_three).1 hqd with h1 | h1
          · exact (hS.prime k hk).one_lt.ne' h1
          · exact hS.ne3 k hk h1
        exact two15_no_part3 (odd_side_nd hP) (mem3 hP) (by decide)
          (mem_erase.2 ⟨by norm_num, h15⟩) (by decide) (mem_erase.2 ⟨by norm_num, h30⟩)
          (by decide) (by norm_num) h1530 l hl hl3 h3l h5l
      rw [hempty, image_empty, card_empty]; decide
    · refine (card_image_tag_le_one hbase hS hP hk h5).trans ?_
      rw [if_neg h3, if_neg h5]; decide

/-! ## Presence of a part and the alone primes -/

theorem fact15 (p : ℕ) : (15 : ℕ).factorization p =
    (if p = 3 then 1 else 0) + (if p = 5 then 1 else 0) := by
  rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.prime_three.factorization, Nat.prime_five.factorization, Finsupp.add_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> omega

/-- **A present part is a part alone with the stage prime.** If the core part `S` is present at the
stage `k`, then the remaining factor `m` (a divisor of `15` with core part `S`) occurs alone with
`q_k`: `q_k ∈ alone D m`. -/
theorem pres_alone35 (hP : ParityCtx D a b) (hS : Stages35 D q K) {S : Finset ℕ} {k : ℕ}
    (hk : k ∈ presOf pc35 2 q K half (D.erase 2) S) :
    ∃ m, cS pc35 2 m = S ∧ m ∣ 15 ∧ q k ∈ alone D m := by
  classical
  obtain ⟨hkK, l, hl, hst, hcS, hord⟩ := mem_filter.1 hk
  have hkK := mem_range.1 hkK
  set m := half l / q k ^ (half l).factorization (q k) with hm_def
  have hl0 := hn35 hP l hl
  have hm0 : m ≠ 0 := (Nat.ordCompl_pos _ hl0).ne'
  have hqk := hS.prime k hkK
  refine ⟨m, hcS, ?_, ?_⟩
  · rw [← Nat.factorization_le_iff_dvd hm0 (by norm_num)]
    intro p
    rw [fact15]
    by_cases hpk : p = q k
    · subst hpk
      rw [hm_def, Nat.factorization_ordCompl, Finsupp.erase_same]
      exact Nat.zero_le _
    rw [hm_def, fact_ordCompl_ne (q := q) (k := k) _ hpk]
    by_cases hpf : p ∈ (half l).primeFactors
    · rcases hS.cover l hl p hpf with rfl | rfl | ⟨i, hi, rfl⟩
      · have := fact_le_one_six hP hl (p := 3) (by simp [sixPrimes]); simp; omega
      · have := fact_le_one_six hP hl (p := 5) (by simp [sixPrimes]); simp; omega
      · have hik := stg_max q K hst hi (Nat.dvd_of_mem_primeFactors hpf)
        rcases lt_or_eq_of_le hik with hik | rfl
        · have h1 := ordQ_fact_q hS.prime hS.inj hkK.le m hik
          rw [hord, Nat.factorization_one, Finsupp.zero_apply, hm_def,
            fact_ordCompl_ne (q := q) (k := k) _ hpk] at h1
          rw [← h1]; exact Nat.zero_le _
        · exact absurd rfl hpk
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpf
      rw [hpf]; exact Nat.zero_le _
  · have hqd := (stg_spec q K hst).2
    have hodd := (half_pos_of hP hl).1
    have hq7 : 7 ≤ q k := by
      have h2 : q k ≠ 2 := fun h => hodd (h ▸ hqd)
      have h3 := hS.ne3 k hkK
      have h5 := hS.ne5 k hkK
      have h4 : q k ≠ 4 := fun h => by have := hqk; rw [h] at this; norm_num at this
      have h6 : q k ≠ 6 := fun h => by have := hqk; rw [h] at this; norm_num at this
      have := hqk.two_le
      omega
    unfold alone
    simp only [Finset.mem_filter]
    refine ⟨mem_biUnion.2 ⟨l, hl, Nat.mem_primeFactors.2 ⟨hqk, hqd, hl0⟩⟩, hq7,
      l, hl, (half l).factorization (q k), ?_, ?_⟩
    · exact (hqk.dvd_iff_one_le_factorization hl0).1 hqd
    · rw [hm_def, mul_comm]
      exact (Nat.ordProj_mul_ordCompl_eq_self (half l) (q k)).symm

theorem divisors15 {m : ℕ} (h : m ∣ 15) : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 15 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases m <;> omega

/-- The presence counts: at most `|alone D 3|`, `|alone D 5|`, `|alone D 15|` stages. -/
theorem presOf_card_alone35 (hP : ParityCtx D a b) (hS : Stages35 D q K) :
    (presOf pc35 2 q K half (D.erase 2) {0}).card ≤ (alone D 3).card ∧
    (presOf pc35 2 q K half (D.erase 2) {1}).card ≤ (alone D 5).card ∧
    (presOf pc35 2 q K half (D.erase 2) {0, 1}).card ≤ (alone D 15).card := by
  have key : ∀ (S : Finset ℕ) (c : ℕ), (∀ m, m ∣ 15 → cS pc35 2 m = S → m = c) →
      (presOf pc35 2 q K half (D.erase 2) S).card ≤ (alone D c).card := by
    intro S c hc
    apply presOf_card pc35 2 q K half (D.erase 2) S (alone D c) hS.inj
    intro k hk
    obtain ⟨m, hmS, hm15, hmem⟩ := pres_alone35 hP hS hk
    rwa [hc m hm15 hmS] at hmem
  have e1 : cS pc35 2 1 = ∅ := by rw [cS35_eq]; decide
  have e3 : cS pc35 2 3 = {0} := by rw [cS35_eq]; decide
  have e5 : cS pc35 2 5 = {1} := by rw [cS35_eq]; decide
  have e15 : cS pc35 2 15 = {0, 1} := by rw [cS35_eq]; decide
  refine ⟨key _ _ ?_, key _ _ ?_, key _ _ ?_⟩ <;>
  · intro m hm hS'
    rcases divisors15 hm with rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (rw [e1] at hS'; exact absurd hS' (by decide))
      | (rw [e3] at hS'; exact absurd hS' (by decide))
      | (rw [e5] at hS'; exact absurd hS' (by decide))
      | (rw [e15] at hS'; exact absurd hS' (by decide))

/-! ## The counts of Section 3.2 for the actual alone primes -/

theorem alone_part (m : ℕ) {r : ℕ} (hr : r ∈ alone D m) :
    ∃ i ∈ D.erase 2, PartAt m r (half i) := by
  unfold alone at hr
  simp only [Finset.mem_filter] at hr
  obtain ⟨hU, h7, d, hd, e, he, hde⟩ := hr
  obtain ⟨d', -, hpf⟩ := mem_biUnion.1 hU
  have hp := Nat.prime_of_mem_primeFactors hpf
  exact ⟨d, hd, hp, by omega, by omega, e, he, hde⟩

/-- `a ≤ 2, b ≤ 3, c ≤ a + 3(2-a), c ≤ b + 2(3-b)` for the alone primes of the parts `3, 5, 15`. -/
theorem counts35a (hP : ParityCtx D a b) (hbase : C35Base D) :
    (alone D 3).card ≤ 2 ∧ (alone D 5).card ≤ 3 ∧
      (alone D 15).card ≤ (alone D 3).card + 3 * (2 - (alone D 3).card) ∧
      (alone D 15).card ≤ (alone D 5).card + 2 * (3 - (alone D 5).card) :=
  count35a (odd_side_nd hP) (mem3 hP) (by decide) (mem5 hbase) (by decide) (mem10 hbase)
    (by decide) (by norm_num) _ _ _ (fun r hr => alone_part 3 hr) (fun r hr => alone_part 5 hr)
    (fun r hr => alone_part 15 hr)

/-- `b ≤ 2, c ≤ b + 2(2-b)` with two classes modulo `15` at the same quinary digit. -/
theorem counts35c (hP : ParityCtx D a b) (h : C35c D b) :
    (alone D 5).card ≤ 2 ∧ (alone D 15).card ≤ (alone D 5).card + 2 * (2 - (alone D 5).card) := by
  obtain ⟨hbase, h15, h30, h1530⟩ := h
  exact count35c (odd_side_nd hP) (mem3 hP) (by decide) (mem5 hbase) (by decide) (mem10 hbase)
    (by decide) (by norm_num) (mem_erase.2 ⟨by norm_num, h15⟩) (by decide)
    (mem_erase.2 ⟨by norm_num, h30⟩) (by decide) (by norm_num) h1530 _ _
    (fun r hr => alone_part 5 hr) (fun r hr => alone_part 15 hr)

/-! ## The cap hypotheses of `activeCount_selOf`, per key -/

theorem pmask20 : GridBridge.pmask 2 0 = {0} := by decide
theorem pmask21 : GridBridge.pmask 2 1 = {1} := by decide
theorem pmask22 : GridBridge.pmask 2 2 = {0, 1} := by decide

/-- The generic form: caps `(c₃, c₅, c₁₅)` (an entry `none` is not capped). -/
theorem caps35_of (hP : ParityCtx D a b) (hS : Stages35 D q K) (weights : List ℕ)
    (o₃ o₅ o₁₅ : Option ℕ)
    (h₃ : ∀ c, o₃ = some c → (alone D 3).card ≤ c) (h₅ : ∀ c, o₅ = some c → (alone D 5).card ≤ c)
    (h₁₅ : ∀ c, o₁₅ = some c → (alone D 15).card ≤ c) :
    ∀ i ∈ GridBridge.capIdx weights [o₃, o₅, o₁₅],
      (presOf pc35 2 q K half (D.erase 2) (GridBridge.pmask 2 i)).card ≤
        (([o₃, o₅, o₁₅] : List (Option ℕ)).getD i none).getD 0 := by
  intro i hi
  obtain ⟨hp₃, hp₅, hp₁₅⟩ := presOf_card_alone35 hP hS
  simp only [GridBridge.capIdx, mem_filter, mem_range, GridBridge.capd] at hi
  obtain ⟨hi3, hsome⟩ := hi
  have hi3' : i < 3 := lt_of_lt_of_le hi3 (min_le_right _ _)
  interval_cases i
  · rw [pmask20]
    cases o₃ with
    | none => simp at hsome
    | some c => exact hp₃.trans (h₃ c rfl)
  · rw [pmask21]
    cases o₅ with
    | none => simp at hsome
    | some c => exact hp₅.trans (h₅ c rfl)
  · rw [pmask22]
    cases o₁₅ with
    | none => simp at hsome
    | some c => exact hp₁₅.trans (h₁₅ c rfl)

/-- Caps of `35a0` (`c ≥ 6`): `(0, 0, 6)`. -/
theorem caps_35a0 (hP : ParityCtx D a b) (h : C35a D) (hc : 6 ≤ (alone D 15).card)
    (hS : Stages35 D q K) :
    ∀ i ∈ GridBridge.capIdx [1, 2, 2] [some 0, some 0, some 6],
      (presOf pc35 2 q K half (D.erase 2) (GridBridge.pmask 2 i)).card ≤
        (([some 0, some 0, some 6] : List (Option ℕ)).getD i none).getD 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := counts35a hP h.1
  exact caps35_of hP hS _ _ _ _ (fun c hc' => by cases hc'; omega)
    (fun c hc' => by cases hc'; omega) (fun c hc' => by cases hc'; omega)

/-- Caps of `35a1` (`c = 5`): `(0, 1, 5)`. -/
theorem caps_35a1 (hP : ParityCtx D a b) (h : C35a D) (hc : (alone D 15).card = 5)
    (hS : Stages35 D q K) :
    ∀ i ∈ GridBridge.capIdx [1, 2, 2] [some 0, some 1, some 5],
      (presOf pc35 2 q K half (D.erase 2) (GridBridge.pmask 2 i)).card ≤
        (([some 0, some 1, some 5] : List (Option ℕ)).getD i none).getD 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := counts35a hP h.1
  exact caps35_of hP hS _ _ _ _ (fun c hc' => by cases hc'; omega)
    (fun c hc' => by cases hc'; omega) (fun c hc' => by cases hc'; omega)

/-- Caps of `35a2` (`c = 4`): `(1, 2, 4)`. -/
theorem caps_35a2 (hP : ParityCtx D a b) (h : C35a D) (hc : (alone D 15).card = 4)
    (hS : Stages35 D q K) :
    ∀ i ∈ GridBridge.capIdx [1, 2, 2] [some 1, some 2, some 4],
      (presOf pc35 2 q K half (D.erase 2) (GridBridge.pmask 2 i)).card ≤
        (([some 1, some 2, some 4] : List (Option ℕ)).getD i none).getD 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := counts35a hP h.1
  exact caps35_of hP hS _ _ _ _ (fun c hc' => by cases hc'; omega)
    (fun c hc' => by cases hc'; omega) (fun c hc' => by cases hc'; omega)

/-- Caps of `35a3` (`c = 3`): `(1, 3, 3)`. -/
theorem caps_35a3 (hP : ParityCtx D a b) (h : C35a D) (hc : (alone D 15).card = 3)
    (hS : Stages35 D q K) :
    ∀ i ∈ GridBridge.capIdx [1, 2, 2] [some 1, some 3, some 3],
      (presOf pc35 2 q K half (D.erase 2) (GridBridge.pmask 2 i)).card ≤
        (([some 1, some 3, some 3] : List (Option ℕ)).getD i none).getD 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := counts35a hP h.1
  exact caps35_of hP hS _ _ _ _ (fun c hc' => by cases hc'; omega)
    (fun c hc' => by cases hc'; omega) (fun c hc' => by cases hc'; omega)

/-- Caps of `35a4` (`c ≤ 2`): `(2, 3, 2)`. -/
theorem caps_35a4 (hP : ParityCtx D a b) (h : C35a D) (hc : (alone D 15).card ≤ 2)
    (hS : Stages35 D q K) :
    ∀ i ∈ GridBridge.capIdx [1, 2, 2] [some 2, some 3, some 2],
      (presOf pc35 2 q K half (D.erase 2) (GridBridge.pmask 2 i)).card ≤
        (([some 2, some 3, some 2] : List (Option ℕ)).getD i none).getD 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := counts35a hP h.1
  exact caps35_of hP hS _ _ _ _ (fun c hc' => by cases hc'; omega)
    (fun c hc' => by cases hc'; omega) (fun c hc' => by cases hc'; omega)

/-- Caps of `35c0` (`b = 0`): `(-, 0, 4)`. -/
theorem caps_35c0 (hP : ParityCtx D a b) (h : C35c D b) (hb : (alone D 5).card = 0)
    (hS : Stages35 D q K) :
    ∀ i ∈ GridBridge.capIdx [0, 2, 2] [none, some 0, some 4],
      (presOf pc35 2 q K half (D.erase 2) (GridBridge.pmask 2 i)).card ≤
        (([none, some 0, some 4] : List (Option ℕ)).getD i none).getD 0 := by
  obtain ⟨h1, h2⟩ := counts35c hP h
  exact caps35_of hP hS _ _ _ _ (fun c hc' => by cases hc')
    (fun c hc' => by cases hc'; omega) (fun c hc' => by cases hc'; omega)

/-- Caps of `35c1` (`b = 1`): `(-, 1, 3)`. -/
theorem caps_35c1 (hP : ParityCtx D a b) (h : C35c D b) (hb : (alone D 5).card = 1)
    (hS : Stages35 D q K) :
    ∀ i ∈ GridBridge.capIdx [0, 2, 2] [none, some 1, some 3],
      (presOf pc35 2 q K half (D.erase 2) (GridBridge.pmask 2 i)).card ≤
        (([none, some 1, some 3] : List (Option ℕ)).getD i none).getD 0 := by
  obtain ⟨h1, h2⟩ := counts35c hP h
  exact caps35_of hP hS _ _ _ _ (fun c hc' => by cases hc')
    (fun c hc' => by cases hc'; omega) (fun c hc' => by cases hc'; omega)

/-- Caps of `35c2` (`b ≥ 2`, hence `b = 2`): `(-, 2, 2)`. -/
theorem caps_35c2 (hP : ParityCtx D a b) (h : C35c D b) (hb : 2 ≤ (alone D 5).card)
    (hS : Stages35 D q K) :
    ∀ i ∈ GridBridge.capIdx [0, 2, 2] [none, some 2, some 2],
      (presOf pc35 2 q K half (D.erase 2) (GridBridge.pmask 2 i)).card ≤
        (([none, some 2, some 2] : List (Option ℕ)).getD i none).getD 0 := by
  obtain ⟨h1, h2⟩ := counts35c hP h
  exact caps35_of hP hS _ _ _ _ (fun c hc' => by cases hc')
    (fun c hc' => by cases hc'; omega) (fun c hc' => by cases hc'; omega)

end Inst35

end NDCS
