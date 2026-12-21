/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 3.2: a single `3` and a doubled `5` on the odd side

This file proves the structural (combinatorial) claims of Section 3.2 of the paper
(label `sec:35`). The numerical bounds that use them are not part of this file.

## Setting

After the parity restriction (`parity_restriction` in `NDCS/NormalForm.lean`) the odd side is an
indexed family `(I, n, b)` that is ND as an indexed family (`IsNDFam`). In the intended use
`I = D.erase 2`, `n = half` and `b` are the parity residues. In Section 3.2 the modulus `3` occurs
once (index `i₃`, `n i₃ = 3`) and the modulus `5` twice (indices `i₅ ≠ i₅'`, `n = 5`), so that the
remaining `3, 5` grid has two ternary and three quinary digits. A modulus has *part* `m ∈ {3, 5, 15}`
with *outside prime* `q` when it equals `m q^e` with `e ≥ 1` and `q ∉ {3, 5}` prime (`PartAt m q`).
The paper's `a, b, c` count the outside primes occurring alone with the parts `3, 5, 15`; we state
the counts for arbitrary finite sets `A, B, C` of such primes, each prime having a witness class.

## Results, and how they feed the cases

* `doubled_contain_five`: if `5` and `10` are moduli, every other doubled odd modulus contains `5`
  ("All doubled moduli contain 5").
* **No class modulo 15** (cases `35a0`..`35a4`).
  `part3_part15_same_prime`: if `3 q^e` and `15 r^f` share the ternary digit then `q = r`;
  `part5_part15_same_prime`: the analogue for `5 q^e`, `15 r^f` and the quinary digit.
  `count35a`: `c ≤ a + 3 (2 - a)`, `c ≤ b + 2 (3 - b)`, `a ≤ 2`, `b ≤ 3`.
  `caps35a` turns these into the five caps `(0,0,6), (0,1,5), (1,2,4), (1,3,3), (2,3,2)` for
  `c = 6, 5, 4, 3, ≤ 2`, which are the caps of `35a0`..`35a4`. (The inequalities hold whether or not a
  class modulo `15` exists; the case distinction of the paper only concerns multiplicities.)
* **Exactly one class modulo 15** (routed to Section 5 or `7n`).
  `no_five_without_three`: a class using `5` but not `3` misses the quinary digit of the class
  modulo `15`, so it cannot remain. `extras_intersect_15`: two remaining classes using `3` on the
  fixed ternary digit (and on the fixed quinary digit when they use `5`) share an outside prime, so the
  supports of the extra lists intersect pairwise.
* **Two classes modulo 15 at the same quinary digit** (cases `35c0`..`35c2`).
  `two15_occupy`: they occupy both available ternary digits. `two15_no_part3`: no class using `3`
  but not `5` (other than the class modulo `3`) exists, so no part `3` alone occurs.
  `count35c`: `b ≤ 2` and `c ≤ b + 2 (2 - b)`; the proof discards the occupied quinary digit, as the
  paper does for `b = 2`. `caps35c` gives the caps `(0,4), (1,3), (2,2)` for `b = 0, 1, 2`.

All results are consequences of ND alone, through `classes_meet_iff`: two classes whose moduli have
gcd `g > 1` and whose residues agree modulo `g` meet.
-/
import NDCS.NormalForm
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

namespace NDCS

open Finset

/-! ## Parts and outside primes -/

/-- The modulus `k` is `m q^e` with `e ≥ 1` and `q` a prime other than `3` and `5`: the outside prime
`q` occurs alone with the part `m`. -/
def PartAt (m q k : ℕ) : Prop := q.Prime ∧ q ≠ 3 ∧ q ≠ 5 ∧ ∃ e, 1 ≤ e ∧ k = m * q ^ e

/-! ## The basic ND contradiction -/

/-- Two classes at distinct indices with moduli `m x`, `m y` (`x, y` coprime, `m > 1`) and residues
agreeing modulo `m` would meet. -/
theorem nd_meet_false {ι : Type*} {I : Finset ι} {n : ι → ℕ} {b : ι → ℤ} (hND : IsNDFam I n b)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) {m x y : ℕ} (hni : n i = m * x)
    (hnj : n j = m * y) (hxy : Nat.Coprime x y) (hm : 1 < m)
    (hb : b i ≡ b j [ZMOD (m : ℤ)]) : False := by
  have hg : Nat.gcd (n i) (n j) = m := by
    rw [hni, hnj, Nat.gcd_mul_left, hxy.gcd_eq_one, mul_one]
  obtain ⟨t, ht⟩ := (classes_meet_iff (b i) (b j) (n i) (n j)).2 (by rw [hg]; exact hb)
  exact hND i hi j hj hij (by rw [hg]; exact hm) t ht

/-- The same, with distinctness of indices derived from `x > 1`. -/
theorem nd_meet_false' {ι : Type*} {I : Finset ι} {n : ι → ℕ} {b : ι → ℤ} (hND : IsNDFam I n b)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) {m x y : ℕ} (hni : n i = m * x)
    (hnj : n j = m * y) (hxy : Nat.Coprime x y) (hm : 1 < m) (hx : 1 < x)
    (hb : b i ≡ b j [ZMOD (m : ℤ)]) : False := by
  refine nd_meet_false hND hi hj ?_ hni hnj hxy hm hb
  rintro rfl
  have hxy' : x = y := Nat.eq_of_mul_eq_mul_left (by omega) (hni.symm.trans hnj)
  subst hxy'
  rw [Nat.coprime_self] at hxy
  omega

theorem pow_coprime_of_ne {q r e f : ℕ} (hq : q.Prime) (hr : r.Prime) (h : q ≠ r) :
    Nat.Coprime (q ^ e) (r ^ f) :=
  Nat.Coprime.pow e f ((Nat.coprime_primes hq hr).2 h)

theorem PartAt.coprime3 {m q k : ℕ} (h : PartAt m q k) (e : ℕ) : Nat.Coprime (q ^ e) 3 := by
  simpa using pow_coprime_of_ne (f := 1) h.1 Nat.prime_three h.2.1

theorem PartAt.coprime5 {m q k : ℕ} (h : PartAt m q k) (e : ℕ) : Nat.Coprime (q ^ e) 5 := by
  simpa using pow_coprime_of_ne (f := 1) h.1 Nat.prime_five h.2.2.1

theorem PartAt.one_lt {m q k : ℕ} (h : PartAt m q k) {e : ℕ} (he : 1 ≤ e) : 1 < q ^ e :=
  one_lt_pow₀ h.1.one_lt (by omega)


/-! ## The pair of parts `(m, m') = (3, 5)` or `(5, 3)` -/

/-- `m` is one of the two primes of the grid and `m'` the other. -/
def GridPair (m m' : ℕ) : Prop := m = 3 ∧ m' = 5 ∨ m = 5 ∧ m' = 3

theorem GridPair.one_lt {m m' : ℕ} (h : GridPair m m') : 1 < m := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

theorem GridPair.mul {m m' : ℕ} (h : GridPair m m') : 15 = m * m' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

theorem GridPair.coprime {m m' c q k : ℕ} (h : GridPair m m') (hq : PartAt c q k) (e : ℕ) :
    Nat.Coprime (q ^ e) m' := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hq.coprime5 e
  · exact hq.coprime3 e

theorem GridPair.mod15 {m m' : ℕ} (h : GridPair m m') {x y : ℤ} (h1 : x ≡ y [ZMOD (m : ℤ)])
    (h2 : x ≡ y [ZMOD (m' : ℤ)]) : x ≡ y [ZMOD ((15 : ℕ) : ℤ)] := by
  unfold Int.ModEq at *
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (push_cast at *; omega)

/-- **Same digit, same outside prime.** If `m q^e` and `15 r^f` share the digit modulo `m`
(`m = 3` or `5`), then `q = r`. -/
theorem part_part15_same_prime {ι : Type*} {I : Finset ι} {n : ι → ℕ} {b : ι → ℤ}
    (hND : IsNDFam I n b) {m m' : ℕ} (hm : GridPair m m') {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    {q r : ℕ} (hq : PartAt m q (n i)) (hr : PartAt 15 r (n j)) (hb : b i ≡ b j [ZMOD (m : ℤ)]) :
    q = r := by
  by_contra hne
  have hq0 := hq
  obtain ⟨hqp, -, -, e, he, hni⟩ := hq
  obtain ⟨hrp, -, -, f, -, hnj⟩ := hr
  have hnj' : n j = m * (m' * r ^ f) := by rw [hnj, hm.mul]; ring
  exact nd_meet_false' hND hi hj hni hnj'
    (Nat.Coprime.mul_right (hm.coprime hq0 e)
      (pow_coprime_of_ne hqp hrp hne)) hm.one_lt (one_lt_pow₀ hqp.one_lt (by omega)) hb

/-- Paper: "If `3q^e` and `15r^f` share the ternary digit then `q = r`." -/
theorem part3_part15_same_prime {ι : Type*} {I : Finset ι} {n : ι → ℕ} {b : ι → ℤ}
    (hND : IsNDFam I n b) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) {q r : ℕ}
    (hq : PartAt 3 q (n i)) (hr : PartAt 15 r (n j)) (hb : b i ≡ b j [ZMOD 3]) : q = r :=
  part_part15_same_prime hND (Or.inl ⟨rfl, rfl⟩) hi hj hq hr hb

/-- Paper: "Likewise" for the quinary digit: if `5q^e` and `15r^f` share it then `q = r`. -/
theorem part5_part15_same_prime {ι : Type*} {I : Finset ι} {n : ι → ℕ} {b : ι → ℤ}
    (hND : IsNDFam I n b) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) {q r : ℕ}
    (hq : PartAt 5 q (n i)) (hr : PartAt 15 r (n j)) (hb : b i ≡ b j [ZMOD 5]) : q = r :=
  part_part15_same_prime hND (Or.inr ⟨rfl, rfl⟩) hi hj hq hr hb

/-! ## A pure counting lemma -/

/-- Elements of `C` are placed injectively in a grid `X × Y`. On the columns in `XA` at most one
element of `C` sits (in total per column). Then `#C ≤ #XA + (#X - #XA) #Y`. -/
theorem grid_count {α β : Type*} [DecidableEq α] [DecidableEq β] (C : Finset ℕ)
    (key : ℕ → α × β) (X XA : Finset α) (Y : Finset β) (hXA : XA ⊆ X)
    (hmem : ∀ r ∈ C, (key r).1 ∈ X ∧ (key r).2 ∈ Y)
    (hinj : ∀ r ∈ C, ∀ r' ∈ C, key r = key r' → r = r')
    (hA : ∀ r ∈ C, ∀ r' ∈ C, (key r).1 ∈ XA → (key r).1 = (key r').1 → r = r') :
    C.card ≤ XA.card + (X.card - XA.card) * Y.card := by
  classical
  rw [← card_filter_add_card_filter_not (s := C) (fun r => (key r).1 ∈ XA)]
  have h1 : (C.filter (fun r => (key r).1 ∈ XA)).card ≤ XA.card := by
    apply card_le_card_of_injOn (fun r => (key r).1)
    · intro r hr
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe] at hr ⊢
      exact hr.2
    · intro r hr r' hr' h
      simp only [coe_filter, Set.mem_setOf_eq] at hr hr'
      exact hA r hr.1 r' hr'.1 hr.2 h
  have h2 : (C.filter (fun r => ¬ (key r).1 ∈ XA)).card ≤ ((X \ XA) ×ˢ Y).card := by
    apply card_le_card_of_injOn key
    · intro r hr
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe, mem_product, mem_sdiff] at hr ⊢
      exact ⟨⟨(hmem r hr.1).1, hr.2⟩, (hmem r hr.1).2⟩
    · intro r hr r' hr' h
      simp only [coe_filter, Set.mem_setOf_eq] at hr hr'
      exact hinj r hr.1 r' hr'.1 h
  rw [card_product, card_sdiff_of_subset hXA] at h2
  omega

/-! ## Counting outside primes against the part `15` -/

/-- **Generic count.** Let `A` be outside primes occurring with the part `m` (witness `wA q`) and `C`
outside primes occurring with the part `15` (witness `wC r`), with digits modulo `m` in `T` and
modulo `m'` in `S`. Then for the number `k` of digits modulo `m` occupied by the part `m`:
`#A ≤ k ≤ #T` and `#C ≤ k + (#T - k) #S`. -/
theorem count_part {ι : Type*} {I : Finset ι} {n : ι → ℕ} {b : ι → ℤ} (hND : IsNDFam I n b)
    {m m' : ℕ} (hm : GridPair m m') (T S : Finset ℤ) (A C : Finset ℕ) (wA wC : ℕ → ι)
    (hA : ∀ q ∈ A, wA q ∈ I ∧ PartAt m q (n (wA q)) ∧ b (wA q) % (m : ℤ) ∈ T)
    (hC : ∀ r ∈ C, wC r ∈ I ∧ PartAt 15 r (n (wC r)) ∧ b (wC r) % (m : ℤ) ∈ T ∧
      b (wC r) % (m' : ℤ) ∈ S) :
    ∃ k, A.card ≤ k ∧ k ≤ T.card ∧ C.card ≤ k + (T.card - k) * S.card := by
  classical
  set TA := T.filter (fun t => ∃ q ∈ A, b (wA q) % (m : ℤ) = t) with hTA
  refine ⟨TA.card, ?_, card_le_card (filter_subset _ _), ?_⟩
  · apply card_le_card_of_injOn (fun q => b (wA q) % (m : ℤ))
    · intro q hq
      simp only [hTA, mem_filter, mem_coe] at hq ⊢
      exact ⟨(hA q hq).2.2, q, hq, rfl⟩
    · intro q hq q' hq' h
      simp only [mem_coe] at hq hq'
      by_contra hne
      obtain ⟨hi, ⟨hp, -, -, e, he, hn⟩, -⟩ := hA q hq
      obtain ⟨hi', ⟨hp', -, -, e', -, hn'⟩, -⟩ := hA q' hq'
      exact nd_meet_false' hND hi hi' hn hn' (pow_coprime_of_ne hp hp' hne) hm.one_lt
        (one_lt_pow₀ hp.one_lt (by omega)) h
  · apply grid_count C (fun r => (b (wC r) % (m : ℤ), b (wC r) % (m' : ℤ))) T TA S
      (filter_subset _ _)
    · intro r hr
      exact ⟨(hC r hr).2.2.1, (hC r hr).2.2.2⟩
    · intro r hr r' hr' h
      by_contra hne
      simp only [Prod.mk.injEq] at h
      obtain ⟨hj, ⟨hp, -, -, f, hf, hn⟩, -⟩ := hC r hr
      obtain ⟨hj', ⟨hp', -, -, f', -, hn'⟩, -⟩ := hC r' hr'
      exact nd_meet_false' hND hj hj' hn hn' (pow_coprime_of_ne hp hp' hne) (by norm_num)
        (one_lt_pow₀ hp.one_lt (by omega)) (hm.mod15 h.1 h.2)
    · intro r hr r' hr' hTr hrr'
      simp only [hTA, mem_filter] at hTr
      obtain ⟨-, q, hq, hqt⟩ := hTr
      have key : ∀ s ∈ C, b (wA q) % (m : ℤ) = b (wC s) % (m : ℤ) → q = s := fun s hs h =>
        part_part15_same_prime hND hm (hA q hq).1 (hC s hs).1 (hA q hq).2.1 (hC s hs).2.1 h
      exact (key r hr hqt).symm.trans (key r' hr' (hqt.trans hrr'))

/-! ## The grid of a single `3` and a doubled `5` -/

/-- The two available ternary digits, as residues in `[0, 3)`. -/
def ternDigits (c₃ : ℤ) : Finset ℤ := (Ico (0 : ℤ) 3).erase (c₃ % 3)

/-- The three available quinary digits, as residues in `[0, 5)`. -/
def quinDigits (c₅ c₅' : ℤ) : Finset ℤ := ((Ico (0 : ℤ) 5).erase (c₅ % 5)).erase (c₅' % 5)

/-- **The grid.** With one class modulo `3` and two classes modulo `5` in an ND family, there are two
ternary and three quinary digits, and every class `3x` (resp. `5x`) with `x > 1` has its ternary
(resp. quinary) digit among them. -/
theorem grid_digits {ι : Type*} {I : Finset ι} {n : ι → ℕ} {b : ι → ℤ} (hND : IsNDFam I n b)
    {i₃ i₅ i₅' : ι} (h3 : i₃ ∈ I) (hn3 : n i₃ = 3) (h5 : i₅ ∈ I) (hn5 : n i₅ = 5)
    (h5' : i₅' ∈ I) (hn5' : n i₅' = 5) (h55 : i₅ ≠ i₅') :
    (ternDigits (b i₃)).card = 2 ∧ (quinDigits (b i₅) (b i₅')).card = 3 ∧
      (∀ j ∈ I, ∀ x, n j = 3 * x → 1 < x → b j % 3 ∈ ternDigits (b i₃)) ∧
      (∀ j ∈ I, ∀ x, n j = 5 * x → 1 < x → b j % 5 ∈ quinDigits (b i₅) (b i₅')) := by
  have h55' : b i₅' % 5 ≠ b i₅ % 5 := fun h =>
    nd_meet_false hND h5' h5 (Ne.symm h55) (m := 5) (x := 1) (y := 1) (by rw [hn5']) (by rw [hn5])
      (Nat.coprime_one_left 1) (by norm_num) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ternDigits, card_erase_of_mem (by simp only [mem_Ico]; omega)]
    simp
  · rw [quinDigits, card_erase_of_mem (by simp only [mem_erase, mem_Ico]; omega),
      card_erase_of_mem (by simp only [mem_Ico]; omega)]
    simp
  · intro j hj x hx h1
    simp only [ternDigits, mem_erase, mem_Ico]
    refine ⟨fun h => ?_, by omega, by omega⟩
    exact nd_meet_false' hND hj h3 (m := 3) (y := 1) hx (by rw [hn3])
      (Nat.coprime_one_right x) (by norm_num) h1 h
  · intro j hj x hx h1
    simp only [quinDigits, mem_erase, mem_Ico]
    refine ⟨fun h => ?_, fun h => ?_, by omega, by omega⟩
    · exact nd_meet_false' hND hj h5' (m := 5) (y := 1) hx (by rw [hn5'])
        (Nat.coprime_one_right x) (by norm_num) h1 h
    · exact nd_meet_false' hND hj h5 (m := 5) (y := 1) hx (by rw [hn5])
        (Nat.coprime_one_right x) (by norm_num) h1 h

/-- Choice of witnesses for a finite set of outside primes. -/
theorem choose_witness {ι : Type*} (i₀ : ι) (A : Finset ℕ) (P : ℕ → ι → Prop)
    (hA : ∀ q ∈ A, ∃ i, P q i) : ∃ w : ℕ → ι, ∀ q ∈ A, P q (w q) := by
  classical
  have : ∀ q, ∃ i, q ∈ A → P q i := fun q => by
    by_cases h : q ∈ A
    · obtain ⟨i, hi⟩ := hA q h; exact ⟨i, fun _ => hi⟩
    · exact ⟨i₀, fun h' => absurd h' h⟩
  choose w hw using this
  exact ⟨w, fun q hq => hw q hq⟩

/-- Witness facts on the grid: digits of the parts `3`, `5`, `15`. -/
theorem part_digits {ι : Type*} {I : Finset ι} {n : ι → ℕ} {b : ι → ℤ} (hND : IsNDFam I n b)
    {i₃ i₅ i₅' : ι} (h3 : i₃ ∈ I) (hn3 : n i₃ = 3) (h5 : i₅ ∈ I) (hn5 : n i₅ = 5)
    (h5' : i₅' ∈ I) (hn5' : n i₅' = 5) (h55 : i₅ ≠ i₅') {j : ι} (hj : j ∈ I) {q : ℕ} :
    (PartAt 3 q (n j) → b j % 3 ∈ ternDigits (b i₃)) ∧
    (PartAt 5 q (n j) → b j % 5 ∈ quinDigits (b i₅) (b i₅')) ∧
    (PartAt 15 q (n j) → b j % 3 ∈ ternDigits (b i₃) ∧ b j % 5 ∈ quinDigits (b i₅) (b i₅')) := by
  obtain ⟨-, -, hT, hS⟩ := grid_digits hND h3 hn3 h5 hn5 h5' hn5' h55
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨hp, -, -, e, he, hn⟩ := h
    exact hT j hj _ hn (one_lt_pow₀ hp.one_lt (by omega))
  · obtain ⟨hp, -, -, e, he, hn⟩ := h
    exact hS j hj _ hn (one_lt_pow₀ hp.one_lt (by omega))
  · obtain ⟨hp, -, -, e, he, hn⟩ := h
    have h1 : 1 < q ^ e := one_lt_pow₀ hp.one_lt (by omega)
    exact ⟨hT j hj (5 * q ^ e) (by rw [hn]; ring) (by omega),
      hS j hj (3 * q ^ e) (by rw [hn]; ring) (by omega)⟩

/-! ## No class modulo 15: cases `35a0` to `35a4` -/

/-- **Counts without a class modulo 15** (paper: `c ≤ a + 3(2 - a)` and `c ≤ b + 2(3 - b)`).
`A`, `B`, `C` are finite sets of outside primes occurring alone with the parts `3`, `5`, `15`. -/
theorem count35a {ι : Type*} {I : Finset ι} {n : ι → ℕ} {b : ι → ℤ} (hND : IsNDFam I n b)
    {i₃ i₅ i₅' : ι} (h3 : i₃ ∈ I) (hn3 : n i₃ = 3) (h5 : i₅ ∈ I) (hn5 : n i₅ = 5)
    (h5' : i₅' ∈ I) (hn5' : n i₅' = 5) (h55 : i₅ ≠ i₅') (A B C : Finset ℕ)
    (hA : ∀ q ∈ A, ∃ i ∈ I, PartAt 3 q (n i)) (hB : ∀ q ∈ B, ∃ i ∈ I, PartAt 5 q (n i))
    (hC : ∀ r ∈ C, ∃ j ∈ I, PartAt 15 r (n j)) :
    A.card ≤ 2 ∧ B.card ≤ 3 ∧ C.card ≤ A.card + 3 * (2 - A.card) ∧
      C.card ≤ B.card + 2 * (3 - B.card) := by
  obtain ⟨hT2, hS3, -, -⟩ := grid_digits hND h3 hn3 h5 hn5 h5' hn5' h55
  have hd := fun {j} (hj : j ∈ I) {q} => part_digits (q := q) hND h3 hn3 h5 hn5 h5' hn5' h55 hj
  obtain ⟨wA, hwA⟩ := choose_witness i₃ A (fun q i => i ∈ I ∧ PartAt 3 q (n i))
    (fun q hq => by obtain ⟨i, hi, hp⟩ := hA q hq; exact ⟨i, hi, hp⟩)
  obtain ⟨wB, hwB⟩ := choose_witness i₃ B (fun q i => i ∈ I ∧ PartAt 5 q (n i))
    (fun q hq => by obtain ⟨i, hi, hp⟩ := hB q hq; exact ⟨i, hi, hp⟩)
  obtain ⟨wC, hwC⟩ := choose_witness i₃ C (fun q i => i ∈ I ∧ PartAt 15 q (n i))
    (fun q hq => by obtain ⟨i, hi, hp⟩ := hC q hq; exact ⟨i, hi, hp⟩)
  obtain ⟨k₁, hA₁, hk₁, hC₁⟩ := count_part hND (m := 3) (m' := 5) (Or.inl ⟨rfl, rfl⟩)
    (ternDigits (b i₃)) (quinDigits (b i₅) (b i₅')) A C wA wC
    (fun q hq => ⟨(hwA q hq).1, (hwA q hq).2, (hd (hwA q hq).1).1 (hwA q hq).2⟩)
    (fun r hr => ⟨(hwC r hr).1, (hwC r hr).2, ((hd (hwC r hr).1).2.2 (hwC r hr).2).1,
      ((hd (hwC r hr).1).2.2 (hwC r hr).2).2⟩)
  obtain ⟨k₂, hB₂, hk₂, hC₂⟩ := count_part hND (m := 5) (m' := 3) (Or.inr ⟨rfl, rfl⟩)
    (quinDigits (b i₅) (b i₅')) (ternDigits (b i₃)) B C wB wC
    (fun q hq => ⟨(hwB q hq).1, (hwB q hq).2, (hd (hwB q hq).1).2.1 (hwB q hq).2⟩)
    (fun r hr => ⟨(hwC r hr).1, (hwC r hr).2, ((hd (hwC r hr).1).2.2 (hwC r hr).2).2,
      ((hd (hwC r hr).1).2.2 (hwC r hr).2).1⟩)
  rw [hT2, hS3] at *
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **The caps of `35a0`..`35a4`.** According as `c` is `6, 5, 4, 3` or at most `2`, the triple
`(a, b, c)` is below `(0,0,6), (0,1,5), (1,2,4), (1,3,3), (2,3,2)` respectively. -/
theorem caps35a {a b c : ℕ} (ha : a ≤ 2) (hb : b ≤ 3) (h1 : c ≤ a + 3 * (2 - a))
    (h2 : c ≤ b + 2 * (3 - b)) :
    (c = 6 ∧ a ≤ 0 ∧ b ≤ 0) ∨ (c = 5 ∧ a ≤ 0 ∧ b ≤ 1) ∨ (c = 4 ∧ a ≤ 1 ∧ b ≤ 2) ∨
      (c = 3 ∧ a ≤ 1 ∧ b ≤ 3) ∨ (c ≤ 2 ∧ a ≤ 2 ∧ b ≤ 3) := by
  omega

/-! ## All doubled moduli contain 5 -/

/-- **A doubled 5** (paper, Section 3.2, first sentence): when `5` and `10` are both moduli, every
other doubled odd modulus after the parity restriction is divisible by `5`. -/
theorem doubled_contain_five (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) (h10 : 10 ∈ D) :
    ∀ e ∈ D, e ≠ 2 → e ≠ 10 → 2 ∣ e → 5 ∣ half e := by
  intro e he he2 he10 h2e
  obtain ⟨b, -, -, -, -, -, hshare⟩ := parity_restriction D a hN h2 h4
  have hg := hshare 10 (mem_erase.2 ⟨by norm_num, h10⟩) e (mem_erase.2 ⟨he2, he⟩)
    (Ne.symm he10) (by norm_num) h2e
  have h105 : half 10 = 5 := by decide
  rw [h105] at hg
  rcases Nat.coprime_or_dvd_of_prime Nat.prime_five (half e) with h | h
  · rw [Nat.Coprime] at h; omega
  · exact h

/-! ## Exactly one class modulo 15 -/

/-- **A class using 5 but not 3 cannot remain** (paper, "Exactly one class modulo 15"): it misses
the quinary digit of the class modulo `15`, by ND with that class. -/
theorem no_five_without_three {ι : Type*} {I : Finset ι} {n : ι → ℕ} {b : ι → ℤ}
    (hND : IsNDFam I n b) {k : ι} (hk : k ∈ I) (hnk : n k = 15) :
    ∀ j ∈ I, 5 ∣ n j → ¬ 3 ∣ n j → ∀ x : ℤ, x ≡ b k [ZMOD 5] → ¬ InClass (b j) (n j) x := by
  intro j hj h5 h3 x hx hin
  obtain ⟨y, hy⟩ := h5
  have hjk : j ≠ k := by rintro rfl; exact h3 (by rw [hnk]; norm_num)
  have hy3 : ¬ 3 ∣ y := fun h => h3 (hy ▸ Dvd.dvd.mul_left h 5)
  have hcop : Nat.Coprime y 3 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hy3)
  have hx5 : x ≡ b j [ZMOD 5] :=
    Int.ModEq.of_dvd (show (5 : ℤ) ∣ (n j : ℤ) by rw [hy]; push_cast; exact dvd_mul_right _ _) hin
  exact nd_meet_false hND hj hk hjk (m := 5) hy (by rw [hnk]) hcop (by norm_num)
    (hx5.symm.trans hx)

/-- A modulus with `3` to the first power and `5` to at most the first power is `c w` with
`c ∈ {3, 15}` and `w` prime to `15`. -/
theorem decomp15 {N : ℕ} (h3 : 3 ∣ N) (h9 : ¬ 9 ∣ N) (h25 : ¬ 25 ∣ N) :
    ∃ c w, N = c * w ∧ Nat.Coprime w 15 ∧ ((c = 3 ∧ ¬ 5 ∣ N) ∨ (c = 15 ∧ 5 ∣ N)) := by
  obtain ⟨u, rfl⟩ := h3
  have hu3 : ¬ 3 ∣ u := fun ⟨v, hv⟩ => h9 ⟨v, by rw [hv]; ring⟩
  have cop3 : ∀ w, ¬ 3 ∣ w → Nat.Coprime w 3 := fun w h =>
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h)
  have cop5 : ∀ w, ¬ 5 ∣ w → Nat.Coprime w 5 := fun w h =>
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h)
  by_cases h5 : 5 ∣ u
  · obtain ⟨w, rfl⟩ := h5
    have hw5 : ¬ 5 ∣ w := fun ⟨v, hv⟩ => h25 ⟨3 * v, by rw [hv]; ring⟩
    have hw3 : ¬ 3 ∣ w := fun h => hu3 (Dvd.dvd.mul_left h 5)
    refine ⟨15, w, by ring, ?_, Or.inr ⟨rfl, ⟨3 * w, by ring⟩⟩⟩
    exact (show (15 : ℕ) = 3 * 5 by norm_num) ▸ Nat.Coprime.mul_right (cop3 w hw3) (cop5 w hw5)
  · refine ⟨3, u, rfl, ?_, Or.inl ⟨rfl, fun h => ?_⟩⟩
    · exact (show (15 : ℕ) = 3 * 5 by norm_num) ▸ Nat.Coprime.mul_right (cop3 u hu3) (cop5 u h5)
    · rcases (Nat.Prime.dvd_mul Nat.prime_five).1 h with h | h
      · norm_num at h
      · exact h5 h

/-- **The extra supports intersect** (paper, "Exactly one class modulo 15"). Fix the ternary digit
`t` and the quinary digit `s`. Two distinct classes using `3` that remain, i.e. with residue `t`
modulo `3` and, when they use `5`, residue `s` modulo `5`, share an outside prime. (The exponents of
`3` and `5` are at most one, as in Theorem 4.) -/
theorem extras_intersect_15 {ι : Type*} {I : Finset ι} {n : ι → ℕ} {b : ι → ℤ}
    (hND : IsNDFam I n b) {j j' : ι} (hj : j ∈ I) (hj' : j' ∈ I) (hjj : j ≠ j') (t s : ℤ)
    (h3 : 3 ∣ n j) (h3' : 3 ∣ n j') (h9 : ¬ 9 ∣ n j) (h9' : ¬ 9 ∣ n j')
    (h25 : ¬ 25 ∣ n j) (h25' : ¬ 25 ∣ n j')
    (ht : b j ≡ t [ZMOD 3]) (ht' : b j' ≡ t [ZMOD 3])
    (hs : 5 ∣ n j → b j ≡ s [ZMOD 5]) (hs' : 5 ∣ n j' → b j' ≡ s [ZMOD 5]) :
    ∃ p, p.Prime ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ∣ n j ∧ p ∣ n j' := by
  obtain ⟨c, w, hn, hw, hc⟩ := decomp15 h3 h9 h25
  obtain ⟨c', w', hn', hw', hc'⟩ := decomp15 h3' h9' h25'
  have hw3 : Nat.Coprime w 3 := Nat.Coprime.coprime_dvd_right ⟨5, rfl⟩ hw
  have hw5 : Nat.Coprime w 5 := Nat.Coprime.coprime_dvd_right ⟨3, rfl⟩ hw
  have hw3' : Nat.Coprime w' 3 := Nat.Coprime.coprime_dvd_right ⟨5, rfl⟩ hw'
  have hw5' : Nat.Coprime w' 5 := Nat.Coprime.coprime_dvd_right ⟨3, rfl⟩ hw'
  by_cases hg : Nat.gcd w w' = 1
  · exfalso
    have h3m : b j ≡ b j' [ZMOD ((3 : ℕ) : ℤ)] := ht.trans ht'.symm
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, h5⟩ <;> rcases hc' with ⟨rfl, -⟩ | ⟨rfl, h5'⟩
    · exact nd_meet_false hND hj hj' hjj hn hn' hg (by norm_num) h3m
    · exact nd_meet_false hND hj hj' hjj (m := 3) (y := 5 * w') hn (by rw [hn']; ring)
        (Nat.Coprime.mul_right hw5 hg) (by norm_num) h3m
    · exact nd_meet_false hND hj hj' hjj (m := 3) (x := 5 * w) (by rw [hn]; ring) hn'
        (Nat.Coprime.mul_left (Nat.Coprime.symm hw5') hg) (by norm_num) h3m
    · have h5m : b j ≡ b j' [ZMOD 5] := (hs h5).trans (hs' h5').symm
      have h15 : b j ≡ b j' [ZMOD ((15 : ℕ) : ℤ)] := by
        unfold Int.ModEq at *; push_cast at *; omega
      exact nd_meet_false hND hj hj' hjj hn hn' hg (by norm_num) h15
  · obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
    have hpw : p ∣ w := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpw' : p ∣ w' := hpg.trans (Nat.gcd_dvd_right _ _)
    refine ⟨p, hp, ?_, ?_, hn ▸ Dvd.dvd.mul_left hpw c, hn' ▸ Dvd.dvd.mul_left hpw' c'⟩
    · rintro rfl
      have := Nat.Coprime.coprime_dvd_left hpw hw3
      norm_num at this
    · rintro rfl
      have := Nat.Coprime.coprime_dvd_left hpw hw5
      norm_num at this

/-! ## Two classes modulo 15 at the same quinary digit: cases `35c0` to `35c2` -/

/-- **They occupy both ternary digits.** Two classes modulo `15` with the same quinary digit have
different ternary digits, both different from that of the class modulo `3`; so every available
ternary digit is one of theirs. -/
theorem two15_occupy {ι : Type*} {I : Finset ι} {n : ι → ℕ} {b : ι → ℤ} (hND : IsNDFam I n b)
    {i₃ k₁ k₂ : ι} (h3 : i₃ ∈ I) (hn3 : n i₃ = 3) (hk₁ : k₁ ∈ I) (hnk₁ : n k₁ = 15)
    (hk₂ : k₂ ∈ I) (hnk₂ : n k₂ = 15) (hkk : k₁ ≠ k₂) (h5 : b k₁ ≡ b k₂ [ZMOD 5]) :
    ¬ b k₁ ≡ b k₂ [ZMOD 3] ∧ ¬ b k₁ ≡ b i₃ [ZMOD 3] ∧ ¬ b k₂ ≡ b i₃ [ZMOD 3] ∧
      ∀ x : ℤ, ¬ x ≡ b i₃ [ZMOD 3] → x ≡ b k₁ [ZMOD 3] ∨ x ≡ b k₂ [ZMOD 3] := by
  have h12 : ¬ b k₁ ≡ b k₂ [ZMOD 3] := fun h => by
    have h15 : b k₁ ≡ b k₂ [ZMOD ((15 : ℕ) : ℤ)] := by
      unfold Int.ModEq at *; push_cast at *; omega
    exact nd_meet_false hND hk₁ hk₂ hkk (m := 15) (x := 1) (y := 1) (by rw [hnk₁])
      (by rw [hnk₂]) (Nat.coprime_one_left 1) (by norm_num) h15
  have h13 : ∀ k ∈ I, n k = 15 → ¬ b k ≡ b i₃ [ZMOD 3] := fun k hk hnk h =>
    nd_meet_false' hND hk h3 (m := 3) (x := 5) (y := 1) (by rw [hnk]) (by rw [hn3])
      (Nat.coprime_one_right 5) (by norm_num) (by norm_num) h
  refine ⟨h12, h13 k₁ hk₁ hnk₁, h13 k₂ hk₂ hnk₂, fun x hx => ?_⟩
  have a1 := h13 k₁ hk₁ hnk₁
  have a2 := h13 k₂ hk₂ hnk₂
  unfold Int.ModEq at *
  omega

/-- **No part 3 alone.** With two classes modulo `15` at the same quinary digit, no class other than
the class modulo `3` uses `3` without `5`. -/
theorem two15_no_part3 {ι : Type*} {I : Finset ι} {n : ι → ℕ} {b : ι → ℤ} (hND : IsNDFam I n b)
    {i₃ k₁ k₂ : ι} (h3 : i₃ ∈ I) (hn3 : n i₃ = 3) (hk₁ : k₁ ∈ I) (hnk₁ : n k₁ = 15)
    (hk₂ : k₂ ∈ I) (hnk₂ : n k₂ = 15) (hkk : k₁ ≠ k₂) (h5 : b k₁ ≡ b k₂ [ZMOD 5]) :
    ∀ j ∈ I, j ≠ i₃ → 3 ∣ n j → ¬ 5 ∣ n j → False := by
  intro j hj hj3 h3j h5j
  obtain ⟨-, -, -, hocc⟩ := two15_occupy hND h3 hn3 hk₁ hnk₁ hk₂ hnk₂ hkk h5
  obtain ⟨x, hx⟩ := h3j
  have hx5 : Nat.Coprime x 5 := Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 fun h => h5j (hx ▸ Dvd.dvd.mul_left h 3))
  have hne3 : ¬ b j ≡ b i₃ [ZMOD 3] := fun h =>
    nd_meet_false hND hj h3 hj3 (m := 3) (y := 1) hx (by rw [hn3]) (Nat.coprime_one_right x)
      (by norm_num) h
  have hne : ∀ k, n k = 15 → j ≠ k := fun k hnk hjk => h5j (by rw [hjk, hnk]; norm_num)
  rcases hocc _ hne3 with h | h
  · exact nd_meet_false hND hj hk₁ (hne k₁ hnk₁) (m := 3) (y := 5) hx (by rw [hnk₁]) hx5
      (by norm_num) h
  · exact nd_meet_false hND hj hk₂ (hne k₂ hnk₂) (m := 3) (y := 5) hx (by rw [hnk₂]) hx5
      (by norm_num) h

/-- **Counts with two classes modulo 15 at the same quinary digit** (paper: `b ≤ 2` and
`c ≤ b + 2(2 - b)`). The occupied quinary digit carries no class `5 q^e` or `15 r^f`, which is why
it can be discarded. -/
theorem count35c {ι : Type*} {I : Finset ι} {n : ι → ℕ} {b : ι → ℤ} (hND : IsNDFam I n b)
    {i₃ i₅ i₅' k₁ k₂ : ι} (h3 : i₃ ∈ I) (hn3 : n i₃ = 3) (h5 : i₅ ∈ I) (hn5 : n i₅ = 5)
    (h5' : i₅' ∈ I) (hn5' : n i₅' = 5) (h55 : i₅ ≠ i₅') (hk₁ : k₁ ∈ I) (hnk₁ : n k₁ = 15)
    (hk₂ : k₂ ∈ I) (hnk₂ : n k₂ = 15) (hkk : k₁ ≠ k₂) (hk5 : b k₁ ≡ b k₂ [ZMOD 5])
    (B C : Finset ℕ) (hB : ∀ q ∈ B, ∃ i ∈ I, PartAt 5 q (n i))
    (hC : ∀ r ∈ C, ∃ j ∈ I, PartAt 15 r (n j)) :
    B.card ≤ 2 ∧ C.card ≤ B.card + 2 * (2 - B.card) := by
  obtain ⟨hT2, hS3, -, hS⟩ := grid_digits hND h3 hn3 h5 hn5 h5' hn5' h55
  have hd := fun {j} (hj : j ∈ I) {q} => part_digits (q := q) hND h3 hn3 h5 hn5 h5' hn5' h55 hj
  obtain ⟨-, -, -, hocc⟩ := two15_occupy hND h3 hn3 hk₁ hnk₁ hk₂ hnk₂ hkk hk5
  set S' := (quinDigits (b i₅) (b i₅')).erase (b k₁ % 5) with hS'
  have hS'2 : S'.card = 2 := by
    rw [hS', card_erase_of_mem (hS k₁ hk₁ 3 (by rw [hnk₁]) (by norm_num)), hS3]
  -- the occupied quinary digit carries no part `5` and no part `15`
  have hB' : ∀ i ∈ I, ∀ q, PartAt 5 q (n i) → b i % 5 ∈ S' := by
    intro i hi q hq
    refine mem_erase.2 ⟨fun h => ?_, (hd hi).2.1 hq⟩
    have hq0 := hq
    obtain ⟨hp, -, -, e, he, hn⟩ := hq
    exact nd_meet_false' hND hi hk₁ (m := 5) (y := 3) hn (by rw [hnk₁])
      (hq0.coprime3 e) (by norm_num) (one_lt_pow₀ hp.one_lt (by omega)) h
  have hC' : ∀ j ∈ I, ∀ r, PartAt 15 r (n j) → b j % 5 ∈ S' := by
    intro j hj r hr
    refine mem_erase.2 ⟨fun h => ?_, ((hd hj).2.2 hr).2⟩
    have ht := ((hd hj).2.2 hr).1
    have hne3 : ¬ b j ≡ b i₃ [ZMOD 3] := by
      simp only [ternDigits, mem_erase] at ht
      exact ht.1
    obtain ⟨hp, -, -, f, hf, hn⟩ := hr
    have h1 : 1 < r ^ f := one_lt_pow₀ hp.one_lt (by omega)
    rcases hocc _ hne3 with h' | h'
    · exact nd_meet_false' hND hj hk₁ (m := 15) (y := 1) hn (by rw [hnk₁])
        (Nat.coprime_one_right _) (by norm_num) h1 (by unfold Int.ModEq at *; push_cast; omega)
    · exact nd_meet_false' hND hj hk₂ (m := 15) (y := 1) hn (by rw [hnk₂])
        (Nat.coprime_one_right _) (by norm_num) h1 (by unfold Int.ModEq at *; push_cast; omega)
  obtain ⟨wB, hwB⟩ := choose_witness i₃ B (fun q i => i ∈ I ∧ PartAt 5 q (n i))
    (fun q hq => by obtain ⟨i, hi, hp⟩ := hB q hq; exact ⟨i, hi, hp⟩)
  obtain ⟨wC, hwC⟩ := choose_witness i₃ C (fun q i => i ∈ I ∧ PartAt 15 q (n i))
    (fun q hq => by obtain ⟨i, hi, hp⟩ := hC q hq; exact ⟨i, hi, hp⟩)
  obtain ⟨k, hBk, hk, hCk⟩ := count_part hND (m := 5) (m' := 3) (Or.inr ⟨rfl, rfl⟩)
    S' (ternDigits (b i₃)) B C wB wC
    (fun q hq => ⟨(hwB q hq).1, (hwB q hq).2, hB' _ (hwB q hq).1 q (hwB q hq).2⟩)
    (fun r hr => ⟨(hwC r hr).1, (hwC r hr).2, hC' _ (hwC r hr).1 r (hwC r hr).2,
      ((hd (hwC r hr).1).2.2 (hwC r hr).2).1⟩)
  rw [hS'2, hT2] at *
  exact ⟨by omega, by omega⟩

/-- **The caps of `35c0`..`35c2`.** For `b = 0, 1, 2` the pair `(b, c)` is below
`(0, 4), (1, 3), (2, 2)` respectively. -/
theorem caps35c {b c : ℕ} (hb : b ≤ 2) (h : c ≤ b + 2 * (2 - b)) :
    (b = 0 ∧ c ≤ 4) ∨ (b = 1 ∧ c ≤ 3) ∨ (b = 2 ∧ c ≤ 2) := by
  omega

end NDCS
