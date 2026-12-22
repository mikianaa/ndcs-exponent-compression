/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, assembly (part 2): lemmas for the exhaustiveness of the routing

Elementary facts used by `Assembly.lean` to show that every slice of a normalized counterexample
falls into one of the cases of `AssemblyDefs.lean` (paper, Sections 3 and 3.1):

* consequences of the exponent bounds (`¬ 4 ∣ d`, `¬ 9 ∣ d`; a singleton at one of the six small
  primes is the prime itself);
* on a slice, projected moduli are greater than one and prime to `6`, so singleton primes are at
  least `5`;
* a singleton in `C` comes with the same singleton in `B` (the first copy of the same modulus);
* in an intersecting list, all singletons are at the same prime;
* a singleton-free intersecting list obeys a rule of Section 6 (`Rules.classify`), with the star
  centre normalized to `5`, `7` or a prime `≥ 11` (`exists_rule`, `free_of`);
* the centring statements of `Routing.lean`, restated for lists on a slice.
-/
import NDCS.AssemblyDefs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases

namespace NDCS
namespace Assembly

open Finset

variable {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}

/-! ## Consequences of the normal form -/

theorem Counter.gt (h : Counter D a) : ∀ d ∈ D, 1 < d := h.ndcs.1

theorem Counter.not4 (h : Counter D a) : ∀ d ∈ D, ¬ 4 ∣ d := fun d hd h4 =>
  h.sq 2 (by simp [sixPrimes]) d hd (by norm_num; exact h4)

theorem Counter.not9 (h : Counter D a) : ∀ d ∈ D, ¬ 9 ∣ d := fun d hd h9 =>
  h.sq 3 (by simp [sixPrimes]) d hd (by norm_num; exact h9)

theorem Counter.mem_of_le5 (h : Counter D a) {p : ℕ} (hp : p.Prime) (h5 : p ≤ 5) : p ∈ D :=
  h.primes p hp (Or.inl h5)

/-- A prime at least `5` is `5`, `7`, `11`, `13` or at least `17`. -/
theorem prime_cases {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ 17 ≤ p := by
  by_contra hc
  push Not at hc
  have : p < 17 := by omega
  interval_cases p <;> first | omega | (norm_num at hp)

/-- A singleton dividing a modulus, at a prime whose square divides no modulus, is the prime. -/
theorem sing_eq_of_dvd {p n d : ℕ} (hsq : ¬ p ^ 2 ∣ d) (hn : n ∣ d) (hs : SingletonAt p n) : n = p := by
  obtain ⟨hp, k, hk, rfl⟩ := hs
  by_cases hk1 : k = 1
  · subst hk1; exact pow_one p
  · exact absurd ((pow_dvd_pow p (by omega : 2 ≤ k)).trans hn) hsq

theorem proj_dvd (d : ℕ) : proj d ∣ d := (red_dvd 3 _).trans (half_dvd d)

theorem proj_of_not3 {d : ℕ} (h : ¬ 3 ∣ half d) : proj d = half d := by simp [proj, red, h]

theorem proj_of_three {d k : ℕ} (h : half d = 3 * k) : proj d = k := by
  simp [proj, red, h, Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]

theorem mem_erase_of_slice {d : ℕ} (hd : d ∈ slice D b v) : d ∈ D.erase 2 := by
  simp only [slice, mem_filter] at hd; exact hd.1

theorem mem_slice_of_A {d : ℕ} (hd : d ∈ D.erase 2) (hA : InA D d) : d ∈ slice D b v := by
  simp only [slice, mem_filter]; exact ⟨hd, Or.inl hA.1⟩

/-! ## Facts on a slice -/

theorem SliceCtx.cop (ctx : SliceCtx D a b v) :
    ∀ d ∈ slice D b v, ¬ 2 ∣ proj d ∧ ¬ 3 ∣ proj d :=
  slice_coprime_six D b v ctx.counter.not4 ctx.counter.not9 ctx.counter.gt

theorem SliceCtx.one_lt (ctx : SliceCtx D a b v) : ∀ d ∈ slice D b v, 1 < proj d :=
  slice_one_lt D b v ctx.counter.not4 ctx.counter.gt ctx.avoid

/-- Singleton primes on a slice are at least `5`. -/
theorem SliceCtx.sing_ge5 (ctx : SliceCtx D a b v) {d p : ℕ} (hd : d ∈ slice D b v)
    (hs : SingletonAt p (proj d)) : 5 ≤ p := by
  obtain ⟨hp, k, hk, he⟩ := hs
  have hpd : p ∣ proj d := by rw [he]; exact dvd_pow_self p (by omega)
  have h2 : p ≠ 2 := fun h => (ctx.cop d hd).1 (h ▸ hpd)
  have h3 : p ≠ 3 := fun h => (ctx.cop d hd).2 (h ▸ hpd)
  have h4 : p ≠ 4 := fun h => by rw [h] at hp; norm_num at hp
  have := hp.two_le
  omega

/-- A singleton at one of the six small primes on a slice is the prime itself. -/
theorem SliceCtx.sing_eq (ctx : SliceCtx D a b v) {d p : ℕ} (hd : d ∈ slice D b v)
    (hp6 : p ∈ sixPrimes) (hs : SingletonAt p (proj d)) : proj d = p :=
  sing_eq_of_dvd (ctx.counter.sq p hp6 d (mem_erase.1 (mem_erase_of_slice hd)).2) (proj_dvd d) hs

/-- The slice facts, unpacked. -/
theorem SliceCtx.lists (ctx : SliceCtx D a b v) :
    (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e →
      ((InBase D d ∧ InBase D e) ∨ (InA D d ∧ InA D e) ∨ (InB D b v d ∧ InB D b v e) ∨
        (InC D b v d ∧ InC D b v e)) → proj d ≠ proj e) ∧
    (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e → InA D d → InA D e →
      1 < Nat.gcd (proj d) (proj e)) ∧
    (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e → (InB D b v d ∨ InC D b v d) →
      (InB D b v e ∨ InC D b v e) → 1 < Nat.gcd (proj d) (proj e)) := by
  obtain ⟨-, -, -, -, hdist, hA, hBC, -⟩ := ctx.facts
  exact ⟨hdist, hA, hBC⟩

/-- **A singleton in `C` gives the same singleton in `B`**: the first copy of a doubled `3 d` on
the slice is in `B`, with the same projected modulus. -/
theorem SliceCtx.C_to_B (ctx : SliceCtx D a b v) {d : ℕ} (hd : d ∈ slice D b v)
    (hC : InC D b v d) : half d ∈ slice D b v ∧ InB D b v (half d) ∧ proj (half d) = proj d := by
  obtain ⟨hd2, hdD⟩ := mem_erase.1 (mem_erase_of_slice hd)
  have hodd := (half_odd_gt d (ctx.counter.gt d hdD) hd2 (ctx.counter.not4 d hdD)).1
  have hhh : half (half d) = half d := by
    show (if 2 ∣ half d then half d / 2 else half d) = half d
    rw [if_neg hodd]
  obtain ⟨h3, -, -, hhD, hbh⟩ := hC
  have hne : half d ≠ 2 := fun h => hodd (by rw [h])
  refine ⟨?_, ⟨by rw [hhh]; exact h3, hbh, Or.inl hodd⟩, by unfold proj; rw [hhh]⟩
  simp only [slice, mem_filter, mem_erase]
  exact ⟨⟨hne, hhD⟩, Or.inr hbh⟩

/-- No singleton in `B` implies no singleton in `C`. -/
theorem SliceCtx.C_nosing (ctx : SliceCtx D a b v)
    (hB : ∀ d ∈ slice D b v, InB D b v d → ¬ IsSing (proj d)) :
    ∀ d ∈ slice D b v, InC D b v d → ¬ IsSing (proj d) := by
  intro d hd hC hs
  obtain ⟨h1, h2, h3⟩ := ctx.C_to_B hd hC
  exact hB _ h1 h2 (h3 ▸ hs)

/-- In `B ∪ C`, all singletons are at the same prime. -/
theorem SliceCtx.BC_unique (ctx : SliceCtx D a b v) {d e p q : ℕ} (hd : d ∈ slice D b v)
    (he : e ∈ slice D b v) (hd' : InB D b v d ∨ InC D b v d) (he' : InB D b v e ∨ InC D b v e)
    (hp : SingletonAt p (proj d)) (hq : SingletonAt q (proj e)) : p = q := by
  by_cases hde : d = e
  · subst hde
    exact singleton_unique hp hq (by rw [Nat.gcd_self]; exact ctx.one_lt d hd)
  · exact singleton_unique hp hq (ctx.lists.2.2 d hd e he hde hd' he')

/-- In `A`, all singletons are at the same prime. -/
theorem SliceCtx.A_unique (ctx : SliceCtx D a b v) {d e p q : ℕ} (hd : d ∈ slice D b v)
    (he : e ∈ slice D b v) (hd' : InA D d) (he' : InA D e)
    (hp : SingletonAt p (proj d)) (hq : SingletonAt q (proj e)) : p = q := by
  by_cases hde : d = e
  · subst hde
    exact singleton_unique hp hq (by rw [Nat.gcd_self]; exact ctx.one_lt d hd)
  · exact singleton_unique hp hq (ctx.lists.2.1 d hd e he hde hd' he')

/-! ## Rules for singleton-free lists -/

/-- A number greater than one that is not a prime power has at least two prime factors. -/
theorem two_le_card {n : ℕ} (h1 : 1 < n) (hs : ¬ IsSing n) : 2 ≤ n.primeFactors.card := by
  by_contra hc
  push Not at hc
  rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h0
  · have : n.primeFactors = ∅ := card_eq_zero.1 (by omega)
    rcases Nat.primeFactors_eq_empty.1 this with h | h <;> omega
  · obtain ⟨p, hpf⟩ := card_eq_one.1 (by omega : n.primeFactors.card = 1)
    have hpm : p ∈ n.primeFactors := by rw [hpf]; exact mem_singleton_self p
    obtain ⟨hp, -, -⟩ := Nat.mem_primeFactors.1 hpm
    have hn := Nat.eq_prime_pow_of_unique_prime_dvd (n := n) (p := p) (by omega) (fun {q} hq hqn => by
      have : q ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqn, by omega⟩
      rw [hpf] at this; exact mem_singleton.1 this)
    apply hs
    refine ⟨p, hp, n.primeFactorsList.length, ?_, hn⟩
    by_contra h0'
    have : n.primeFactorsList.length = 0 := by omega
    rw [this, pow_zero] at hn
    omega

/-- **Rule of a singleton-free intersecting list** (Section 6), with the star centre normalized:
a star whose centre is not `5`, `7` or a prime `≥ 11` has a centre in no support (all supports are
sets of primes `≥ 5`), so it is a triangle on its three leaves. -/
theorem exists_rule (S : Finset ℕ) (f : ℕ → ℕ)
    (hint : ∀ d ∈ S, ∀ e ∈ S, d ≠ e → 1 < Nat.gcd (f d) (f e))
    (hgt : ∀ d ∈ S, 1 < f d) (h6 : ∀ d ∈ S, ¬ 2 ∣ f d ∧ ¬ 3 ∣ f d)
    (hns : ∀ d ∈ S, ¬ IsSing (f d)) :
    ∃ r : Rule ℕ, r.Distinct ∧ StarOK r ∧ ∀ d ∈ S, r.Permits (f d).primeFactors := by
  classical
  set F := S.image (fun d => (f d).primeFactors) with hFdef
  have hF : Intersecting F := by
    intro A hA B hB
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hA
    obtain ⟨e, he, rfl⟩ := mem_image.1 hB
    by_cases hde : d = e
    · subst hde
      rw [inter_self]
      exact card_pos.1 (by have := two_le_card (hgt d hd) (hns d hd); omega)
    · have hg := hint d hd e he hde
      have hq := Nat.minFac_prime (by omega : Nat.gcd (f d) (f e) ≠ 1)
      have hqd := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left (f d) (f e))
      have hqe := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right (f d) (f e))
      refine ⟨(Nat.gcd (f d) (f e)).minFac, ?_⟩
      rw [mem_inter, Nat.mem_primeFactors, Nat.mem_primeFactors]
      exact ⟨⟨hq, hqd, by have := hgt d hd; omega⟩, ⟨hq, hqe, by have := hgt e he; omega⟩⟩
  have h2 : ∀ A ∈ F, 2 ≤ A.card := by
    intro A hA
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hA
    exact two_le_card (hgt d hd) (hns d hd)
  obtain ⟨r, hrd, hrp⟩ := classify F hF h2
  have hperm : ∀ d ∈ S, r.Permits (f d).primeFactors := fun d hd => hrp _ (mem_image_of_mem _ hd)
  cases r with
  | star c x y z =>
    by_cases hc : c = 5 ∨ c = 7 ∨ (11 ≤ c ∧ c.Prime)
    · exact ⟨_, hrd, hc, hperm⟩
    · refine ⟨.triangle x y z, hrd.2.2.2, trivial, ?_⟩
      intro d hd
      have hpd := hperm d hd
      simp only [Rule.Permits] at hpd ⊢
      obtain ⟨hcard, hcS | ⟨hx, hy, -⟩⟩ := hpd
      · exfalso
        apply hc
        obtain ⟨hcp, hcd, -⟩ := Nat.mem_primeFactors.1 hcS
        have h2c : c ≠ 2 := fun h => (h6 d hd).1 (h ▸ hcd)
        have h3c : c ≠ 3 := fun h => (h6 d hd).2 (h ▸ hcd)
        have h4c : c ≠ 4 := fun h => by rw [h] at hcp; norm_num at hcp
        have := hcp.two_le
        rcases prime_cases hcp (by omega) with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨by omega, hcp⟩)
        · exact Or.inr (Or.inr ⟨by omega, hcp⟩)
        · exact Or.inr (Or.inr ⟨by omega, hcp⟩)
      · exact ⟨hcard, Or.inl ⟨hx, hy⟩⟩
  | rank4 => exact ⟨_, hrd, trivial, hperm⟩
  | triple x y z => exact ⟨_, hrd, trivial, hperm⟩
  | pair x y => exact ⟨_, hrd, trivial, hperm⟩
  | fork c x y => exact ⟨_, hrd, trivial, hperm⟩
  | triangle x y z => exact ⟨_, hrd, trivial, hperm⟩

/-- A singleton-free list on the slice whose distinct members intersect is `Free` for some key. -/
theorem SliceCtx.free_of (ctx : SliceCtx D a b v) (X : ℕ → Prop)
    (hint : ∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e → X d → X e →
      1 < Nat.gcd (proj d) (proj e))
    (hns : ∀ d ∈ slice D b v, X d → ¬ IsSing (proj d)) : ∃ k, Free D b v X k := by
  classical
  obtain ⟨r, hrd, hst, hp⟩ := exists_rule ((slice D b v).filter X) proj
    (fun d hd e he hde => hint d (mem_filter.1 hd).1 e (mem_filter.1 he).1 hde
      (mem_filter.1 hd).2 (mem_filter.1 he).2)
    (fun d hd => ctx.one_lt d (mem_filter.1 hd).1)
    (fun d hd => ctx.cop d (mem_filter.1 hd).1)
    (fun d hd => hns d (mem_filter.1 hd).1 (mem_filter.1 hd).2)
  exact ⟨keyOf r, hns, r, hrd, hst, rfl, fun d hd hX => hp d (mem_filter.2 ⟨hd, hX⟩)⟩

theorem SliceCtx.free_A (ctx : SliceCtx D a b v)
    (hns : ∀ d ∈ slice D b v, InA D d → ¬ IsSing (proj d)) : ∃ k, Free D b v (InA D) k :=
  ctx.free_of _ (fun d hd e he hde hX hY => ctx.lists.2.1 d hd e he hde hX hY) hns

theorem SliceCtx.free_B (ctx : SliceCtx D a b v)
    (hns : ∀ d ∈ slice D b v, InB D b v d → ¬ IsSing (proj d)) :
    ∃ k, Free D b v (InB D b v) k :=
  ctx.free_of _ (fun d hd e he hde hX hY => ctx.lists.2.2 d hd e he hde (Or.inl hX) (Or.inl hY))
    hns

theorem SliceCtx.free_C (ctx : SliceCtx D a b v)
    (hns : ∀ d ∈ slice D b v, InC D b v d → ¬ IsSing (proj d)) :
    ∃ k, Free D b v (InC D b v) k :=
  ctx.free_of _ (fun d hd e he hde hX hY => ctx.lists.2.2 d hd e he hde (Or.inr hX) (Or.inr hY))
    hns

/-! ## Centring on a slice -/

/-- A singleton at `p` in `B ∪ C` centres `B ∪ C` at `p` (`case1_centred`). -/
theorem SliceCtx.BC_centred (ctx : SliceCtx D a b v) {d₀ p : ℕ} (hd₀ : d₀ ∈ slice D b v)
    (h₀ : InB D b v d₀ ∨ InC D b v d₀) (hs : SingletonAt p (proj d₀)) :
    ∀ e ∈ slice D b v, (InB D b v e ∨ InC D b v e) → p ∣ proj e := by
  have key : ∀ x, (InB D b v x ∨ InC D b v x) → 3 ∣ half x ∧ b x ≡ v [ZMOD 3] := by
    intro x hx
    rcases hx with h | h
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.1, h.2.2.1⟩
  intro e he he'
  exact case1_centred D a ctx.counter.ndcs ctx.counter.not4 b ctx.parity v
    (mem_erase_of_slice hd₀) (key d₀ h₀).1 (key d₀ h₀).2 hs e (mem_erase_of_slice he)
    (key e he').1 (key e he').2

/-- A singleton at `p` in `A` (on the odd side) centres `A` at `p`. -/
theorem SliceCtx.A_centred (ctx : SliceCtx D a b v) {d₀ p : ℕ} (hd₀ : d₀ ∈ D.erase 2)
    (hA : InA D d₀) (hs : SingletonAt p (half d₀)) :
    ∀ e ∈ slice D b v, InA D e → p ∣ proj e := by
  intro e he hAe
  rw [proj_of_not3 hAe.1]
  exact case3_doubled_centred D a ctx.counter.ndcs (ctx.counter.primes 2 Nat.prime_two
    (Or.inl (by norm_num))) ctx.counter.not4 hd₀ hA hs e (mem_erase_of_slice he) hAe.2.1

/-- A singleton at `p ≠ 3` in `A` puts `p` into every member of `C`. -/
theorem SliceCtx.C_centred (ctx : SliceCtx D a b v) {d₀ p : ℕ} (hd₀ : d₀ ∈ D.erase 2)
    (hA : InA D d₀) (hs : SingletonAt p (half d₀)) (hp3 : p ≠ 3) :
    ∀ e ∈ slice D b v, InC D b v e → p ∣ proj e := by
  intro e he hC
  have hpe := case3_doubled_centred D a ctx.counter.ndcs (ctx.counter.primes 2 Nat.prime_two
    (Or.inl (by norm_num))) ctx.counter.not4 hd₀ hA hs e (mem_erase_of_slice he) hC.2.1
  obtain ⟨k, hk⟩ := hC.1
  rw [proj_of_three hk]
  rw [hk] at hpe
  exact ((Nat.Prime.dvd_mul hs.1).1 hpe).resolve_left fun h =>
    hp3 ((Nat.prime_dvd_prime_iff_eq hs.1 Nat.prime_three).1 h)

/-- If `3 p` and `6 p` are moduli, `A` is centred at `p` (`case2_two_copies`). -/
theorem SliceCtx.A_centred_of_copies (ctx : SliceCtx D a b v) {p : ℕ} (hp : p.Prime)
    (h3p : 3 * p ∈ D) (h6p : 6 * p ∈ D) : ∀ e ∈ slice D b v, InA D e → p ∣ proj e := by
  intro e he hAe
  rw [proj_of_not3 hAe.1]
  exact (case2_two_copies D a ctx.counter.ndcs (ctx.counter.primes 2 Nat.prime_two
    (Or.inl (by norm_num))) ctx.counter.not4 b ctx.parity (b (3 * p)) hp h3p h6p
    (Int.ModEq.refl _)).1 e (mem_erase_of_slice he) hAe

end Assembly
end NDCS
