/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 5: the count envelope, the cap lemma and the chord bound

Section 5 of the paper ("Bounds using initial coordinates") bounds the number `F` of eligible moduli at
the stage of an outside prime `q` by a count over the initial coordinates, and refines it by caps.

1. **The envelope** (`envelope`, `envelope_lists`). A modulus `m q^b` at the stage of `q` has a core part
   `S` (the core primes dividing `m`) and an ordinary part `n`. Given exponent bounds `X_p` at the
   ordinary primes and core indicators `I_c`, the pair is eligible when every exponent of `n` is at
   most `X_p` and `I_c = 1` for `c ∈ S`. If at most `m_S` (list, modulus) pairs share a core part
   `S ≠ ∅` and an ordinary part, and at most one shares the empty core part and an ordinary part, then
   the number of eligible pairs is at most
   `(1 + ∑_{S ≠ ∅} m_S ∏_{c ∈ S} I_c) · ∏_p (1 + X_p) = H · ∏_p (1 + X_p)`.
   With binary `X_p` this is the paper's unrestricted count `H 2^{J'}`. The version `envelope_lists`
   takes a family of lists with distinct moduli and a bound on the number of lists containing a given
   modulus, and needs only that the core part and the ordinary part determine the modulus.
   *Use:* this bounds `F` at every stage of the grid cases (`5t`, `5f`, `7f`, `7n`, `7m`, the two-centre
   grids and the `3,5` grids) before applying `φ_q`.

2. **The cap lemma** (`cap_card`, `cap_card_digits`). "For fixed `S`, count the distinct outside primes
   `q` for which a modulus with exactly that core part and outside factor `q^b` occurs. Two different
   outside primes force different tuples of core digits by ND. Thus the count is at most
   `∏_{i ∈ S} r_i`." We state it for an indexed ND family (`IsNDFam`): moduli `(∏_{c ∈ S} c) · q^b` with
   `q` prime and the residue modulo every `c ∈ S` in a set `R_c`. Then the number of distinct `q` is at
   most `∏_{c ∈ S} #R_c`. In `cap_card_digits` the set `R_c` is the set of digits modulo `c` not used
   by any class of modulus `c` in the family (the copies of the prime class `c`), so the count is at most
   `∏_{c ∈ S} (c - #used_c) = ∏ r_c`.
   *Use:* this justifies the caps `c_S` in the tables of Sections 5 and 7 *when* the moduli being
   compared are exactly `(∏_{c ∈ S} c) · q^e` in one ND family (same list, or same slice fibre after
   restriction). It does not cover core primes occurring squared (e.g. `9q`, `9q'`, which need
   Lemma 3's one lift per first digit) or moduli from different lists whose gcd carries extra
   `{2,3}`-factors; each application in the glue must check it is in the covered setting.

3. **The chord bound** (`chord_le`, `phi_convexOn`, `cap_split`, `sum_le_cap`). For convex `φ` and
   `0 ≤ z ≤ R`, `φ(M + z) - φ(M) ≤ (z / R)(φ(M + R) - φ(M))`; `φ_q` of `NDCS/Stage.lean` is convex.
   Hence, with `R = ∑ z_S` over the capped parts and `F ≤ M + ∑_{S present} z_S`, the cost
   `φ_q(F)` is at most `φ_q(M) + ∑_{S present} (z_S / R)(φ_q(M + R) - φ_q(M))`, which is
   equation `eq:cap` (with zero contribution when `R = 0`, automatic in Lean since `x / 0 = 0`).
   Finally a part present at no more than `c_S` stages contributes at most the `c_S` largest
   increments: `sum_le_cap` gives this in the threshold form `c λ + ∑_q (g_q - λ)₊`, which equals the
   sum of the `c` largest values `g_q` when `λ` is the `c`-th largest one.
   *Use:* `cap_split` is applied pointwise at each stage before taking expectations; `sum_le_cap` then
   bounds the sum over the stages of the expected increments of one capped part.
-/
import NDCS.Basic
import NDCS.NormalForm
import NDCS.Stage
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.Convex.Function

namespace NDCS

open Finset

/-! ## 1. The envelope -/

section envelope

/-- The ordinary parts allowed by the exponent bounds `X` on the ordinary primes `O`: all products
`∏_{p ∈ O} p^{f_p}` with `f_p ≤ X_p`. -/
def ordGrid (O : Finset ℕ) (X : ℕ → ℕ) : Finset ℕ :=
  (O.pi fun p => range (X p + 1)).image fun f => ∏ p ∈ O.attach, (p : ℕ) ^ f p.1 p.2

theorem card_ordGrid_le (O : Finset ℕ) (X : ℕ → ℕ) :
    (ordGrid O X).card ≤ ∏ p ∈ O, (1 + X p) := by
  unfold ordGrid
  refine card_image_le.trans ?_
  rw [card_pi]
  exact le_of_eq (prod_congr rfl fun p _ => by rw [card_range, add_comm])

/-- Every positive `n` whose prime factors lie in `O` with exponents at most `X` is in the grid. -/
theorem mem_ordGrid (O : Finset ℕ) (X : ℕ → ℕ) {n : ℕ} (hn : n ≠ 0) (hO : n.primeFactors ⊆ O)
    (hX : ∀ p, n.factorization p ≤ X p) : n ∈ ordGrid O X := by
  unfold ordGrid
  refine mem_image.2 ⟨fun p _ => n.factorization p, ?_, ?_⟩
  · exact mem_pi.2 fun p _ => mem_range.2 (Nat.lt_succ_of_le (hX p))
  · rw [prod_attach (s := O) (f := fun p => p ^ n.factorization p)]
    have h : ∏ x ∈ n.primeFactors, x ^ n.factorization x = n := by
      simpa using Nat.prod_factorization_pow_eq_self hn
    refine Eq.trans (prod_subset hO ?_).symm h
    intro p _ hp
    have : n.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    rw [this, pow_zero]

/-- Eligibility of a (list, modulus) pair for exponent bounds `X` and core indicators `I`: the
ordinary exponents are at most `X`, and every core prime of the core part has `I_c = 1`. -/
def Eligible {α : Type*} (core : α → Finset ℕ) (ord : α → ℕ) (X I : ℕ → ℕ) (x : α) : Prop :=
  (∀ p, (ord x).factorization p ≤ X p) ∧ ∀ c ∈ core x, I c = 1

open Classical in
/-- **The envelope.** Objects `x ∈ P` (pairs of a list and a modulus) have a core part `core x ⊆ C`
and a positive ordinary part `ord x` with prime factors in `O`. At most `mult S` objects share a
nonempty core part `S` and an ordinary part, and at most one shares the empty core part and an ordinary
part. Then the number of eligible objects is at most `H ∏_{p ∈ O} (1 + X_p)` with
`H = 1 + ∑_{S ≠ ∅} mult S ∏_{c ∈ S} I_c`. -/
theorem envelope {α : Type*} [DecidableEq α] (P : Finset α) (core : α → Finset ℕ) (ord : α → ℕ)
    (C O : Finset ℕ) (X I : ℕ → ℕ) (mult : Finset ℕ → ℕ)
    (hcore : ∀ x ∈ P, core x ⊆ C)
    (hord : ∀ x ∈ P, ord x ≠ 0 ∧ (ord x).primeFactors ⊆ O)
    (hmult : ∀ S, S ≠ ∅ → ∀ n, (P.filter fun x => core x = S ∧ ord x = n).card ≤ mult S)
    (hempty : ∀ n, (P.filter fun x => core x = ∅ ∧ ord x = n).card ≤ 1) :
    (P.filter (Eligible core ord X I)).card ≤
      (1 + ∑ S ∈ C.powerset.erase ∅, mult S * ∏ c ∈ S, I c) * ∏ p ∈ O, (1 + X p) := by
  classical
  set T := C.filter fun c => I c = 1
  set G := ordGrid O X
  let mult' : Finset ℕ → ℕ := fun S => if S = ∅ then 1 else mult S
  set E := P.filter (Eligible core ord X I)
  have hmaps : ∀ x ∈ E, (core x, ord x) ∈ T.powerset ×ˢ G := by
    intro x hx
    obtain ⟨hxP, hX, hI⟩ := mem_filter.1 hx
    refine mem_product.2 ⟨mem_powerset.2 fun c hc => mem_filter.2 ⟨hcore x hxP hc, hI c hc⟩, ?_⟩
    exact mem_ordGrid O X (hord x hxP).1 (hord x hxP).2 hX
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ b ∈ T.powerset ×ˢ G, (E.filter fun x => (core x, ord x) = b).card ≤ mult' b.1 := by
    intro b _
    have hsub : E.filter (fun x => (core x, ord x) = b) ⊆
        P.filter fun x => core x = b.1 ∧ ord x = b.2 := by
      intro x hx
      obtain ⟨hxE, hxb⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨(mem_filter.1 hxE).1, ?_, ?_⟩ <;> rw [← hxb]
    refine (card_le_card hsub).trans ?_
    by_cases hS : b.1 = ∅
    · simp only [mult', if_pos hS]; rw [hS]; exact hempty _
    · simp only [mult', if_neg hS]; exact hmult _ hS _
  refine (sum_le_sum hfib).trans ?_
  rw [sum_product]
  simp only [sum_const, smul_eq_mul]
  rw [← mul_sum, mul_comm]
  · apply Nat.mul_le_mul _ (card_ordGrid_le O X)
    rw [← add_sum_erase _ _ (empty_mem_powerset T)]
    simp only [mult', if_pos rfl]
    apply Nat.add_le_add_left
    calc ∑ S ∈ T.powerset.erase ∅, (if S = ∅ then 1 else mult S)
        = ∑ S ∈ T.powerset.erase ∅, mult S * ∏ c ∈ S, I c := by
          refine sum_congr rfl fun S hS => ?_
          obtain ⟨hS0, hST⟩ := mem_erase.1 hS
          rw [if_neg hS0, prod_eq_one fun c hc => (mem_filter.1 (mem_powerset.1 hST hc)).2, mul_one]
      _ ≤ ∑ S ∈ C.powerset.erase ∅, mult S * ∏ c ∈ S, I c := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro S hS
            obtain ⟨hS0, hST⟩ := mem_erase.1 hS
            exact mem_erase.2 ⟨hS0, mem_powerset.2 ((mem_powerset.1 hST).trans (filter_subset _ _))⟩
          · intros; exact Nat.zero_le _

open Classical in
/-- **The envelope for lists.** Lists `L i` (`i ∈ Ls`) are finite sets of moduli, so each list has
distinct moduli. Suppose the core part and the ordinary part determine a modulus, and at most `mult S`
lists contain a given modulus with nonempty core part `S`, at most one if the core part is empty. Then
the number of eligible (list, modulus) pairs is at most `H ∏_{p ∈ O} (1 + X_p)`. -/
theorem envelope_lists {ι : Type*} [DecidableEq ι] (Ls : Finset ι) (L : ι → Finset ℕ)
    (core : ℕ → Finset ℕ) (ord : ℕ → ℕ) (C O : Finset ℕ) (X I : ℕ → ℕ) (mult : Finset ℕ → ℕ)
    (hcore : ∀ i ∈ Ls, ∀ m ∈ L i, core m ⊆ C)
    (hord : ∀ i ∈ Ls, ∀ m ∈ L i, ord m ≠ 0 ∧ (ord m).primeFactors ⊆ O)
    (hdet : ∀ i ∈ Ls, ∀ m ∈ L i, ∀ j ∈ Ls, ∀ m' ∈ L j, core m = core m' → ord m = ord m' → m = m')
    (hmult : ∀ m, core m ≠ ∅ → (Ls.filter fun i => m ∈ L i).card ≤ mult (core m))
    (hempty : ∀ m, core m = ∅ → (Ls.filter fun i => m ∈ L i).card ≤ 1) :
    ((Ls.sigma L).filter (Eligible (fun x : (Σ _ : ι, ℕ) => core x.2)
      (fun x : (Σ _ : ι, ℕ) => ord x.2) X I)).card ≤
      (1 + ∑ S ∈ C.powerset.erase ∅, mult S * ∏ c ∈ S, I c) * ∏ p ∈ O, (1 + X p) := by
  classical
  -- every fibre over a key lies over one modulus
  have hfib : ∀ S n, ((Ls.sigma L).filter fun x => core x.2 = S ∧ ord x.2 = n).card ≤
      if S = ∅ then 1 else mult S := by
    intro S n
    set Fb := (Ls.sigma L).filter fun x => core x.2 = S ∧ ord x.2 = n
    rcases Fb.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
    · rw [h, card_empty]; exact Nat.zero_le _
    obtain ⟨hx0P, hx0S, hx0n⟩ := mem_filter.1 hx0
    obtain ⟨hi0, hm0⟩ := mem_sigma.1 hx0P
    have hsame : ∀ x ∈ Fb, x.2 = x0.2 := by
      intro x hx
      obtain ⟨hxP, hxS, hxn⟩ := mem_filter.1 hx
      obtain ⟨hi, hm⟩ := mem_sigma.1 hxP
      exact hdet _ hi _ hm _ hi0 _ hm0 (hxS.trans hx0S.symm) (hxn.trans hx0n.symm)
    have hle : Fb.card ≤ (Ls.filter fun i => x0.2 ∈ L i).card := by
      refine card_le_card_of_injOn (fun x => x.1) ?_ ?_
      · intro x hx
        obtain ⟨hxP, -⟩ := mem_filter.1 (mem_coe.1 hx)
        obtain ⟨hi, hm⟩ := mem_sigma.1 hxP
        exact mem_coe.2 (mem_filter.2 ⟨hi, hsame x (mem_coe.1 hx) ▸ hm⟩)
      · intro x hx y hy hxy
        have h1 := hsame x (mem_coe.1 hx)
        have h2 := hsame y (mem_coe.1 hy)
        obtain ⟨x1, x2⟩ := x
        obtain ⟨y1, y2⟩ := y
        simp only at hxy h1 h2
        subst hxy; subst h1; subst h2; rfl
    refine hle.trans ?_
    by_cases hS : S = ∅
    · rw [if_pos hS]; exact hempty _ (hx0S.trans hS)
    · rw [if_neg hS, ← hx0S]; exact hmult _ (hx0S ▸ hS)
  refine envelope (Ls.sigma L) (fun x : (Σ _ : ι, ℕ) => core x.2) (fun x : (Σ _ : ι, ℕ) => ord x.2) C O X I mult ?_ ?_ ?_ ?_
  · intro x hx; obtain ⟨hi, hm⟩ := mem_sigma.1 hx; exact hcore _ hi _ hm
  · intro x hx; obtain ⟨hi, hm⟩ := mem_sigma.1 hx; exact hord _ hi _ hm
  · intro S hS n; simpa [if_neg hS] using hfib S n
  · intro n; simpa using hfib ∅ n

end envelope

/-! ## 2. The cap lemma -/

section cap

variable {ι : Type*}

/-- Two moduli `s q^e` and `s q'^{e'}` with distinct primes `q ≠ q'` have gcd `s`. -/
theorem gcd_core_mul_pow (s q q' e e' : ℕ) (hq : q.Prime) (hq' : q'.Prime) (hne : q ≠ q') :
    Nat.gcd (s * q ^ e) (s * q' ^ e') = s := by
  rw [Nat.gcd_mul_left, Nat.Coprime.pow e e' ((Nat.coprime_primes hq hq').2 hne), mul_one]

/-- Residues agreeing modulo every prime of `S` agree modulo their product. -/
theorem modEq_prod_of_forall (S : Finset ℕ) (hS : ∀ c ∈ S, c.Prime) (u v : ℤ)
    (h : ∀ c ∈ S, u % (c : ℤ) = v % (c : ℤ)) : u ≡ v [ZMOD ((∏ c ∈ S, c : ℕ) : ℤ)] := by
  apply (Int.modEq_iff_dvd).2
  rw [Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro c hc c' hc' hcc'
    exact Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (hS c hc) (hS c' hc')).2 hcc')
  · intro c _
    exact Int.ModEq.dvd (h c ‹_›)

theorem one_lt_prod_primes (S : Finset ℕ) (hS : ∀ c ∈ S, c.Prime) (hne : S.Nonempty) :
    1 < ∏ c ∈ S, c := by
  obtain ⟨c, hc⟩ := hne
  have hpos : 0 < ∏ c ∈ S, c := prod_pos fun c hc => (hS c hc).pos
  have : c ≤ ∏ c ∈ S, c := Nat.le_of_dvd hpos (dvd_prod_of_mem _ hc)
  exact lt_of_lt_of_le (hS c hc).one_lt this

/-- **The cap lemma.** In an ND family, take the members `w ∈ W` whose modulus is
`(∏_{c ∈ S} c) · q_w^{e_w}` with `q_w` prime and `S` a nonempty set of primes (the core part). If the
digit of `w` modulo each `c ∈ S` lies in `R_c`, then the number of distinct outside primes `q_w` is at
most `∏_{c ∈ S} #R_c`: two different outside primes force different tuples of core digits. -/
theorem cap_card (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (hND : IsNDFam I n b)
    (S : Finset ℕ) (hS : ∀ c ∈ S, c.Prime) (hSne : S.Nonempty) (R : ℕ → Finset ℤ)
    (W : Finset ι) (hW : W ⊆ I) (out e : ι → ℕ) (hout : ∀ w ∈ W, (out w).Prime)
    (hform : ∀ w ∈ W, n w = (∏ c ∈ S, c) * out w ^ e w)
    (hdig : ∀ w ∈ W, ∀ c ∈ S, b w % (c : ℤ) ∈ R c) :
    (W.image out).card ≤ ∏ c ∈ S, (R c).card := by
  classical
  -- different outside primes force different digit tuples
  have key : ∀ w ∈ W, ∀ w' ∈ W, (∀ c ∈ S, b w % (c : ℤ) = b w' % (c : ℤ)) → out w = out w' := by
    intro w hw w' hw' hdw
    by_contra hne
    have hww : w ≠ w' := fun h => hne (h ▸ rfl)
    have hg : Nat.gcd (n w) (n w') = ∏ c ∈ S, c := by
      rw [hform w hw, hform w' hw']
      exact gcd_core_mul_pow _ _ _ _ _ (hout w hw) (hout w' hw') hne
    have h1 : 1 < Nat.gcd (n w) (n w') := hg ▸ one_lt_prod_primes S hS hSne
    have hm : b w ≡ b w' [ZMOD ((Nat.gcd (n w) (n w') : ℕ) : ℤ)] := by
      rw [hg]; exact modEq_prod_of_forall S hS _ _ hdw
    obtain ⟨x, hx⟩ := (classes_meet_iff (b w) (b w') (n w) (n w')).2 hm
    exact hND w (hW hw) w' (hW hw') hww h1 x hx
  let dig : ι → ((c : ℕ) → c ∈ S → ℤ) := fun w c _ => b w % (c : ℤ)
  let f : ℕ → ((c : ℕ) → c ∈ S → ℤ) := fun q =>
    if h : ∃ w ∈ W, out w = q then dig (Classical.choose h) else fun _ _ => 0
  rw [← card_pi]
  refine card_le_card_of_injOn f ?_ ?_
  · intro q hq
    obtain ⟨w, hw, rfl⟩ := mem_image.1 (mem_coe.1 hq)
    have h : ∃ v ∈ W, out v = out w := ⟨w, hw, rfl⟩
    have hspec := Classical.choose_spec h
    simp only [f, dif_pos h]
    exact mem_coe.2 (mem_pi.2 fun c hc => hdig _ hspec.1 c hc)
  · intro q hq q' hq' hff
    obtain ⟨w, hw, rfl⟩ := mem_image.1 (mem_coe.1 hq)
    obtain ⟨w', hw', rfl⟩ := mem_image.1 (mem_coe.1 hq')
    have h : ∃ v ∈ W, out v = out w := ⟨w, hw, rfl⟩
    have h' : ∃ v ∈ W, out v = out w' := ⟨w', hw', rfl⟩
    simp only [f, dif_pos h, dif_pos h'] at hff
    have e1 := (Classical.choose_spec h).2
    have e2 := (Classical.choose_spec h').2
    rw [← e1, ← e2]
    apply key _ (Classical.choose_spec h).1 _ (Classical.choose_spec h').1
    intro c hc
    exact congr_fun (congr_fun hff c) hc

/-- The digits modulo `c` used by the classes of modulus `c` in the family (the copies of the prime
class `c`). -/
def usedDigits (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (c : ℕ) : Finset ℤ :=
  (I.filter fun j => n j = c).image fun j => b j % (c : ℤ)

/-- **The cap lemma with remaining digits.** With `r_c = c - #(digits used by copies of c)` remaining
digits, at most `∏_{c ∈ S} r_c` distinct outside primes `q` occur in moduli `(∏_{c ∈ S} c) q^e`,
`e ≥ 1`. -/
theorem cap_card_digits [DecidableEq ι] (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (hND : IsNDFam I n b)
    (S : Finset ℕ) (hS : ∀ c ∈ S, c.Prime) (hSne : S.Nonempty)
    (W : Finset ι) (hW : W ⊆ I) (out e : ι → ℕ) (hout : ∀ w ∈ W, (out w).Prime)
    (he : ∀ w ∈ W, 1 ≤ e w) (hform : ∀ w ∈ W, n w = (∏ c ∈ S, c) * out w ^ e w) :
    (W.image out).card ≤ ∏ c ∈ S, (c - (usedDigits I n b c).card) := by
  classical
  let R : ℕ → Finset ℤ := fun c => Ico 0 (c : ℤ) \ usedDigits I n b c
  have hsub : ∀ c ∈ S, usedDigits I n b c ⊆ Ico 0 (c : ℤ) := by
    intro c hc d hd
    obtain ⟨j, -, rfl⟩ := mem_image.1 hd
    have hc0 : (0 : ℤ) < c := by exact_mod_cast (hS c hc).pos
    exact mem_Ico.2 ⟨Int.emod_nonneg _ hc0.ne', Int.emod_lt_of_pos _ hc0⟩
  have hR : ∀ c ∈ S, (R c).card = c - (usedDigits I n b c).card := by
    intro c hc
    have h := card_sdiff_add_card_eq_card (hsub c hc)
    have : (Ico 0 (c : ℤ)).card = c := by simp
    simp only [R]; omega
  rw [← prod_congr rfl hR]
  refine cap_card I n b hND S hS hSne R W hW out e hout hform ?_
  intro w hw c hc
  have hc0 : (0 : ℤ) < c := by exact_mod_cast (hS c hc).pos
  refine mem_sdiff.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ hc0.ne', Int.emod_lt_of_pos _ hc0⟩, ?_⟩
  intro hu
  obtain ⟨j, hj, hjd⟩ := mem_image.1 hu
  obtain ⟨hjI, hjc⟩ := mem_filter.1 hj
  have hcs : c ∣ ∏ c ∈ S, c := dvd_prod_of_mem _ hc
  have hdvd : c ∣ n w := by rw [hform w hw]; exact dvd_mul_of_dvd_left hcs _
  -- `n w > c`, so `w ≠ j`
  have hlt : c < n w := by
    have hspos : 0 < ∏ c ∈ S, c := prod_pos fun c hc => (hS c hc).pos
    have hsc : c ≤ ∏ c ∈ S, c := Nat.le_of_dvd hspos hcs
    have hq : 2 ≤ out w ^ e w := by
      calc 2 ≤ out w := (hout w hw).two_le
        _ = out w ^ 1 := (pow_one _).symm
        _ ≤ out w ^ e w := Nat.pow_le_pow_right (hout w hw).pos (he w hw)
    rw [hform w hw]
    nlinarith
  have hwj : w ≠ j := by rintro rfl; omega
  have hg : Nat.gcd (n w) (n j) = c := by rw [hjc]; exact Nat.gcd_eq_right hdvd
  have h1 : 1 < Nat.gcd (n w) (n j) := hg ▸ (hS c hc).one_lt
  obtain ⟨x, hx⟩ := (classes_meet_iff (b w) (b j) (n w) (n j)).2 (by rw [hg]; exact hjd.symm)
  exact hND w (hW hw) j hjI hwj h1 x hx

end cap

/-! ## 3. The chord bound -/

section chord

/-- **The chord.** For convex `f` and `0 ≤ z ≤ R`, `f(M + z) - f(M) ≤ (z / R)(f(M + R) - f(M))`. -/
theorem chord_le {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (M R z : ℝ) (hR : 0 < R) (hz0 : 0 ≤ z)
    (hzR : z ≤ R) : f (M + z) - f M ≤ z / R * (f (M + R) - f M) := by
  have hθ0 : 0 ≤ z / R := div_nonneg hz0 hR.le
  have hθ1 : z / R ≤ 1 := (div_le_one hR).2 hzR
  have h := hf.2 (Set.mem_univ M) (Set.mem_univ (M + R)) (sub_nonneg.2 hθ1) hθ0 (by ring)
  have hpt : (1 - z / R) • M + (z / R) • (M + R) = M + z := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hpt] at h
  simp only [smul_eq_mul] at h
  linarith

/-- `φ_q(x) = (2x - t)₊ / (2P - t)` is convex. -/
theorem phi_convexOn (P t : ℝ) (hd : 0 < 2 * P - t) : ConvexOn ℝ Set.univ (phi P t) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [phi, pos, smul_eq_mul]
  have key : max (2 * (a * x + b * y) - t) 0 ≤ a * max (2 * x - t) 0 + b * max (2 * y - t) 0 := by
    apply max_le
    · have e : 2 * (a * x + b * y) - t = a * (2 * x - t) + b * (2 * y - t) := by
        linear_combination t * hab
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  rw [show a * (max (2 * x - t) 0 / (2 * P - t)) + b * (max (2 * y - t) 0 / (2 * P - t)) =
      (a * max (2 * x - t) 0 + b * max (2 * y - t) 0) / (2 * P - t) by ring]
  exact div_le_div_of_nonneg_right key hd.le

/-- **The split into capped parts (equation `eq:cap`).** Let `K` be the capped parts with weights
`z_S ≥ 0`, `R = ∑_{S ∈ K} z_S`, and `A ⊆ K` the capped parts present at this stage. If the count is
`F ≤ M + ∑_{S ∈ A} z_S`, then for convex nondecreasing `f`,
`f(F) ≤ f(M) + ∑_{S ∈ A} (z_S / R)(f(M + R) - f(M))`. -/
theorem cap_split {κ : Type*} {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f)
    (K A : Finset κ) (hA : A ⊆ K) (z : κ → ℝ) (hz : ∀ S ∈ K, 0 ≤ z S) (M F : ℝ)
    (hF : F ≤ M + ∑ S ∈ A, z S) :
    f F ≤ f M + ∑ S ∈ A, z S / (∑ S ∈ K, z S) * (f (M + ∑ S ∈ K, z S) - f M) := by
  rw [← sum_mul, ← sum_div]
  set R := ∑ S ∈ K, z S
  set zA := ∑ S ∈ A, z S
  have hzA0 : 0 ≤ zA := sum_nonneg fun S hS => hz S (hA hS)
  have hzAR : zA ≤ R := sum_le_sum_of_subset_of_nonneg hA fun S hS _ => hz S hS
  rcases (hzA0.trans hzAR).lt_or_eq with hR | hR
  · have := chord_le hf M R zA hR hzA0 hzAR
    have := hmono hF
    linarith
  · have h0 : zA = 0 := le_antisymm (hR ▸ hzAR) hzA0
    rw [h0, zero_div, zero_mul, add_zero]
    exact hmono (by linarith)

/-- `cap_split` for the cost function `φ_q`. -/
theorem phi_cap_split {κ : Type*} (P t : ℝ) (hd : 0 < 2 * P - t)
    (K A : Finset κ) (hA : A ⊆ K) (z : κ → ℝ) (hz : ∀ S ∈ K, 0 ≤ z S) (M F : ℝ)
    (hF : F ≤ M + ∑ S ∈ A, z S) :
    phi P t F ≤ phi P t M +
      ∑ S ∈ A, z S / (∑ S ∈ K, z S) * (phi P t (M + ∑ S ∈ K, z S) - phi P t M) :=
  cap_split (phi_convexOn P t hd) (fun _ _ h => phi_mono P t hd h) K A hA z hz M F hF

/-- **Only the `c` largest increments.** If a capped part is present at a set `A` of at most `c`
stages among `Q`, its increments `g` add up to at most `c λ + ∑_{q ∈ Q} (g_q - λ)₊` for every
`λ ≥ 0`; for `g ≥ 0` and `λ` the `c`-th largest value this is the sum of the `c` largest. -/
theorem sum_le_cap {σ : Type*} (Q A : Finset σ) (hA : A ⊆ Q) (c : ℕ) (hc : A.card ≤ c)
    (g : σ → ℝ) (l : ℝ) (hl : 0 ≤ l) :
    ∑ q ∈ A, g q ≤ c * l + ∑ q ∈ Q, pos (g q - l) := by
  calc ∑ q ∈ A, g q ≤ ∑ q ∈ A, (l + pos (g q - l)) :=
        sum_le_sum fun q _ => by have := le_max_left (g q - l) 0; simp only [pos]; linarith
    _ = A.card * l + ∑ q ∈ A, pos (g q - l) := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ c * l + ∑ q ∈ Q, pos (g q - l) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hl
        · exact sum_le_sum_of_subset_of_nonneg hA fun q _ _ => pos_nonneg _

end chord

end NDCS
