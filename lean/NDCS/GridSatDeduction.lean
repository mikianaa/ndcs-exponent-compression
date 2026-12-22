/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 5: the saturation deduction `eq:sat`

The paper (Section 5, "One small centre"): *In a saturated case the set `Q` of outside primes
using a pair `p q^b` fills all available digits of the actual centre. Every remaining modulus `pd`
must then have `d` divisible by a member of `Q`. Indeed, a class using the same digit as `p q^b`
would otherwise meet it.* Then, conditional on centre success, with `i` previous binary successes
in `Q` and `j` outside it, the cost is lowered relative to the full count by at least
`min((2(1+m)2^{i+j} - t)₊, 2m 2^j) / D_q` (`eq:sat`), the `|Q|` most probable previous positions
are put into `Q` by an exchange argument, and the largest `|Q|` deductions are left unapplied.

This file proves the mathematical pieces of that argument; the program `single()` and its
soundness are in `NDCS/GridSat.lean`.

1. **Saturation forces a divisor** (`sat_forces_divisor`, and `sat_forces_divisor_fam` for indexed
   families). In an ND system, let `p` be prime and suppose every digit `σ` of a set `A` (the
   available digits of the centre) is the residue modulo `p` of a class `p q^b ∈ D` with `b ≥ 1`
   and `q ∈ Q` prime. Then every modulus `p d ∈ D` whose residue modulo `p` lies in `A` has `d`
   divisible by some `q ∈ Q`. (If `q ∤ d` then `gcd(pd, pq^b) = p`, the residues agree modulo `p`,
   so the classes meet by `classes_meet_iff`, contradicting ND.)
2. **The forbidden count** (`sat_count`). Ordinary parts are counted in the grid
   `ordGrid O X` (exponent `≤ X_p` at each previous prime `p ∈ O`). If every ordinary
   part in a set `A` is divisible by a member of `Q`, then
   `#A + 2^j ≤ ∏_{p ∈ O} (1 + X_p)`, `j = #{p ∈ O \ Q : X_p ≥ 1}`: the `2^j` squarefree
   products of the successful positions outside `Q` are all forbidden ("All `2^j` outside-only
   selections are forbidden in the centred part"). With `m` lists in the centred part, the count
   `(1 + m) ∏ (1 + X_p)` of the full row is lowered by at least `m 2^j`.
3. **The deduction** (`phi_sub_eq`, `phi_sat_eq`). For the stage cost `φ_q` of `NDCS.Stage`,
   `φ(x) - φ(x - y) = min((2x - t)₊, 2y) / (2P - t)` for `y ≥ 0`; with `x = (1+m)2^{i+j}` and
   `y = m 2^j` this is `GridSat.cmin t m i j / d`, the term of `eq:sat` used by `single()`.
4. **Monotonicity and exchange** (`cmin_mono_left`, `cmin_mono_right`, `cmin_shift`,
   `exchange_two`). The deduction grows with `i` and with `j` ("extra exponent choices increase
   both the full and the forbidden counts"), and decreases when a success moves into `Q`
   (`cmin (i+1) j ≤ cmin i (j+1)`). Consequently, for two independent positions with success
   probabilities `p ≥ p'` and the other positions fixed, putting the more probable one into `Q`
   gives the smaller expected deduction (`exchange_two`, "conditioning on all but two positions and
   exchanging the outcomes with exactly one success"). The kernel check
   `GridSat.mostProbable` (in `NDCS/GridSat5f.lean`, …) verifies that the first `|Q|` non-skipped
   stages are the most probable ones.

*Not formalized here*: the iteration of `exchange_two` over all positions (from any `Q` to the
first `|Q|` stages), the conditioning on the centre in the probability space of `Distortion`, and
the replacement of the binary success counts by the aligned laws; the program bound of
`GridSat.satGo_sound` is stated for the resulting exact quantity.
-/
import NDCS.GridSat
import NDCS.GridEnvelope
import Mathlib.Data.Nat.Squarefree

namespace NDCS

namespace GridSat

open Finset

/-! ### 1. Saturation forces a divisor -/

/-- `gcd(p d, p q^b) = p` when the prime `q` does not divide `d`. -/
theorem gcd_sat (p d q b : ℕ) (hq : q.Prime) (hqd : ¬ q ∣ d) :
    Nat.gcd (p * d) (p * q ^ b) = p := by
  rw [Nat.gcd_mul_left]
  have : Nat.Coprime d (q ^ b) :=
    Nat.Coprime.pow_right b ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqd))
  rw [this, mul_one]

/-- **Saturation forces a divisor (system form).** In an ND system `(D, a)`, let `p` be prime and
let every digit `σ ∈ A` be the residue modulo `p` of some class `p q^b ∈ D` with `b ≥ 1` and
`q ∈ Q` prime. Then every modulus `p d ∈ D` whose residue modulo `p` is in `A` has `d` divisible by
a member of `Q`. -/
theorem sat_forces_divisor (D : Finset ℕ) (a : ℕ → ℤ) (hND : IsND D a) (p : ℕ) (hp : p.Prime)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (A : Set ℤ)
    (hsat : ∀ σ ∈ A, ∃ q ∈ Q, ∃ b, 1 ≤ b ∧ p * q ^ b ∈ D ∧ a (p * q ^ b) ≡ σ [ZMOD p])
    (d : ℕ) (hd : p * d ∈ D) (hdA : ∃ σ ∈ A, a (p * d) ≡ σ [ZMOD p]) :
    ∃ q ∈ Q, q ∣ d := by
  obtain ⟨σ, hσ, hdσ⟩ := hdA
  obtain ⟨q, hqQ, b, hb, hmem, hqσ⟩ := hsat σ hσ
  refine ⟨q, hqQ, ?_⟩
  by_contra hqd
  have hq := hQ q hqQ
  have hg := gcd_sat p d q b hq hqd
  have hne : p * d ≠ p * q ^ b := by
    intro h
    have hd' : d = q ^ b := Nat.eq_of_mul_eq_mul_left hp.pos h
    exact hqd (hd' ▸ dvd_pow_self q (by omega))
  have hnd := (isND_iff D a).1 hND (p * d) hd (p * q ^ b) hmem hne (by rw [hg]; exact hp.one_lt)
  rw [hg] at hnd
  exact hnd (hdσ.trans hqσ.symm)

/-- **Saturation forces a divisor (indexed families).** The same for an ND family `(I, n, b)`
(several lists, repeated moduli allowed): if every digit `σ ∈ A` is the residue modulo `p` of a
member `κ` with `n κ = p q^e`, `e ≥ 1`, `q ∈ Q` prime, then every other member `ι` with
`n ι = p d` and residue modulo `p` in `A` has `d` divisible by a member of `Q`. -/
theorem sat_forces_divisor_fam {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (hND : IsNDFam I n b) (p : ℕ) (hp : p.Prime) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (A : Set ℤ)
    (hsat : ∀ σ ∈ A, ∃ κ ∈ I, ∃ q ∈ Q, ∃ e, 1 ≤ e ∧ n κ = p * q ^ e ∧ b κ ≡ σ [ZMOD p])
    (i : ι) (hi : i ∈ I) (d : ℕ) (hd : n i = p * d) (hdA : ∃ σ ∈ A, b i ≡ σ [ZMOD p]) :
    ∃ q ∈ Q, q ∣ d := by
  obtain ⟨σ, hσ, hdσ⟩ := hdA
  obtain ⟨κ, hκ, q, hqQ, e, he, hnκ, hqσ⟩ := hsat σ hσ
  refine ⟨q, hqQ, ?_⟩
  by_contra hqd
  have hq := hQ q hqQ
  have hg : Nat.gcd (n i) (n κ) = p := by rw [hd, hnκ]; exact gcd_sat p d q e hq hqd
  have hne : i ≠ κ := by
    intro h
    subst h
    rw [hd] at hnκ
    have hd' : d = q ^ e := Nat.eq_of_mul_eq_mul_left hp.pos hnκ
    exact hqd (hd' ▸ dvd_pow_self q (by omega))
  have hmeet : ∃ x : ℤ, InClass (b i) (n i) x ∧ InClass (b κ) (n κ) x := by
    rw [classes_meet_iff, hg]
    exact hdσ.trans hqσ.symm
  obtain ⟨x, hx⟩ := hmeet
  exact hND i hi κ hκ hne (by rw [hg]; exact hp.one_lt) x hx

/-! ### 2. The forbidden count -/

/-- The squarefree products of subsets of `S` (a set of primes) lie in the grid when `S ⊆ O` and
`X_p ≥ 1` on `S`. -/
theorem prod_mem_ordGrid (O : Finset ℕ) (X : ℕ → ℕ) (T : Finset ℕ) (hT : T ⊆ O)
    (hX : ∀ p ∈ T, 1 ≤ X p) : (∏ p ∈ T, p) ∈ ordGrid O X := by
  classical
  unfold ordGrid
  refine mem_image.2 ⟨fun p _ => if p ∈ T then 1 else 0, ?_, ?_⟩
  · refine mem_pi.2 fun p _ => mem_range.2 ?_
    split_ifs with h
    · have := hX p h; omega
    · omega
  · rw [prod_attach (s := O) (f := fun p => p ^ (if p ∈ T then 1 else 0))]
    have : ∀ p ∈ O, p ^ (if p ∈ T then 1 else 0) = if p ∈ T then p else 1 := by
      intro p _; split_ifs <;> simp
    rw [prod_congr rfl this, prod_ite_mem, inter_eq_right.2 hT]

/-- **The forbidden count.** If every ordinary part in `A ⊆ ordGrid O X` (primes `O`) is divisible
by a member of the set of primes `Q`, then `#A + 2^j ≤ ∏_{p ∈ O} (1 + X_p)` with
`j = #{p ∈ O \ Q : X_p ≥ 1}`. -/
theorem sat_count (O Q : Finset ℕ) (hO : ∀ p ∈ O, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (X : ℕ → ℕ) (A : Finset ℕ) (hA : A ⊆ ordGrid O X)
    (hdiv : ∀ n ∈ A, ∃ q ∈ Q, q ∣ n) :
    A.card + 2 ^ ((O \ Q).filter fun p => 1 ≤ X p).card ≤ ∏ p ∈ O, (1 + X p) := by
  classical
  set S := (O \ Q).filter fun p => 1 ≤ X p with hS
  have hSO : S ⊆ O := fun p hp => (mem_sdiff.1 (mem_filter.1 hp).1).1
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => hO p (hSO hp)
  set B := S.powerset.image fun T => ∏ p ∈ T, p with hB
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) := by
    intro T hT T' hT' h
    have hT1 : ∀ p ∈ T, p.Prime := fun p hp => hSp p (mem_powerset.1 hT hp)
    have hT2 : ∀ p ∈ T', p.Prime := fun p hp => hSp p (mem_powerset.1 hT' hp)
    have := congrArg Nat.primeFactors h
    simp only at this
    rwa [Nat.primeFactors_prod hT1, Nat.primeFactors_prod hT2] at this
  have hBcard : B.card = 2 ^ S.card := by
    rw [hB, card_image_of_injOn hinj, card_powerset]
  have hBsub : B ⊆ ordGrid O X := by
    intro n hn
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hn
    have hTS := mem_powerset.1 hT
    exact prod_mem_ordGrid O X T (hTS.trans hSO) fun p hp => (mem_filter.1 (hTS hp)).2
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro n hnA hnB
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hnB
    have hTS := mem_powerset.1 hT
    obtain ⟨q, hqQ, hqd⟩ := hdiv _ hnA
    have hq := hQ q hqQ
    obtain ⟨p, hpT, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hqd
    have hp := hSp p (hTS hpT)
    have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqp
    subst this
    exact (mem_sdiff.1 (mem_filter.1 (hTS hpT)).1).2 hqQ
  calc A.card + 2 ^ S.card = (A ∪ B).card := by rw [card_union_of_disjoint hdisj, hBcard]
    _ ≤ (ordGrid O X).card := card_le_card (union_subset hA hBsub)
    _ ≤ ∏ p ∈ O, (1 + X p) := card_ordGrid_le O X

/-! ### 3. The deduction -/

/-- `φ(x) - φ(x - y) = min((2x - t)₊, 2y) / (2P - t)` for `y ≥ 0`. -/
theorem phi_sub_eq (P t x y : ℝ) (hy : 0 ≤ y) :
    phi P t x - phi P t (x - y) = min (pos (2 * x - t)) (2 * y) / (2 * P - t) := by
  unfold phi
  rw [← sub_div]
  congr 1
  have e : 2 * (x - y) - t = (2 * x - t) - 2 * y := by ring
  rw [e]
  generalize 2 * x - t = Z
  unfold pos
  rcases le_total Z 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  rcases le_total Z (2 * y) with h2 | h2
  · rw [max_eq_left h1, max_eq_right (by linarith), min_eq_left h2]; ring
  · rw [max_eq_left h1, max_eq_left (by linarith), min_eq_right h2]; ring

/-- **The term of `eq:sat`.** With the full count `(1+m) 2^{i+j}` of the centred row and the
`m 2^j` forbidden outside-only selections, the lowered cost is
`φ((1+m)2^{i+j}) - φ((1+m)2^{i+j} - m 2^j) = cmin t m i j / (2P - t)`. -/
theorem phi_sat_eq (P t m i j : ℕ) :
    phi P t ((1 + m : ℝ) * 2 ^ (i + j)) - phi P t ((1 + m : ℝ) * 2 ^ (i + j) - m * 2 ^ j) =
      cmin t m i j / (2 * P - t) := by
  rw [phi_sub_eq _ _ _ _ (by positivity)]
  unfold cmin
  congr 2
  · ring_nf
  · ring

/-! ### 4. Monotonicity and exchange -/

theorem pos_mono {x y : ℝ} (h : x ≤ y) : pos x ≤ pos y := max_le_max h le_rfl

theorem cmin_mono_left (t m i i' j : ℕ) (h : i ≤ i') : cmin t m i j ≤ cmin t m i' j := by
  unfold cmin
  refine min_le_min (pos_mono ?_) le_rfl
  have : (2 : ℝ) ^ (i + j) ≤ 2 ^ (i' + j) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hm : (0 : ℝ) ≤ 2 * (1 + (m : ℝ)) := by positivity
  nlinarith

theorem cmin_mono_right (t m i j j' : ℕ) (h : j ≤ j') : cmin t m i j ≤ cmin t m i j' := by
  unfold cmin
  have h1 : (2 : ℝ) ^ (i + j) ≤ 2 ^ (i + j') := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ j' := pow_le_pow_right₀ (by norm_num) h
  have hm : (0 : ℝ) ≤ 2 * (1 + (m : ℝ)) := by positivity
  have hm' : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
  refine min_le_min (pos_mono ?_) ?_ <;> nlinarith

/-- At fixed `i + j`, the deduction decreases when a success moves into `Q`. -/
theorem cmin_shift (t m i j : ℕ) : cmin t m (i + 1) j ≤ cmin t m i (j + 1) := by
  unfold cmin
  rw [show i + 1 + j = i + (j + 1) by omega]
  refine min_le_min le_rfl ?_
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hm' : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
  nlinarith

/-- **The exchange of two positions.** Let `g i j` decrease when a success moves from outside
`Q` into `Q` (`g (i+1) j ≤ g i (j+1)`). Condition on all positions but two independent ones, with
success probabilities `p ≥ p'`, where `i` and `j` count the other successes in and outside `Q`.
Putting the more probable position into `Q` (left side) gives an expected value at most that of
the opposite choice (right side). -/
theorem exchange_two (g : ℕ → ℕ → ℝ) (hg : ∀ i j, g (i + 1) j ≤ g i (j + 1)) (i j : ℕ)
    (p p' : ℝ) (hpp : p' ≤ p) :
    (1 - p) * (1 - p') * g i j + p * (1 - p') * g (i + 1) j + (1 - p) * p' * g i (j + 1) +
        p * p' * g (i + 1) (j + 1) ≤
      (1 - p') * (1 - p) * g i j + p' * (1 - p) * g (i + 1) j + (1 - p') * p * g i (j + 1) +
        p' * p * g (i + 1) (j + 1) := by
  have h := hg i j
  have : 0 ≤ (p - p') * (g i (j + 1) - g (i + 1) j) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- `exchange_two` for the deduction of `eq:sat`. -/
theorem exchange_two_cmin (t m i j : ℕ) (p p' : ℝ) (hpp : p' ≤ p) :
    (1 - p) * (1 - p') * cmin t m i j + p * (1 - p') * cmin t m (i + 1) j +
        (1 - p) * p' * cmin t m i (j + 1) + p * p' * cmin t m (i + 1) (j + 1) ≤
      (1 - p') * (1 - p) * cmin t m i j + p' * (1 - p) * cmin t m (i + 1) j +
        (1 - p') * p * cmin t m i (j + 1) + p' * p * cmin t m (i + 1) (j + 1) :=
  exchange_two (cmin t m) (cmin_shift t m) i j p p' hpp

end GridSat

end NDCS
