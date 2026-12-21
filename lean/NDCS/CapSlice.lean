/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 5: the cap lemma on a ternary slice, for the actual moduli

`NDCS/GridEnvelope.lean` proves the cap lemma of Section 5 ("For fixed `S`, count the distinct outside
primes `q` ... Two different outside primes force different tuples of core digits by ND. Thus the count
is at most `∏_{i ∈ S} r_i`") for an indexed ND family whose moduli are exactly `(∏_{c ∈ S} c) q^b`, so
that two moduli with distinct outside primes have gcd exactly `∏_{c ∈ S} c`.

On a ternary slice the *actual* moduli of the classes behind such a projected modulus are
`g · (∏_{c ∈ S} c) · q^b` with `g ∈ {1, 2, 3, 6}` (base list `g = 1`, list `A` `g = 2`, list `B`
`g = 3`, list `C` `g = 6`, see `InBase`, `InA`, `InB`, `InC` in `NDCS/TernarySlice.lean`), and two of
them have gcd `gcd(g, g') · ∏_{c ∈ S} c`, which may contain an extra factor `2` or `3`. This file shows
that the cap lemma survives: every class on the slice meets the slice, so its residue is fixed modulo
`gcd(d, 6)` (the parity is the one not used by the class modulo `2`, the ternary digit is the digit of
the slice). Hence residues already agree modulo the extra `2`- and `3`-parts, and agreement of the core
digits forces the two classes to meet, contradicting ND.

## Contents

1. `IsNDFam.eq_of_modEq_primePow`, `IsND.eq_of_modEq_primePow`: two members of an ND family whose
   residues agree modulo every prime power dividing the gcd of their moduli (and whose moduli are not
   coprime) are the same member. This is the general principle; `classes_meet_iff` reduces it to
   agreement modulo the gcd.
2. `core_meet`: the key step for actual moduli. Let the slice be a residue class `σ` modulo `M`, and
   let `d = g P x`, `d' = g' P y` be distinct moduli of an ND system with `g, g' ∣ M`, `M` prime to
   `P > 1`, `x` prime to `g'` and `y`, and `y` prime to `g`. If both classes meet the slice
   (`a d ≡ σ (mod gcd(d, M))`) then their residues cannot agree modulo `P`.
3. `cap_card_actual`, `cap_card_actual_digits`: the cap lemma for actual moduli
   `g_w · (∏_{c ∈ S} c) · q_w^{e_w}` with `g_w ∣ M`, `q_w` prime to `M`, for any slice class modulo
   `M` prime to the core primes. The digit version uses `r_c = c - #(used digits)`, where the used
   digits at `c` are the residues modulo `c` of the classes of modulus `g c` (`g ∣ M`) meeting the
   slice, i.e. all copies of the prime class `c` on the slice.
4. The connection with `NDCS/TernarySlice.lean`:
   * `slice_residue`: if `b` is the parity-restricted family (the relation `hb` is exactly the first
     conjunct of `ternary_slice`), every `d ∈ slice D b v` satisfies
     `a d ≡ a 2 + 1 + 2 v (mod gcd(d, 6))`;
   * `eq_mul_red_half`: every modulus is `g · red 3 (half d)` for some `g ∣ 6`;
   * `cap_slice`, `cap_slice_digits`: **the cap lemma on a slice.** For a nonempty set `S` of primes
     `≥ 5`, the number of distinct primes `q ≥ 5` (outside `S`) such that some class `d` on the slice
     `v`, from any of the four lists, has projected modulus `red 3 (half d) = (∏_{c ∈ S} c) q^e` is at
     most `∏_{c ∈ S} #R_c`, where `R_c` contains the actual digits `a d mod c`; in particular at most
     `∏_{c ∈ S} (c - #used_c)`.

## Use downstream

`cap_slice_digits` (or `cap_slice` with the remaining-digit sets after normalizing the copies of the
small centres) justifies the caps `c_S ≤ ∏_{i ∈ S} r_i` of the tables of Sections 5 and 7 when the
classes come from a ternary slice with all four lists present; it replaces `cap_card_digits`, whose
gcd hypothesis does not hold for classes of different lists. The hypotheses are satisfiable in the
intended use: `hb` is supplied by `ternary_slice`, `S` is the set of small centres (`5`, `7`, or a
large centre) and the outside primes are the stage primes `q ≥ 5` outside the core. The digits are
stated for the actual residues `a d`; on the slice `x = σ + 6 s` and `c` is prime to `6`, so the
digits of the projected classes modulo `c` correspond bijectively.

No counterexample to the paper's claim arises: the extra `2`- and `3`-parts of the gcd are harmless.
-/
import NDCS.TernarySlice
import NDCS.GridEnvelope
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.IntervalCases

namespace NDCS
namespace CapSlice

open Finset

/-! ## 1. Agreement modulo every prime power of the gcd -/

/-- Agreement modulo every prime power dividing `m` gives agreement modulo `m`. -/
theorem modEq_of_forall_primePow (u w : ℤ) (m : ℕ)
    (h : ∀ p k : ℕ, p.Prime → p ^ k ∣ m → u ≡ w [ZMOD ((p ^ k : ℕ) : ℤ)]) :
    u ≡ w [ZMOD (m : ℤ)] := by
  apply (Int.modEq_iff_dvd).2
  apply Int.ofNat_dvd_left.2
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p k hp hpk
  exact Int.ofNat_dvd_left.1 ((Int.modEq_iff_dvd).1 (h p k hp hpk))

/-- **General principle (indexed families).** In an ND family, two members with non-coprime moduli
whose residues agree modulo every prime power dividing the gcd of their moduli are the same member. -/
theorem IsNDFam.eq_of_modEq_primePow {ι : Type*} {I : Finset ι} {n : ι → ℕ} {b : ι → ℤ}
    (hND : IsNDFam I n b) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hg : 1 < Nat.gcd (n i) (n j))
    (h : ∀ p k : ℕ, p.Prime → p ^ k ∣ Nat.gcd (n i) (n j) → b i ≡ b j [ZMOD ((p ^ k : ℕ) : ℤ)]) :
    i = j := by
  by_contra hij
  obtain ⟨x, hx⟩ := (classes_meet_iff (b i) (b j) (n i) (n j)).2
    (modEq_of_forall_primePow _ _ _ h)
  exact hND i hi j hj hij hg x hx

/-- **General principle (systems).** The same for an ND system with distinct moduli. -/
theorem IsND.eq_of_modEq_primePow {D : Finset ℕ} {a : ℕ → ℤ} (hND : IsND D a) {d e : ℕ}
    (hd : d ∈ D) (he : e ∈ D) (hg : 1 < Nat.gcd d e)
    (h : ∀ p k : ℕ, p.Prime → p ^ k ∣ Nat.gcd d e → a d ≡ a e [ZMOD ((p ^ k : ℕ) : ℤ)]) :
    d = e := by
  by_contra hde
  obtain ⟨x, hx⟩ := (classes_meet_iff (a d) (a e) d e).2 (modEq_of_forall_primePow _ _ _ h)
  exact hND d hd e he hde hg x hx

/-! ## 2. The key step for actual moduli -/

/-- Agreement modulo two coprime moduli gives agreement modulo their product. -/
theorem modEq_mul_of_coprime {u w : ℤ} {m k : ℕ} (hmk : Nat.Coprime m k)
    (h1 : u ≡ w [ZMOD (m : ℤ)]) (h2 : u ≡ w [ZMOD (k : ℤ)]) : u ≡ w [ZMOD ((m * k : ℕ) : ℤ)] := by
  apply (Int.modEq_iff_dvd).2
  rw [Nat.cast_mul]
  exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 hmk) ((Int.modEq_iff_dvd).1 h1)
    ((Int.modEq_iff_dvd).1 h2)

/-- The gcd of `g P x` and `g' P y` is `P · gcd(g, g')` when `x` is prime to `g'` and `y`, and `y` is
prime to `g`. -/
theorem gcd_decomp (g g' P x y : ℕ) (hxg' : Nat.Coprime x g') (hxy : Nat.Coprime x y)
    (hyg : Nat.Coprime y g) : Nat.gcd (g * P * x) (g' * P * y) = P * Nat.gcd g g' := by
  rw [show g * P * x = P * (g * x) by ring, show g' * P * y = P * (g' * y) by ring,
    Nat.gcd_mul_left, Nat.Coprime.gcd_mul_right_cancel g (Nat.Coprime.mul_right hxg' hxy),
    Nat.Coprime.gcd_mul_right_cancel_right g' hyg]

/-- **Key step.** Let the slice be the class `σ` modulo `M`, and let `d = g P x`, `d' = g' P y` be
distinct moduli of an ND system with `g, g' ∣ M`, `P > 1` prime to `M`, `x` prime to `g'` and `y`,
`y` prime to `g`. If both classes meet the slice, their residues disagree modulo `P`. -/
theorem core_meet {D : Finset ℕ} {a : ℕ → ℤ} (hND : IsND D a) (M : ℕ) (σ : ℤ) {P : ℕ}
    (hP : 1 < P) (hMP : Nat.Coprime M P) {d d' g g' x y : ℕ} (hd : d ∈ D) (hd' : d' ∈ D)
    (hne : d ≠ d') (hg : g ∣ M) (hg' : g' ∣ M) (hdec : d = g * P * x) (hdec' : d' = g' * P * y)
    (hxg' : Nat.Coprime x g') (hxy : Nat.Coprime x y) (hyg : Nat.Coprime y g)
    (hs : a d ≡ σ [ZMOD (Nat.gcd d M : ℤ)]) (hs' : a d' ≡ σ [ZMOD (Nat.gcd d' M : ℤ)])
    (hcore : a d ≡ a d' [ZMOD (P : ℤ)]) : False := by
  have hG : Nat.gcd d d' = P * Nat.gcd g g' := by
    rw [hdec, hdec']; exact gcd_decomp g g' P x y hxg' hxy hyg
  have hgd : Nat.gcd g g' ∣ Nat.gcd d M := by
    refine Nat.dvd_gcd ?_ ((Nat.gcd_dvd_left g g').trans hg)
    rw [hdec]; exact (Nat.gcd_dvd_left g g').trans ⟨P * x, by ring⟩
  have hgd' : Nat.gcd g g' ∣ Nat.gcd d' M := by
    refine Nat.dvd_gcd ?_ ((Nat.gcd_dvd_right g g').trans hg')
    rw [hdec']; exact (Nat.gcd_dvd_right g g').trans ⟨P * y, by ring⟩
  have h1 : a d ≡ a d' [ZMOD (Nat.gcd g g' : ℤ)] :=
    (hs.of_dvd (Int.natCast_dvd_natCast.2 hgd)).trans
      (hs'.of_dvd (Int.natCast_dvd_natCast.2 hgd')).symm
  have hcop : Nat.Coprime (Nat.gcd g g') P :=
    Nat.Coprime.coprime_dvd_left ((Nat.gcd_dvd_left g g').trans hg) hMP
  have hm := modEq_mul_of_coprime hcop h1 hcore
  rw [mul_comm, ← hG] at hm
  have hgt : 1 < Nat.gcd d d' := by
    rw [hG]
    have : 0 < Nat.gcd g g' := Nat.pos_of_ne_zero (fun h0 => by
      rw [Nat.gcd_eq_zero_iff] at h0
      rw [h0.1] at hdec; rw [hdec] at hne; rw [h0.2] at hdec'; rw [hdec'] at hne; simp at hne)
    nlinarith
  obtain ⟨z, hz⟩ := (classes_meet_iff (a d) (a d') d d').2 hm
  exact hND d hd d' hd' hne hgt z hz

/-! ## 3. The cap lemma for actual moduli -/

theorem prod_coprime_of_coprime (S : Finset ℕ) (M : ℕ) (h : ∀ c ∈ S, Nat.Coprime M c) :
    Nat.Coprime M (∏ c ∈ S, c) := Nat.coprime_prod_right_iff.2 h

/-- **The cap lemma for actual moduli.** Let `D, a` be ND and let the slice be the class `σ` modulo
`M`. Take members `w ∈ W ⊆ D` with modulus `w = g_w · (∏_{c ∈ S} c) · q_w^{e_w}`, `g_w ∣ M`, `q_w`
a prime not dividing `M`, `S` a nonempty set of primes not dividing `M`, every class meeting the slice,
and the digit of `w` modulo each `c ∈ S` in `R_c`. Then the number of distinct `q_w` is at most
`∏_{c ∈ S} #R_c`. -/
theorem cap_card_actual (D : Finset ℕ) (a : ℕ → ℤ) (hND : IsND D a) (M : ℕ) (σ : ℤ)
    (S : Finset ℕ) (hS : ∀ c ∈ S, c.Prime) (hSne : S.Nonempty) (hSM : ∀ c ∈ S, Nat.Coprime M c)
    (R : ℕ → Finset ℤ) (W : Finset ℕ) (hW : W ⊆ D) (g out e : ℕ → ℕ)
    (hout : ∀ w ∈ W, (out w).Prime) (houtM : ∀ w ∈ W, Nat.Coprime (out w) M)
    (hform : ∀ w ∈ W, w = g w * (∏ c ∈ S, c) * out w ^ e w) (hg : ∀ w ∈ W, g w ∣ M)
    (hslice : ∀ w ∈ W, a w ≡ σ [ZMOD (Nat.gcd w M : ℤ)])
    (hdig : ∀ w ∈ W, ∀ c ∈ S, a w % (c : ℤ) ∈ R c) :
    (W.image out).card ≤ ∏ c ∈ S, (R c).card := by
  classical
  have hP := one_lt_prod_primes S hS hSne
  have hMP := prod_coprime_of_coprime S M hSM
  -- different outside primes force different digit tuples
  have key : ∀ w ∈ W, ∀ w' ∈ W, (∀ c ∈ S, a w % (c : ℤ) = a w' % (c : ℤ)) → out w = out w' := by
    intro w hw w' hw' hdw
    by_contra hne
    have hww : w ≠ w' := fun h => hne (h ▸ rfl)
    have hqq : Nat.Coprime (out w) (out w') := (Nat.coprime_primes (hout w hw) (hout w' hw')).2 hne
    refine core_meet hND M σ hP hMP (hW hw) (hW hw') hww (hg w hw) (hg w' hw') (hform w hw)
      (hform w' hw') ?_ (Nat.Coprime.pow _ _ hqq) ?_ (hslice w hw) (hslice w' hw') ?_
    · exact Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_right (hg w' hw') (houtM w hw))
    · exact Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_right (hg w hw) (houtM w' hw'))
    · exact modEq_prod_of_forall S hS _ _ hdw
  let dig : ℕ → ((c : ℕ) → c ∈ S → ℤ) := fun w c _ => a w % (c : ℤ)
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

open Classical in
/-- The digits modulo `c` used on the slice `σ (mod M)` by the copies of the prime class `c`: the
residues modulo `c` of the classes of `D` with modulus `g c`, `g ∣ M`, that meet the slice. -/
noncomputable def usedSlice (D : Finset ℕ) (a : ℕ → ℤ) (M : ℕ) (σ : ℤ) (c : ℕ) : Finset ℤ :=
  (D.filter fun d => (∃ g, g ∣ M ∧ d = g * c) ∧ a d ≡ σ [ZMOD (Nat.gcd d M : ℤ)]).image
    fun d => a d % (c : ℤ)

/-- **The cap lemma for actual moduli with remaining digits.** With
`r_c = c - #(digits used on the slice by copies of c)`, at most `∏_{c ∈ S} r_c` distinct outside
primes `q ∉ S` occur in moduli `g (∏_{c ∈ S} c) q^e` (`g ∣ M`, `e ≥ 1`) of classes meeting the slice. -/
theorem cap_card_actual_digits (D : Finset ℕ) (a : ℕ → ℤ) (hND : IsND D a) (M : ℕ) (σ : ℤ)
    (S : Finset ℕ) (hS : ∀ c ∈ S, c.Prime) (hSne : S.Nonempty) (hSM : ∀ c ∈ S, Nat.Coprime M c)
    (W : Finset ℕ) (hW : W ⊆ D) (g out e : ℕ → ℕ)
    (hout : ∀ w ∈ W, (out w).Prime) (houtM : ∀ w ∈ W, Nat.Coprime (out w) M)
    (houtS : ∀ w ∈ W, out w ∉ S) (he : ∀ w ∈ W, 1 ≤ e w)
    (hform : ∀ w ∈ W, w = g w * (∏ c ∈ S, c) * out w ^ e w) (hg : ∀ w ∈ W, g w ∣ M)
    (hslice : ∀ w ∈ W, a w ≡ σ [ZMOD (Nat.gcd w M : ℤ)]) :
    (W.image out).card ≤ ∏ c ∈ S, (c - (usedSlice D a M σ c).card) := by
  classical
  let R : ℕ → Finset ℤ := fun c => Ico 0 (c : ℤ) \ usedSlice D a M σ c
  have hsub : ∀ c ∈ S, usedSlice D a M σ c ⊆ Ico 0 (c : ℤ) := by
    intro c hc d hd
    obtain ⟨j, -, rfl⟩ := mem_image.1 hd
    have hc0 : (0 : ℤ) < c := by exact_mod_cast (hS c hc).pos
    exact mem_Ico.2 ⟨Int.emod_nonneg _ hc0.ne', Int.emod_lt_of_pos _ hc0⟩
  have hR : ∀ c ∈ S, (R c).card = c - (usedSlice D a M σ c).card := by
    intro c hc
    have h := card_sdiff_add_card_eq_card (hsub c hc)
    have : (Ico 0 (c : ℤ)).card = c := by simp
    simp only [R]; omega
  rw [← prod_congr rfl hR]
  refine cap_card_actual D a hND M σ S hS hSne hSM R W hW g out e hout houtM hform hg hslice ?_
  intro w hw c hc
  have hc0 : (0 : ℤ) < c := by exact_mod_cast (hS c hc).pos
  refine mem_sdiff.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ hc0.ne', Int.emod_lt_of_pos _ hc0⟩, ?_⟩
  intro hu
  obtain ⟨j, hj, hjd⟩ := mem_image.1 hu
  obtain ⟨hjD, ⟨g', hg', hjg⟩, hjs⟩ := mem_filter.1 hj
  -- `w = g_w · c · x` with `x = (∏_{S \ c}) q^e`
  have hPc : ∏ c' ∈ S, c' = c * ∏ c' ∈ S.erase c, c' := (mul_prod_erase S (fun c' => c') hc).symm
  set x := (∏ c' ∈ S.erase c, c') * out w ^ e w with hx
  have hwdec : w = g w * c * x :=
    calc w = g w * (∏ c ∈ S, c) * out w ^ e w := hform w hw
      _ = g w * c * x := by rw [hPc, hx]; ring
  have hjdec : j = g' * c * 1 := by rw [hjg, mul_one]
  have hq := hout w hw
  have hqg' : Nat.Coprime (out w) g' := Nat.Coprime.coprime_dvd_right hg' (houtM w hw)
  have hxg' : Nat.Coprime x g' := by
    refine Nat.Coprime.mul_left ?_ (Nat.Coprime.pow_left _ hqg')
    refine Nat.coprime_prod_left_iff.2 fun c' hc' => ?_
    exact Nat.Coprime.coprime_dvd_right hg' (hSM c' (mem_of_mem_erase hc')).symm
  -- `w ≠ j`, since `q` divides `w` but not `g' c`
  have hwj : w ≠ j := by
    intro hwj
    have h1 : out w ∣ g w * (∏ c ∈ S, c) * out w ^ e w :=
      Dvd.dvd.mul_left (dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (he w hw))) _
    have hqw : out w ∣ w := by rw [← hform w hw] at h1; exact h1
    have hqj : out w ∣ g' * c := by rw [← hjg, ← hwj]; exact hqw
    rcases (Nat.Prime.dvd_mul hq).1 hqj with h | h
    · exact hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hqg' h)
    · exact houtS w hw ((Nat.prime_dvd_prime_iff_eq hq (hS c hc)).1 h ▸ hc)
  exact core_meet hND M σ (hS c hc).one_lt (hSM c hc) (hW hw) hjD hwj (hg w hw) hg' hwdec hjdec
    hxg' (Nat.coprime_one_right _) (Nat.coprime_one_left _) (hslice w hw) hjs hjd.symm

/-! ## 4. The ternary slice -/

/-- **Classes on the slice meet the slice.** If `b` is the parity-restricted family (the relation
`hb` is the first conjunct of `ternary_slice`), every class `d` on the slice `v` satisfies
`a d ≡ a 2 + 1 + 2 v (mod gcd(d, 6))`: even moduli have the parity not used by the class modulo `2`,
and moduli divisible by `3` have the ternary digit of the slice. -/
theorem slice_residue (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D) (b : ℕ → ℤ)
    (hb : ∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2 + 1 + 2 * t))
    (v : ℤ) : ∀ d ∈ slice D b v, a d ≡ a 2 + 1 + 2 * v [ZMOD (Nat.gcd d 6 : ℤ)] := by
  intro d hd
  simp only [slice, mem_filter] at hd
  obtain ⟨hdE, hcase⟩ := hd
  obtain ⟨hd2, hdD⟩ := mem_erase.1 hdE
  -- the parity
  have hpar : 2 ∣ d → a d % 2 = (a 2 + 1) % 2 := by
    intro h2d
    have hg : Nat.gcd d 2 = 2 := Nat.gcd_eq_right h2d
    have hnd := (isND_iff D a).1 hN.2.1 d hdD 2 h2 hd2 (by rw [hg]; norm_num)
    rw [hg] at hnd
    unfold Int.ModEq at hnd
    push_cast at hnd
    omega
  -- the ternary digit
  have hter : 3 ∣ d → a d % 3 = (a 2 + 1 + 2 * v) % 3 := by
    intro h3d
    have h3h : 3 ∣ half d := by
      unfold half
      split_ifs with h
      · obtain ⟨k, rfl⟩ := h
        rw [Nat.mul_div_cancel_left k two_pos]
        exact (Nat.Coprime.dvd_mul_left (by decide : Nat.Coprime 3 2)).1 h3d
      · exact h3d
    have hbv : b d ≡ v [ZMOD 3] := hcase.resolve_left (not_not.2 h3h)
    have hcl := (hb d hdE (b d)).1 (Int.ModEq.refl _)
    have h3 : a 2 + 1 + 2 * b d ≡ a d [ZMOD 3] :=
      hcl.of_dvd (by exact_mod_cast h3d)
    unfold Int.ModEq at h3 hbv
    omega
  have hg6 : Nat.gcd d 6 ∣ 6 := Nat.gcd_dvd_right d 6
  have hgd : Nat.gcd d 6 ∣ d := Nat.gcd_dvd_left d 6
  have hle : Nat.gcd d 6 ≤ 6 := Nat.le_of_dvd (by norm_num) hg6
  unfold Int.ModEq
  generalize Nat.gcd d 6 = m at hg6 hgd hle ⊢
  interval_cases m
  · norm_num at hg6
  · simp [Int.emod_one]
  · have := hpar hgd; push_cast; omega
  · have := hter hgd; push_cast; omega
  · norm_num at hg6
  · norm_num at hg6
  · have h2' := hpar ((by norm_num : 2 ∣ 6).trans hgd)
    have h3' := hter ((by norm_num : 3 ∣ 6).trans hgd)
    push_cast; omega

/-- Every modulus is `g · red 3 (half d)` with `g ∣ 6`. -/
theorem eq_mul_red_half (d : ℕ) : ∃ g, g ∣ 6 ∧ d = g * red 3 (half d) := by
  unfold red half
  by_cases h2 : 2 ∣ d
  · obtain ⟨k, rfl⟩ := h2
    rw [if_pos (dvd_mul_right 2 k), Nat.mul_div_cancel_left k two_pos]
    by_cases h3 : 3 ∣ k
    · obtain ⟨j, rfl⟩ := h3
      rw [if_pos (dvd_mul_right 3 j), Nat.mul_div_cancel_left j (by norm_num)]
      exact ⟨6, dvd_rfl, by ring⟩
    · rw [if_neg h3]; exact ⟨2, by norm_num, rfl⟩
  · rw [if_neg h2]
    by_cases h3 : 3 ∣ d
    · obtain ⟨j, rfl⟩ := h3
      rw [if_pos (dvd_mul_right 3 j), Nat.mul_div_cancel_left j (by norm_num)]
      exact ⟨3, by norm_num, rfl⟩
    · rw [if_neg h3]; exact ⟨1, one_dvd _, (one_mul d).symm⟩

theorem coprime_six_of_ge_five {c : ℕ} (hc : c.Prime) (h5 : 5 ≤ c) : Nat.Coprime 6 c := by
  apply Nat.Coprime.symm
  rw [show (6 : ℕ) = 2 * 3 by norm_num]
  exact Nat.Coprime.mul_right ((Nat.coprime_primes hc Nat.prime_two).2 (by omega))
    ((Nat.coprime_primes hc Nat.prime_three).2 (by omega))

/-- **The cap lemma on a ternary slice.** Let `b` be the parity-restricted family of an NDCS with
`2 ∈ D` (relation `hb`, as given by `ternary_slice`), `v` a slice and `S` a nonempty set of primes
`≥ 5`. Consider classes `w` on the slice, from any of the four lists, whose projected modulus is
`red 3 (half w) = (∏_{c ∈ S} c) q_w^{e_w}` with `q_w ≥ 5` prime. If the actual digit `a w mod c` lies in
`R_c` for each `c ∈ S`, the number of distinct `q_w` is at most `∏_{c ∈ S} #R_c`. -/
theorem cap_slice (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D) (b : ℕ → ℤ)
    (hb : ∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2 + 1 + 2 * t))
    (v : ℤ) (S : Finset ℕ) (hS : ∀ c ∈ S, c.Prime) (hS5 : ∀ c ∈ S, 5 ≤ c) (hSne : S.Nonempty)
    (R : ℕ → Finset ℤ) (W : Finset ℕ) (hW : W ⊆ slice D b v) (out e : ℕ → ℕ)
    (hout : ∀ w ∈ W, (out w).Prime) (hout5 : ∀ w ∈ W, 5 ≤ out w)
    (hform : ∀ w ∈ W, red 3 (half w) = (∏ c ∈ S, c) * out w ^ e w)
    (hdig : ∀ w ∈ W, ∀ c ∈ S, a w % (c : ℤ) ∈ R c) :
    (W.image out).card ≤ ∏ c ∈ S, (R c).card := by
  classical
  have hWD : W ⊆ D := fun w hw => by
    have := hW hw; simp only [slice, mem_filter, mem_erase] at this; exact this.1.2
  choose g hg using eq_mul_red_half
  refine cap_card_actual D a hN.2.1 6 (a 2 + 1 + 2 * v) S hS hSne
    (fun c hc => coprime_six_of_ge_five (hS c hc) (hS5 c hc)) R W hWD g out e hout
    (fun w hw => (coprime_six_of_ge_five (hout w hw) (hout5 w hw)).symm) ?_
    (fun w _ => (hg w).1) (fun w hw => slice_residue D a hN h2 b hb v w (hW hw)) hdig
  intro w hw
  conv_lhs => rw [(hg w).2, hform w hw]
  ring

/-- **The cap lemma on a ternary slice, with remaining digits.** As `cap_slice`, with outside primes
`q ∉ S`, `e ≥ 1`, and `r_c = c - #used_c`, where the used digits at `c` are the residues modulo `c` of
the classes of modulus `c`, `2c`, `3c` or `6c` meeting the slice (all copies of the prime class `c`
on the slice): the number of distinct outside primes is at most `∏_{c ∈ S} r_c`. -/
theorem cap_slice_digits (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D) (b : ℕ → ℤ)
    (hb : ∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2 + 1 + 2 * t))
    (v : ℤ) (S : Finset ℕ) (hS : ∀ c ∈ S, c.Prime) (hS5 : ∀ c ∈ S, 5 ≤ c) (hSne : S.Nonempty)
    (W : Finset ℕ) (hW : W ⊆ slice D b v) (out e : ℕ → ℕ)
    (hout : ∀ w ∈ W, (out w).Prime) (hout5 : ∀ w ∈ W, 5 ≤ out w) (houtS : ∀ w ∈ W, out w ∉ S)
    (he : ∀ w ∈ W, 1 ≤ e w)
    (hform : ∀ w ∈ W, red 3 (half w) = (∏ c ∈ S, c) * out w ^ e w) :
    (W.image out).card ≤ ∏ c ∈ S, (c - (usedSlice D a 6 (a 2 + 1 + 2 * v) c).card) := by
  classical
  have hWD : W ⊆ D := fun w hw => by
    have := hW hw; simp only [slice, mem_filter, mem_erase] at this; exact this.1.2
  choose g hg using eq_mul_red_half
  refine cap_card_actual_digits D a hN.2.1 6 (a 2 + 1 + 2 * v) S hS hSne
    (fun c hc => coprime_six_of_ge_five (hS c hc) (hS5 c hc)) W hWD g out e hout
    (fun w hw => (coprime_six_of_ge_five (hout w hw) (hout5 w hw)).symm) houtS he ?_
    (fun w _ => (hg w).1) (fun w hw => slice_residue D a hN h2 b hb v w (hW hw))
  intro w hw
  conv_lhs => rw [(hg w).2, hform w hw]
  ring

/-- The hypothesis `hb` of `cap_slice` is the one produced by `ternary_slice`: for every NDCS with
`2 ∈ D` and no modulus divisible by `4` there is such a `b`, so the cap lemma applies on every slice. -/
theorem cap_slice_of_ternary (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) :
    ∃ b : ℕ → ℤ, ∀ v : ℤ, ∀ (S : Finset ℕ), (∀ c ∈ S, c.Prime) → (∀ c ∈ S, 5 ≤ c) → S.Nonempty →
      ∀ (W : Finset ℕ), W ⊆ slice D b v → ∀ (out e : ℕ → ℕ),
      (∀ w ∈ W, (out w).Prime) → (∀ w ∈ W, 5 ≤ out w) → (∀ w ∈ W, out w ∉ S) →
      (∀ w ∈ W, 1 ≤ e w) → (∀ w ∈ W, red 3 (half w) = (∏ c ∈ S, c) * out w ^ e w) →
      (W.image out).card ≤ ∏ c ∈ S, (c - (usedSlice D a 6 (a 2 + 1 + 2 * v) c).card) := by
  obtain ⟨b, hb, -⟩ := ternary_slice D a hN h2 h4
  exact ⟨b, fun v S hS hS5 hSne W hW out e hout hout5 houtS he hform =>
    cap_slice_digits D a hN h2 b hb v S hS hS5 hSne W hW out e hout hout5 houtS he hform⟩

end CapSlice
end NDCS
