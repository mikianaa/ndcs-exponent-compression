/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 3: the normal form

This file formalizes the two opening reductions of Section 3 of the paper.

1. **Inserting a prime class.** If a prime modulus `p` is absent, insert any class modulo `p` and
   delete every class contained in it. Every class whose modulus is divisible by `p` is contained in
   the new class or disjoint from it, so coverage and ND are preserved. Repeating this makes every
   prime of a given list present.

2. **Parity restriction.** If `2` is a modulus and no modulus is divisible by `4`, restrict to the
   parity not used by the class modulo `2`, writing `x = c + 1 + 2 t`. Each remaining class becomes a
   residue class in `t` modulo `d` (for odd `d`) or `d / 2` (for even `d`). The result is a family of
   odd moduli, each occurring at most twice, that covers `ℤ` and is ND *as an indexed family*
   (two copies of one modulus are disjoint too). Moreover two doubled odd moduli share a prime.

Families with repeated moduli are indexed: `IsNDFam I n b` says that for distinct indices with
non-coprime moduli the classes are disjoint, which is the condition used for the paper's lists.
-/
import NDCS.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination

namespace NDCS

open Finset

/-! ## Indexed families -/

/-- ND for an indexed family: classes at distinct indices with non-coprime moduli are disjoint. -/
def IsNDFam {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 < Nat.gcd (n i) (n j) →
    ∀ x : ℤ, ¬ (InClass (b i) (n i) x ∧ InClass (b j) (n j) x)

/-- An indexed family covers `ℤ`. -/
def CoversFam {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) : Prop :=
  ∀ x : ℤ, ∃ i ∈ I, InClass (b i) (n i) x

/-! ## 1. Inserting a prime class -/

/-- **Insertion of a prime class.** From an NDCS and a prime `p`, obtain an NDCS that contains the
modulus `p` with a prescribed residue `r`, using only `p` and moduli of the original system. -/
theorem insert_prime_class (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (p : ℕ) (hp : p.Prime)
    (r : ℤ) (hpD : p ∉ D) :
    ∃ D' : Finset ℕ, ∃ a' : ℕ → ℤ, IsNDCS D' a' ∧ p ∈ D' ∧ a' p = r ∧ D' ⊆ insert p D ∧
      ∀ d ∈ D, ¬ p ∣ d → d ∈ D' := by
  classical
  obtain ⟨hgt, hND, hcov⟩ := hN
  -- Delete the classes contained in `r + pℤ`.
  set K := D.filter (fun d => ¬ (p ∣ d ∧ a d ≡ r [ZMOD (p : ℤ)])) with hK
  set a' : ℕ → ℤ := Function.update a p r with ha'
  have ha'p : a' p = r := by simp [ha']
  have ha'd : ∀ d ∈ D, a' d = a d := fun d hd => by
    have : d ≠ p := fun h => hpD (h ▸ hd)
    simp [ha', this]
  have hKD : ∀ d ∈ K, d ∈ D ∧ ¬ (p ∣ d ∧ a d ≡ r [ZMOD (p : ℤ)]) := fun d hd => by
    simpa [hK] using hd
  refine ⟨insert p K, a', ⟨?_, ?_, ?_⟩, mem_insert_self p K, ha'p, ?_, ?_⟩
  · intro d hd
    rcases mem_insert.1 hd with rfl | hd
    · exact hp.one_lt
    · exact hgt d (hKD d hd).1
  · rw [isND_iff]
    -- Pairs involving `p`, and pairs inside `K`.
    have hpd : ∀ d ∈ K, 1 < Nat.gcd p d → ¬ a' p ≡ a' d [ZMOD (Nat.gcd p d : ℤ)] := by
      intro d hd hg hcong
      have hpdv : p ∣ d := by
        rcases (Nat.coprime_or_dvd_of_prime hp d) with h | h
        · rw [Nat.Coprime] at h; omega
        · exact h
      have hg' : Nat.gcd p d = p := Nat.gcd_eq_left hpdv
      rw [hg', ha'p, ha'd d (hKD d hd).1] at hcong
      exact (hKD d hd).2 ⟨hpdv, hcong.symm⟩
    intro d hd e he hde hg hcong
    rcases mem_insert.1 hd with rfl | hd' <;> rcases mem_insert.1 he with rfl | he'
    · exact hde rfl
    · exact hpd e he' hg hcong
    · rw [Nat.gcd_comm] at hg hcong
      exact hpd d hd' hg hcong.symm
    · rw [ha'd d (hKD d hd').1, ha'd e (hKD e he').1] at hcong
      exact (isND_iff D a).1 hND d (hKD d hd').1 e (hKD e he').1 hde hg hcong
  · intro x
    obtain ⟨d, hd, hx⟩ := hcov x
    by_cases hdel : p ∣ d ∧ a d ≡ r [ZMOD (p : ℤ)]
    · -- `x` lies in a deleted class, hence in the new class `r + pℤ`.
      refine ⟨p, mem_insert_self p K, ?_⟩
      unfold InClass at hx ⊢
      rw [ha'p]
      exact (Int.ModEq.of_dvd (by exact_mod_cast hdel.1) hx).trans hdel.2
    · refine ⟨d, mem_insert_of_mem (by simp only [hK, mem_filter]; exact ⟨hd, hdel⟩), ?_⟩
      rw [ha'd d hd]; exact hx
  · intro d hd
    rcases mem_insert.1 hd with rfl | hd
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hKD d hd).1
  · intro d hd hnd
    exact mem_insert_of_mem (by simp only [hK, mem_filter]; exact ⟨hd, fun h => hnd h.1⟩)

/-- Repeating the insertion: every prime of a list becomes a modulus. -/
theorem insert_prime_classes : ∀ (l : List ℕ), (∀ q ∈ l, q.Prime) →
    ∀ (D : Finset ℕ) (a : ℕ → ℤ), IsNDCS D a →
      ∃ D' : Finset ℕ, ∃ a' : ℕ → ℤ, IsNDCS D' a' ∧ (∀ q ∈ l, q ∈ D') ∧
        (∀ d ∈ D', d ∈ D ∨ d ∈ l) ∧ ∀ d ∈ D, (∀ q ∈ l, ¬ q ∣ d) → d ∈ D'
  | [], _, D, a, hN => ⟨D, a, hN, by simp, fun d hd => Or.inl hd, fun d hd _ => hd⟩
  | q :: l, hl, D, a, hN => by
    obtain ⟨D1, a1, hN1, hq1, hsub1, hkeep1⟩ : ∃ D1 : Finset ℕ, ∃ a1 : ℕ → ℤ, IsNDCS D1 a1 ∧
        q ∈ D1 ∧ (∀ d ∈ D1, d ∈ D ∨ d = q) ∧ ∀ d ∈ D, ¬ q ∣ d → d ∈ D1 := by
      by_cases hqD : q ∈ D
      · exact ⟨D, a, hN, hqD, fun d hd => Or.inl hd, fun d hd _ => hd⟩
      · obtain ⟨D1, a1, hN1, hq1, -, hsub, hkeep⟩ :=
          insert_prime_class D a hN q (hl q List.mem_cons_self) 0 hqD
        refine ⟨D1, a1, hN1, hq1, fun d hd => ?_, hkeep⟩
        rcases mem_insert.1 (hsub hd) with h | h
        · exact Or.inr h
        · exact Or.inl h
    obtain ⟨D2, a2, hN2, hl2, hsub2, hkeep2⟩ :=
      insert_prime_classes l (fun r hr => hl r (List.mem_cons_of_mem _ hr)) D1 a1 hN1
    have hqp : q.Prime := hl q List.mem_cons_self
    refine ⟨D2, a2, hN2, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr'
      · -- `r` survives the later insertions unless it is listed again.
        by_cases hrl : r ∈ l
        · exact hl2 r hrl
        · refine hkeep2 r hq1 fun s hs hsr => hrl ?_
          have hsp : s.Prime := hl s (List.mem_cons_of_mem _ hs)
          have : s = r := ((Nat.prime_dvd_prime_iff_eq hsp hqp).1 hsr)
          exact this ▸ hs
      · exact hl2 r hr'
    · intro d hd
      rcases hsub2 d hd with h | h
      · rcases hsub1 d h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (h' ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · intro d hd hnd
      exact hkeep2 d (hkeep1 d hd (hnd q List.mem_cons_self))
        (fun s hs => hnd s (List.mem_cons_of_mem _ hs))

/-! ## 2. Parity restriction -/

/-- The projected modulus after restricting to one parity: `d / 2` for even `d`, else `d`. -/
def half (d : ℕ) : ℕ := if 2 ∣ d then d / 2 else d

theorem half_dvd (d : ℕ) : half d ∣ d := by
  unfold half; split_ifs with h
  · exact Nat.div_dvd_of_dvd h
  · exact dvd_rfl

/-- The projected moduli are odd and greater than one. -/
theorem half_odd_gt (d : ℕ) (hd : 1 < d) (hd2 : d ≠ 2) (h4 : ¬ 4 ∣ d) :
    ¬ 2 ∣ half d ∧ 1 < half d := by
  unfold half
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left m two_pos]
    refine ⟨fun ⟨k, hk⟩ => h4 ⟨k, by omega⟩, by omega⟩
  · exact ⟨h, hd⟩

/-- **Parity restriction.** Write `c` for the residue of the class modulo `2` and restrict to
`x = c + 1 + 2 t`. The remaining classes become an indexed family of odd moduli `half d`. -/
theorem parity_restriction (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) :
    ∃ b : ℕ → ℤ,
      (∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2 + 1 + 2 * t)) ∧
      IsNDFam (D.erase 2) half b ∧ CoversFam (D.erase 2) half b ∧
      (∀ d ∈ D.erase 2, ¬ 2 ∣ half d ∧ 1 < half d) ∧
      (∀ d ∈ D.erase 2, ∀ e ∈ D.erase 2, d ≠ e → half d = half e → (2 ∣ d ↔ ¬ 2 ∣ e)) ∧
      (∀ d ∈ D.erase 2, ∀ e ∈ D.erase 2, d ≠ e → 2 ∣ d → 2 ∣ e →
        1 < Nat.gcd (half d) (half e)) := by
  obtain ⟨hgt, hND, hcov⟩ := hN
  have hNDc := (isND_iff D a).1 hND
  set c := a 2 with hc
  -- Every even class other than `2` has the opposite parity to `c`.
  have hpar : ∀ d ∈ D, d ≠ 2 → 2 ∣ d → ∃ s : ℤ, a d = c + 1 + 2 * s := by
    intro d hd hd2 h2d
    have hg : Nat.gcd 2 d = 2 := Nat.gcd_eq_left h2d
    have hne := hNDc 2 h2 d hd (Ne.symm hd2) (by rw [hg]; norm_num)
    rw [hg] at hne
    rcases Int.even_or_odd (a d - c) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd ((Int.modEq_iff_dvd).2 ⟨k, by push_cast; omega⟩) hne
    · exact ⟨k, by omega⟩
  -- Each class is a residue class in `t`.
  have hkey : ∀ d ∈ D.erase 2, ∃ bd : ℤ, ∀ t : ℤ,
      (InClass bd (half d) t ↔ InClass (a d) d (c + 1 + 2 * t)) := by
    intro d hd
    obtain ⟨hd2, hdD⟩ := mem_erase.1 hd
    by_cases h2d : 2 ∣ d
    · obtain ⟨s, hs⟩ := hpar d hdD hd2 h2d
      obtain ⟨m, rfl⟩ := h2d
      have hh : half (2 * m) = m := by simp [half, Nat.mul_div_cancel_left m two_pos]
      refine ⟨s, fun t => ?_⟩
      rw [hh]
      unfold InClass
      rw [hs]
      push_cast
      constructor
      · intro h
        exact Int.ModEq.add_left (c + 1) (Int.ModEq.mul_left' h)
      · intro h
        exact (Int.ModEq.mul_left_cancel_iff' (by norm_num)).1
          (Int.ModEq.add_left_cancel' (c + 1) h)
    · have hh : half d = d := by simp [half, h2d]
      have hcop : Nat.gcd d 2 = 1 := by
        rcases Nat.coprime_or_dvd_of_prime Nat.prime_two d with h | h
        · exact Nat.Coprime.symm h
        · exact absurd h h2d
      obtain ⟨x0, hx0d, hx02⟩ := (classes_meet_iff (a d) (c + 1) d 2).2
        (by rw [hcop]; exact Int.modEq_one)
      obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd).1 hx02
      refine ⟨-k, fun t => ?_⟩
      rw [hh]
      unfold InClass at hx0d ⊢
      have hgcd : Int.gcd (d : ℤ) 2 = 1 := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]; exact hcop
      constructor
      · intro h
        apply Int.ModEq.trans _ hx0d
        apply (Int.modEq_iff_dvd).2
        obtain ⟨j, hj⟩ := (Int.modEq_iff_dvd).1 h
        exact ⟨2 * j, by push_cast at hk ⊢; linarith⟩
      · intro h
        have h' : (d : ℤ) ∣ 2 * (-k - t) := by
          have := (Int.modEq_iff_dvd).1 (h.trans hx0d.symm)
          have e : x0 - (c + 1 + 2 * t) = 2 * (-k - t) := by push_cast at hk; linarith
          rwa [e] at this
        exact (Int.modEq_iff_dvd).2 (Int.dvd_of_dvd_mul_right_of_gcd_one h' hgcd)
  choose! b hb using hkey
  refine ⟨b, hb, ?_, ?_, ?_, ?_, ?_⟩
  · -- ND of the indexed family.
    intro d hd e he hde hg t ⟨htd, hte⟩
    obtain ⟨-, hdD⟩ := mem_erase.1 hd
    obtain ⟨-, heD⟩ := mem_erase.1 he
    have hg' : 1 < Nat.gcd d e := by
      have hdvd : Nat.gcd (half d) (half e) ∣ Nat.gcd d e :=
        Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (half_dvd d))
          ((Nat.gcd_dvd_right _ _).trans (half_dvd e))
      have hpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left _ (by have := hgt d hdD; omega)
      exact lt_of_lt_of_le hg (Nat.le_of_dvd hpos hdvd)
    exact hND d hdD e heD hde hg' _ ⟨(hb d hd t).1 htd, (hb e he t).1 hte⟩
  · -- Coverage.
    intro t
    obtain ⟨d, hdD, hx⟩ := hcov (c + 1 + 2 * t)
    have hd2 : d ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd).1 hx
      omega
    exact ⟨d, mem_erase.2 ⟨hd2, hdD⟩, (hb d (mem_erase.2 ⟨hd2, hdD⟩) t).2 hx⟩
  · intro d hd
    obtain ⟨hd2, hdD⟩ := mem_erase.1 hd
    exact half_odd_gt d (hgt d hdD) hd2 (h4 d hdD)
  · -- At most two copies: one odd source and one doubled source.
    intro d hd e he hde hh
    by_cases h2d : 2 ∣ d <;> by_cases h2e : 2 ∣ e
    · exfalso; apply hde
      simp only [half, h2d, h2e, if_true] at hh
      obtain ⟨m, rfl⟩ := h2d
      obtain ⟨m', rfl⟩ := h2e
      omega
    · exact ⟨fun _ => h2e, fun _ => h2d⟩
    · exact ⟨fun h => absurd h h2d, fun h => absurd h2e h⟩
    · exfalso; apply hde
      simpa [half, h2d, h2e] using hh
  · -- Two doubled odd moduli share a prime.
    intro d hd e he hde h2d h2e
    obtain ⟨hd2, hdD⟩ := mem_erase.1 hd
    obtain ⟨he2, heD⟩ := mem_erase.1 he
    obtain ⟨sd, hsd⟩ := hpar d hdD hd2 h2d
    obtain ⟨se, hse⟩ := hpar e heD he2 h2e
    by_contra hle
    have hpos : 0 < Nat.gcd (half d) (half e) :=
      Nat.gcd_pos_of_pos_left _ (by have := (half_odd_gt d (hgt d hdD) hd2 (h4 d hdD)).2; omega)
    have h1 : Nat.gcd (half d) (half e) = 1 := by omega
    obtain ⟨m, rfl⟩ := h2d
    obtain ⟨m', rfl⟩ := h2e
    have hhm : half (2 * m) = m := by simp [half, Nat.mul_div_cancel_left m two_pos]
    have hhm' : half (2 * m') = m' := by simp [half, Nat.mul_div_cancel_left m' two_pos]
    rw [hhm, hhm'] at h1
    have hg : Nat.gcd (2 * m) (2 * m') = 2 := by rw [Nat.gcd_mul_left, h1]
    apply hNDc (2 * m) hdD (2 * m') heD hde (by rw [hg]; norm_num)
    rw [hg, hsd, hse]
    apply (Int.modEq_iff_dvd).2
    exact ⟨se - sd, by push_cast; ring⟩

/-! ## 3. Restriction to one fibre of a prime, for indexed families -/

/-- The modulus after restricting to a fibre of `p`. -/
def red (p m : ℕ) : ℕ := if p ∣ m then m / p else m

theorem red_dvd (p m : ℕ) : red p m ∣ m := by
  unfold red; split_ifs with h
  · exact Nat.div_dvd_of_dvd h
  · exact dvd_rfl

/-- **Fibre restriction.** Restrict an ND covering indexed family to the fibre `x = v + p t` of a
prime `p`. A class whose modulus is prime to `p` survives with the same modulus. A class whose modulus
is divisible by `p` survives, with modulus divided by `p`, exactly when its residue is `v` modulo `p`;
otherwise it misses the fibre. The survivors form an ND covering indexed family, and the survivors
coming from moduli divisible by `p` have pairwise non-coprime reduced moduli. -/
theorem fibre_restriction {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (hND : IsNDFam I n b) (hcov : CoversFam I n b) (hpos : ∀ i ∈ I, 0 < n i)
    (p : ℕ) (hp : p.Prime) (v : ℤ) :
    ∃ b' : ι → ℤ,
      (∀ i ∈ I, p ∣ n i → ¬ b i ≡ v [ZMOD (p : ℤ)] → ∀ t : ℤ, ¬ InClass (b i) (n i) (v + p * t)) ∧
      (∀ i ∈ I.filter (fun i => ¬ p ∣ n i ∨ b i ≡ v [ZMOD (p : ℤ)]), ∀ t : ℤ,
        InClass (b' i) (red p (n i)) t ↔ InClass (b i) (n i) (v + p * t)) ∧
      IsNDFam (I.filter (fun i => ¬ p ∣ n i ∨ b i ≡ v [ZMOD (p : ℤ)])) (fun i => red p (n i)) b' ∧
      CoversFam (I.filter (fun i => ¬ p ∣ n i ∨ b i ≡ v [ZMOD (p : ℤ)])) (fun i => red p (n i)) b' ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → p ∣ n i → p ∣ n j → b i ≡ v [ZMOD (p : ℤ)] →
        b j ≡ v [ZMOD (p : ℤ)] → 1 < Nat.gcd (red p (n i)) (red p (n j))) := by
  classical
  set J := I.filter (fun i => ¬ p ∣ n i ∨ b i ≡ v [ZMOD (p : ℤ)]) with hJ
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hJI : ∀ i ∈ J, i ∈ I ∧ (¬ p ∣ n i ∨ b i ≡ v [ZMOD (p : ℤ)]) := fun i hi => by
    simpa [hJ] using hi
  -- Missing classes.
  have hmiss : ∀ i ∈ I, p ∣ n i → ¬ b i ≡ v [ZMOD (p : ℤ)] → ∀ t : ℤ,
      ¬ InClass (b i) (n i) (v + p * t) := by
    intro i _ hpn hb t ht
    apply hb
    have h1 : v + p * t ≡ v [ZMOD (p : ℤ)] := (Int.modEq_iff_dvd).2 ⟨-t, by ring⟩
    exact ((Int.ModEq.of_dvd (by exact_mod_cast hpn) ht).symm.trans h1)
  -- Each survivor is a residue class in `t`.
  have hkey : ∀ i ∈ J, ∃ bi : ℤ, ∀ t : ℤ,
      (InClass bi (red p (n i)) t ↔ InClass (b i) (n i) (v + p * t)) := by
    intro i hi
    obtain ⟨hiI, hcase⟩ := hJI i hi
    by_cases hpn : p ∣ n i
    · have hbv := hcase.resolve_left (not_not.2 hpn)
      obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd).1 hbv
      obtain ⟨m, hm⟩ := hpn
      have hr : red p (n i) = m := by
        simp [red, hm, Nat.mul_div_cancel_left m hp.pos]
      refine ⟨-k, fun t => ?_⟩
      rw [hr]
      unfold InClass
      have hb : b i = v + p * (-k) := by linarith
      rw [hb, hm]
      push_cast
      constructor
      · intro h
        exact Int.ModEq.add_left v (Int.ModEq.mul_left' h)
      · intro h
        exact (Int.ModEq.mul_left_cancel_iff' hp0).1 (Int.ModEq.add_left_cancel' v h)
    · have hr : red p (n i) = n i := by simp [red, hpn]
      have hcop : Nat.gcd (n i) p = 1 := by
        rcases Nat.coprime_or_dvd_of_prime hp (n i) with h | h
        · exact Nat.Coprime.symm h
        · exact absurd h hpn
      obtain ⟨x0, hx0n, hx0p⟩ := (classes_meet_iff (b i) v (n i) p).2
        (by rw [hcop]; exact Int.modEq_one)
      obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd).1 hx0p
      refine ⟨-k, fun t => ?_⟩
      rw [hr]
      unfold InClass at hx0n ⊢
      have hgcd : Int.gcd (n i : ℤ) p = 1 := by
        rw [Int.gcd_natCast_natCast]; exact hcop
      constructor
      · intro h
        apply Int.ModEq.trans _ hx0n
        apply (Int.modEq_iff_dvd).2
        obtain ⟨j, hj⟩ := (Int.modEq_iff_dvd).1 h
        exact ⟨p * j, by linear_combination (p : ℤ) * hj - hk⟩
      · intro h
        have h' : (n i : ℤ) ∣ p * (-k - t) := by
          have := (Int.modEq_iff_dvd).1 (h.trans hx0n.symm)
          have e : x0 - (v + p * t) = p * (-k - t) := by linear_combination -hk
          rwa [e] at this
        exact (Int.modEq_iff_dvd).2 (Int.dvd_of_dvd_mul_right_of_gcd_one h' hgcd)
  choose! b' hb' using hkey
  refine ⟨b', hmiss, hb', ?_, ?_, ?_⟩
  · intro i hi j hj hij hg t ⟨hti, htj⟩
    obtain ⟨hiI, -⟩ := hJI i hi
    obtain ⟨hjI, -⟩ := hJI j hj
    have hg' : 1 < Nat.gcd (n i) (n j) := by
      have hdvd : Nat.gcd (red p (n i)) (red p (n j)) ∣ Nat.gcd (n i) (n j) :=
        Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (red_dvd p _))
          ((Nat.gcd_dvd_right _ _).trans (red_dvd p _))
      exact lt_of_lt_of_le hg (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hpos i hiI)) hdvd)
    exact hND i hiI j hjI hij hg' _ ⟨(hb' i hi t).1 hti, (hb' j hj t).1 htj⟩
  · intro t
    obtain ⟨i, hiI, hx⟩ := hcov (v + p * t)
    have hiJ : i ∈ J := by
      simp only [hJ, mem_filter]
      refine ⟨hiI, ?_⟩
      by_cases hpn : p ∣ n i
      · right
        by_contra hb
        exact hmiss i hiI hpn hb t hx
      · left; exact hpn
    exact ⟨i, hiJ, (hb' i hiJ t).2 hx⟩
  · -- Survivors divisible by `p` share a prime after reduction.
    intro i hiI j hjI hij hpi hpj hbi hbj
    by_contra hle
    obtain ⟨m, hm⟩ := hpi
    obtain ⟨m', hm'⟩ := hpj
    have hr : red p (n i) = m := by simp [red, hm, Nat.mul_div_cancel_left m hp.pos]
    have hr' : red p (n j) = m' := by simp [red, hm', Nat.mul_div_cancel_left m' hp.pos]
    rw [hr, hr'] at hle
    have hm0 : 0 < m := by
      have := hpos i hiI; rw [hm] at this; exact Nat.pos_of_mul_pos_left this
    have h1 : Nat.gcd m m' = 1 := by
      have := Nat.gcd_pos_of_pos_left m' hm0; omega
    have hg : Nat.gcd (n i) (n j) = p := by rw [hm, hm', Nat.gcd_mul_left, h1, mul_one]
    obtain ⟨x, hx⟩ := (classes_meet_iff (b i) (b j) (n i) (n j)).2
      (by rw [hg]; exact hbi.trans hbj.symm)
    exact hND i hiI j hjI hij (by rw [hg]; exact hp.one_lt) x hx

/-- **If 3 is doubled** (paper, Section 3): when `6` is a modulus, every other doubled odd modulus
after the parity restriction is divisible by `3`. -/
theorem doubled_contain_three (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) (h6 : 6 ∈ D) :
    ∀ e ∈ D, e ≠ 2 → e ≠ 6 → 2 ∣ e → 3 ∣ half e := by
  intro e he he2 he6 h2e
  obtain ⟨b, -, -, -, -, -, hshare⟩ := parity_restriction D a hN h2 h4
  have hg := hshare 6 (mem_erase.2 ⟨by norm_num, h6⟩) e (mem_erase.2 ⟨he2, he⟩)
    (Ne.symm he6) (by norm_num) h2e
  have h63 : half 6 = 3 := by decide
  rw [h63] at hg
  rcases Nat.coprime_or_dvd_of_prime Nat.prime_three (half e) with h | h
  · rw [Nat.Coprime] at h; omega
  · exact h

end NDCS
