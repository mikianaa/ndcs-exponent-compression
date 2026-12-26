/- Adapted from NDCS, Copyright (c) 2026 Yu Hashimoto; see LICENSE-upstream-NDCS.txt. -/
import NDCSGeneral.Fibre

namespace NDCSGeneral
open NDCS Finset

/-- Dropping a factor of 2 does not change the large-prime support rank. -/
theorem rank_two_mul (m : ℕ) (hm : m ≠ 0) : rankAboveFive (2*m) = rankAboveFive m := by
  unfold rankAboveFive
  rw [Nat.primeFactors_mul (by decide : (2:ℕ) ≠ 0) hm, Nat.prime_two.primeFactors, filter_union]
  norm_num [Finset.filter_singleton]

/-- Parity geometry from the preceding development, with only the weak local
    condition. The old proof's unrestricted ND conclusions are NOT imported. -/
theorem parity_weak_geometry (D : Finset ℕ) (a : ℕ → ℤ) (hgt : ∀ d ∈ D, 1 < d) (hW : WeakLocal D a) (hcov : Covers D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) :
    ∃ b : ℕ → ℤ,
      (∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2 + 1 + 2 * t)) ∧
      CoversFam (D.erase 2) half b ∧
      (∀ d ∈ D.erase 2, ¬ 2 ∣ half d ∧ 1 < half d) ∧
      (∀ d ∈ D.erase 2, ∀ e ∈ D.erase 2, d ≠ e → half d = half e → (2 ∣ d ↔ ¬ 2 ∣ e)) := by
  have hNDc := (weakLocal_iff D a).1 hW
  set c := a 2 with hc
  -- Every even class other than `2` has the opposite parity to `c`.
  have hpar : ∀ d ∈ D, d ≠ 2 → 2 ∣ d → ∃ s : ℤ, a d = c + 1 + 2 * s := by
    intro d hd hd2 h2d
    have hg : Nat.gcd 2 d = 2 := Nat.gcd_eq_left h2d
    have hr : rankAboveFive 2 = 0 := by
      unfold rankAboveFive
      rw [Nat.prime_two.primeFactors]
      norm_num [Finset.filter_singleton]
    have hne := hNDc 2 h2 d hd (Ne.symm hd2) (by
      unfold LocalPair
      rw [hg, hr]
      norm_num)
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
  refine ⟨b, hb, ?_, ?_, ?_⟩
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

/-- The reduced modulus retains all prime factors above 5. -/
theorem rank_half (d : ℕ) (hd : 1 < d) : rankAboveFive (half d) = rankAboveFive d := by
  by_cases h : 2 ∣ d
  · obtain ⟨m, rfl⟩ := h
    have hm : m ≠ 0 := by omega
    have hh : half (2*m) = m := by simp [half, Nat.mul_div_cancel_left m two_pos]
    rw [hh, rank_two_mul m hm]
  · simp [half, h]

/-- If both sources have even modulus the gcd doubles under lifting, and
    otherwise it equals the gcd of the projected moduli. -/
theorem gcd_half_cases (d e : ℕ) :
    Nat.gcd d e = if 2 ∣ d ∧ 2 ∣ e then 2 * Nat.gcd (half d) (half e)
      else Nat.gcd (half d) (half e) := by
  by_cases hd : 2 ∣ d <;> by_cases he : 2 ∣ e
  · obtain ⟨m, rfl⟩ := hd
    obtain ⟨n, rfl⟩ := he
    simp [half, Nat.gcd_mul_left]
  · obtain ⟨m, rfl⟩ := hd
    have hcop : Nat.Coprime 2 e := (Nat.coprime_or_dvd_of_prime Nat.prime_two e).resolve_right he
    have hg : Nat.gcd (2*m) e = Nat.gcd m e := by
      rw [Nat.gcd_comm, hcop.gcd_mul_left_cancel_right, Nat.gcd_comm]
    simpa [half, he, Nat.mul_div_cancel_left, two_pos] using hg
  · obtain ⟨n, rfl⟩ := he
    have hcop : Nat.Coprime 2 d := (Nat.coprime_or_dvd_of_prime Nat.prime_two d).resolve_right hd
    simpa [half, hd, Nat.mul_div_cancel_left, two_pos] using hcop.gcd_mul_left_cancel_right n
  · simp [half, hd, he]

/-- A projected pair satisfying the odd-side gcd and rank tests is an
    original local pair. It may have the same projected modulus at distinct indices. -/
theorem localPair_of_odd_projected (d e : ℕ) (hd : 1 < d) (he : 1 < e)
    (hg : 1 < Nat.gcd (half d) (half e)) (h15 : Nat.gcd (half d) (half e) ∣ 15)
    (hr : min (rankAboveFive (half d)) (rankAboveFive (half e)) ≤ 3) : LocalPair d e := by
  unfold LocalPair
  rw [rank_half d hd, rank_half e he] at hr
  refine ⟨?_, ?_, hr⟩ <;> rw [gcd_half_cases] <;> split_ifs
  · omega
  · exact hg
  · exact Nat.mul_dvd_mul_left 2 h15
  · exact h15.trans (by decide)

/-- The odd projected classes are disjoint for gcd 3,5,15 with the short
    rank condition, as required in Lemma 2 of the weak-structure manuscript. -/
theorem odd_projected_separated {D : Finset ℕ} {a b : ℕ → ℤ}
    (hgt : ∀ d ∈ D, 1 < d) (hW : WeakLocal D a)
    (hb : ∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2 + 1 + 2*t))
    {d e : ℕ} (hd : d ∈ D.erase 2) (he : e ∈ D.erase 2) (hne : d ≠ e)
    (hg : 1 < Nat.gcd (half d) (half e)) (h15 : Nat.gcd (half d) (half e) ∣ 15)
    (hr : min (rankAboveFive (half d)) (rankAboveFive (half e)) ≤ 3) :
    ∀ t : ℤ, ¬ (InClass (b d) (half d) t ∧ InClass (b e) (half e) t) := by
  intro t ht
  have hdD := (mem_erase.mp hd).2
  have heD := (mem_erase.mp he).2
  exact hW d hdD e heD hne (localPair_of_odd_projected d e (hgt d hdD) (hgt e heD) hg h15 hr)
    _ ⟨(hb d hd t).1 ht.1, (hb e he t).1 ht.2⟩

/-- In a weak local cover containing 2, all other even sources use the
    same opposite parity, since the gcd test with 2 always applies. -/
theorem even_sources_modEq_two {D : Finset ℕ} {a : ℕ → ℤ}
    (hW : WeakLocal D a) (h2 : 2 ∈ D) {d e : ℕ}
    (hd : d ∈ D.erase 2) (he : e ∈ D.erase 2) (hd2 : 2 ∣ d) (he2 : 2 ∣ e) :
    a d ≡ a e [ZMOD 2] := by
  have hr : rankAboveFive 2 = 0 := by
    unfold rankAboveFive
    rw [Nat.prime_two.primeFactors]
    norm_num [Finset.filter_singleton]
  have hne (m : ℕ) (hm : m ∈ D.erase 2) (h2m : 2 ∣ m) : ¬ a 2 ≡ a m [ZMOD 2] := by
    have hg : Nat.gcd 2 m = 2 := Nat.gcd_eq_left h2m
    have hp : LocalPair 2 m := by unfold LocalPair; rw [hg, hr]; norm_num
    have h := (weakLocal_iff D a).1 hW 2 h2 m (mem_erase.mp hm).2 (mem_erase.mp hm).1.symm hp
    rw [hg] at h
    exact_mod_cast h
  have hd' := hne d hd hd2
  have he' := hne e he he2
  change a 2 % 2 ≠ a d % 2 at hd'
  change a 2 % 2 ≠ a e % 2 at he'
  change a d % 2 = a e % 2
  omega

/-- Doubled odd moduli have intersecting supports whenever one has rank ≤ 3.
    This is the other claim of the weak note's first structural lemma. -/
theorem short_even_sources_gcd_half {D : Finset ℕ} {a : ℕ → ℤ}
    (hgt : ∀ d ∈ D, 1 < d) (hW : WeakLocal D a) (h2 : 2 ∈ D)
    (h4 : ∀ d ∈ D, ¬ 4 ∣ d) {d e : ℕ} (hd : d ∈ D.erase 2) (he : e ∈ D.erase 2)
    (hne : d ≠ e) (hd2 : 2 ∣ d) (he2 : 2 ∣ e)
    (hr : min (rankAboveFive (half d)) (rankAboveFive (half e)) ≤ 3) :
    1 < Nat.gcd (half d) (half e) := by
  have hdD := (mem_erase.mp hd).2
  have heD := (mem_erase.mp he).2
  have hhd := (half_odd_gt d (hgt d hdD) (mem_erase.mp hd).1 (h4 d hdD)).2
  have hpos := Nat.gcd_pos_of_pos_left (half e) (by omega : 0 < half d)
  by_contra hn
  have hg1 : Nat.gcd (half d) (half e) = 1 := by omega
  have hg : Nat.gcd d e = 2 := by rw [gcd_half_cases, if_pos ⟨hd2, he2⟩, hg1]
  have hp : LocalPair d e := by
    rw [rank_half d (hgt d hdD), rank_half e (hgt e heD)] at hr
    unfold LocalPair
    rw [hg]
    norm_num [hr]
  apply (weakLocal_iff D a).1 hW d hdD e heD hne hp
  rw [hg]
  exact_mod_cast even_sources_modEq_two hW h2 hd he hd2 he2

end NDCSGeneral
