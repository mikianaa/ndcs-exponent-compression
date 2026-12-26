/- Adapted from NDCS, Copyright (c) 2026 Yu Hashimoto; see LICENSE-upstream-NDCS.txt. -/
import NDCS.NormalForm
import NDCSGeneral.LocalCondition

namespace NDCSGeneral
open NDCS Finset

/-- Pure CRT geometry of a fibre restriction. This is the previous theorem's
    geometric part, deliberately independent of any disjointness assumption. -/
theorem fibre_geometry {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (hcov : CoversFam I n b)
    (p : ℕ) (hp : p.Prime) (v : ℤ) :
    ∃ b' : ι → ℤ,
      (∀ i ∈ I, p ∣ n i → ¬ b i ≡ v [ZMOD (p : ℤ)] → ∀ t : ℤ, ¬ InClass (b i) (n i) (v + p * t)) ∧
      (∀ i ∈ I.filter (fun i => ¬ p ∣ n i ∨ b i ≡ v [ZMOD (p : ℤ)]), ∀ t : ℤ,
        InClass (b' i) (red p (n i)) t ↔ InClass (b i) (n i) (v + p * t)) ∧
      CoversFam (I.filter (fun i => ¬ p ∣ n i ∨ b i ≡ v [ZMOD (p : ℤ)])) (fun i => red p (n i)) b'  := by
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
  refine ⟨b', hmiss, hb', ?_⟩
  intro t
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

end NDCSGeneral
