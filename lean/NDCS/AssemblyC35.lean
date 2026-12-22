/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, assembly (part 3a): the case `35b` of Section 3.2

Paper, Section 3.2, "Exactly one class modulo 15 at some quinary digit": fix that quinary digit `u`
and the ternary digit `w` used neither by the class modulo `3` nor by the class modulo `15`.
Beyond the base list there remain the list of classes `3 d` (with `5 ∤ d`) at `w` and the first and
second copies of classes `15 d` at `(w, u)`; classes `5 d` with `3 ∤ d` cannot remain (they would
meet the class modulo `15`). We prove (`split35b`):

* such `w`, `u` exist (`Slice35`);
* after removing the core primes `3` and `5` (`red35`) the extras are greater than one, odd, and
  prime to `3` and `5`;
* their supports **intersect pairwise** (two extras with coprime reduced moduli would have gcd `3`
  or `15` and agree modulo it, contradicting ND);
* hence either no extra is a singleton and each of the three lists obeys a rule of Section 6
  (`Lists35`, "lists with a dummy 5"), or all extras are centred at the prime `p ≥ 7` of a
  singleton (`Centre35`: `7n` for `p = 7`, a large centre for `p ≥ 11`).
-/
import NDCS.AssemblyLemmas

namespace NDCS
namespace Assembly

open Finset

variable {D : Finset ℕ} {a b : ℕ → ℤ}

theorem half_eq_three {d : ℕ} (h : half d = 3) : d = 3 ∨ d = 6 := by
  unfold half at h
  split_ifs at h with h2
  · omega
  · omega

theorem half_eq_15 {d : ℕ} (h : half d = 15) : d = 15 ∨ d = 30 := by
  unfold half at h
  split_ifs at h with h2
  · omega
  · omega

/-- ND on the odd side, in congruence form. -/
theorem ParityCtx.nd (hP : ParityCtx D a b) : ∀ d ∈ D.erase 2, ∀ e ∈ D.erase 2, d ≠ e →
    1 < Nat.gcd (half d) (half e) →
    ¬ b d ≡ b e [ZMOD ((Nat.gcd (half d) (half e) : ℕ) : ℤ)] := by
  intro d hd e he hde hg hc
  have hND := (parity_family D a hP.counter.ndcs b hP.parity).1
  obtain ⟨x, hx⟩ := (classes_meet_iff (b d) (b e) (half d) (half e)).2 hc
  exact hND d hd e he hde hg x hx

/-- The shape of an extra of the `35b` slice. -/
theorem Slice35.shape {w u : ℤ} (hS : Slice35 D a b w u) {d : ℕ} (hd : d ∈ D.erase 2)
    (hx : Extra35 b w u d) :
    (half d = 3 * red35 d ∨ half d = 15 * red35 d) ∧ 1 < red35 d ∧
      ¬ 2 ∣ red35 d ∧ ¬ 3 ∣ red35 d ∧ ¬ 5 ∣ red35 d := by
  have hC := hS.parity.counter
  obtain ⟨hd2, hdD⟩ := mem_erase.1 hd
  obtain ⟨hodd, hgt⟩ := half_odd_gt d (hC.gt d hdD) hd2 (hC.not4 d hdD)
  have h9 : ¬ 9 ∣ half d := fun h => hC.not9 d hdD (h.trans (half_dvd d))
  have h25 : ¬ 25 ∣ half d := fun h =>
    hC.sq 5 (by simp [sixPrimes]) d hdD (by norm_num; exact h.trans (half_dvd d))
  obtain ⟨d₁, hd₁, h15₁, hu₁, hw₁, huniq⟩ := hS.hu
  rcases hx with ⟨h3, h5, hbw⟩ | ⟨h15, hbw, hbu⟩
  · have hr : red35 d = half d / 3 := by simp [red35, h5]
    have hshape : half d = 3 * red35 d := by rw [hr]; omega
    refine ⟨Or.inl hshape, ?_, ?_, ?_, ?_⟩
    · by_contra hle
      have : half d = 3 := by omega
      exact hS.hw3 d hd this hbw
    · intro h; exact hodd (by rw [hshape]; exact Dvd.dvd.mul_left h 3)
    · intro h; exact h9 (by rw [hshape]; exact mul_dvd_mul_left 3 h)
    · intro h; exact h5 (by rw [hshape]; exact Dvd.dvd.mul_left h 3)
  · have h5 : 5 ∣ half d := (by norm_num : 5 ∣ 15).trans h15
    have hr : red35 d = half d / 15 := by simp [red35, h5]
    have hshape : half d = 15 * red35 d := by rw [hr]; omega
    refine ⟨Or.inr hshape, ?_, ?_, ?_, ?_⟩
    · by_contra hle
      have h1 : half d = 15 := by omega
      have := huniq d hd h1 hbu
      subst this
      exact hw₁ hbw
    · intro h; exact hodd (by rw [hshape]; exact Dvd.dvd.mul_left h 15)
    · intro h
      exact h9 (by rw [hshape, show 15 * red35 d = 9 * (5 * (red35 d / 3)) by omega]; exact
        dvd_mul_right 9 _)
    · intro h
      exact h25 (by rw [hshape, show 15 * red35 d = 25 * (3 * (red35 d / 5)) by omega]; exact
        dvd_mul_right 25 _)

/-- **The extras of the `35b` slice intersect pairwise.** -/
theorem Slice35.inter {w u : ℤ} (hS : Slice35 D a b w u) {d e : ℕ} (hd : d ∈ D.erase 2)
    (he : e ∈ D.erase 2) (hde : d ≠ e) (hxd : Extra35 b w u d) (hxe : Extra35 b w u e) :
    1 < Nat.gcd (red35 d) (red35 e) := by
  obtain ⟨hsd, hgd, -, -, h5d⟩ := hS.shape hd hxd
  obtain ⟨hse, hge, -, -, h5e⟩ := hS.shape he hxe
  by_contra hle
  have hcop : Nat.Coprime (red35 d) (red35 e) := by
    have : 0 < Nat.gcd (red35 d) (red35 e) := Nat.gcd_pos_of_pos_left _ (by omega)
    unfold Nat.Coprime; omega
  have hc5d : Nat.Coprime (red35 d) 5 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5d).symm
  have hc5e : Nat.Coprime (red35 e) 5 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5e).symm
  have hw : ∀ x, Extra35 b w u x → b x ≡ w [ZMOD 3] := by
    intro x hx; rcases hx with h | h
    · exact h.2.2
    · exact h.2.1
  have hwd := hw d hxd
  have hwe := hw e hxe
  have nd := hS.parity.nd d hd e he hde
  rcases hsd with hsd | hsd <;> rcases hse with hse | hse
  · have hg : Nat.gcd (half d) (half e) = 3 := by
      rw [hsd, hse, Nat.gcd_mul_left, hcop]
    rw [hg] at nd
    exact nd (by norm_num) (hwd.trans hwe.symm)
  · have hg : Nat.gcd (half d) (half e) = 3 := by
      rw [hsd, hse, show 15 * red35 e = 3 * (5 * red35 e) by ring, Nat.gcd_mul_left,
        Nat.Coprime.mul_right hc5d hcop]
    rw [hg] at nd
    exact nd (by norm_num) (hwd.trans hwe.symm)
  · have hg : Nat.gcd (half d) (half e) = 3 := by
      rw [hsd, hse, show 15 * red35 d = 3 * (5 * red35 d) by ring, Nat.gcd_mul_left,
        Nat.Coprime.mul_left hc5e.symm hcop]
    rw [hg] at nd
    exact nd (by norm_num) (hwd.trans hwe.symm)
  · have hg : Nat.gcd (half d) (half e) = 15 := by
      rw [hsd, hse, Nat.gcd_mul_left, hcop]
    rw [hg] at nd
    have hud : b d ≡ u [ZMOD 5] := by
      rcases hxd with h | h
      · exact absurd (by rw [hsd]; exact Dvd.dvd.mul_right (by norm_num) _) h.2.1
      · exact h.2.2
    have hue : b e ≡ u [ZMOD 5] := by
      rcases hxe with h | h
      · exact absurd (by rw [hse]; exact Dvd.dvd.mul_right (by norm_num) _) h.2.1
      · exact h.2.2
    apply nd (by norm_num)
    unfold Int.ModEq at *
    push_cast
    omega

/-- **The routing of `35b`.** -/
theorem split35b (hP : ParityCtx D a b) (h : C35b D b) :
    ∃ w u : ℤ, Slice35 D a b w u ∧
      ((∃ k3 kF kS, Lists35 D b w u k3 kF kS) ∨ ∃ p, Centre35 D b w u p) := by
  classical
  obtain ⟨hbase, h1530, hnot⟩ := h
  have hC := hP.counter
  have h6 := hbase.1
  -- the class modulo `15`
  set d₁ : ℕ := if 15 ∈ D then 15 else 30 with hd₁def
  have hd₁D : d₁ ∈ D := by
    rw [hd₁def]; split_ifs with h15
    · exact h15
    · exact h1530.resolve_left h15
  have hd₁E : d₁ ∈ D.erase 2 := mem_erase.2 ⟨by rw [hd₁def]; split_ifs <;> norm_num, hd₁D⟩
  have hh₁ : half d₁ = 15 := by rw [hd₁def]; split_ifs <;> decide
  have h3E : (3 : ℕ) ∈ D.erase 2 := mem_erase.2 ⟨by norm_num, hC.mem_of_le5 Nat.prime_three
    (by norm_num)⟩
  have hh3 : half 3 = 3 := by decide
  have h3ne : (3 : ℕ) ≠ d₁ := by rw [hd₁def]; split_ifs <;> norm_num
  have hne3 : ¬ b 3 ≡ b d₁ [ZMOD 3] := by
    have nd := hP.nd 3 h3E d₁ hd₁E h3ne (by rw [hh3, hh₁]; decide)
    rw [hh3, hh₁] at nd
    simpa using nd
  set u := b d₁
  set w := -(b 3 + b d₁)
  have hS : Slice35 D a b w u := by
    refine ⟨hP, hbase, ?_, ⟨d₁, hd₁E, hh₁, Int.ModEq.refl _, ?_, ?_⟩⟩
    · intro d hd hd3 hc
      rcases half_eq_three hd3 with rfl | rfl
      · unfold Int.ModEq at hc hne3; omega
      · exact h6 (mem_erase.1 hd).2
    · intro hc; unfold Int.ModEq at hc hne3; omega
    · intro e he he15 heu
      have heD := (mem_erase.1 he).2
      by_contra hne
      apply hnot
      change b e ≡ b d₁ [ZMOD 5] at heu
      by_cases h15 : 15 ∈ D
      · have hd15 : d₁ = 15 := by rw [hd₁def, if_pos h15]
        rw [hd15] at heu hne
        rcases half_eq_15 he15 with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨h15, heD, heu.symm⟩
      · have hd30 : d₁ = 30 := by rw [hd₁def, if_neg h15]
        rw [hd30] at hne
        rcases half_eq_15 he15 with rfl | rfl
        · exact absurd heD h15
        · exact absurd rfl hne
  refine ⟨w, u, hS, ?_⟩
  by_cases hs : ∃ d ∈ D.erase 2, Extra35 b w u d ∧ IsSing (red35 d)
  · obtain ⟨d₀, hd₀, hx₀, p, hsp⟩ := hs
    right
    refine ⟨p, hsp.1, ?_, ?_, ⟨d₀, hd₀, hx₀, hsp⟩⟩
    · obtain ⟨-, -, h2, h3, h5⟩ := hS.shape hd₀ hx₀
      obtain ⟨hp, k, hk, he⟩ := hsp
      have hpd : p ∣ red35 d₀ := by rw [he]; exact dvd_pow_self p (by omega)
      have : p ≠ 2 := fun h => h2 (h ▸ hpd)
      have : p ≠ 3 := fun h => h3 (h ▸ hpd)
      have : p ≠ 5 := fun h => h5 (h ▸ hpd)
      have : p ≠ 4 := fun h => by rw [h] at hp; norm_num at hp
      have : p ≠ 6 := fun h => by rw [h] at hp; norm_num at hp
      have := hp.two_le
      omega
    · intro e he hxe
      by_cases hde : d₀ = e
      · subst hde
        obtain ⟨-, k, hk, he⟩ := hsp
        rw [he]; exact dvd_pow_self p (by omega)
      · exact dvd_of_meets_singleton hsp (hS.inter hd₀ he hde hx₀ hxe)
  · push Not at hs
    left
    have mk : ∀ X : ℕ → Prop, (∀ d, X d → Extra35 b w u d) → ∃ k, Free35 D X k := by
      intro X hX
      obtain ⟨r, hrd, hst, hp⟩ := exists_rule ((D.erase 2).filter X) red35
        (fun d hd e he hde => hS.inter (mem_filter.1 hd).1 (mem_filter.1 he).1 hde
          (hX d (mem_filter.1 hd).2) (hX e (mem_filter.1 he).2))
        (fun d hd => (hS.shape (mem_filter.1 hd).1 (hX d (mem_filter.1 hd).2)).2.1)
        (fun d hd => ⟨(hS.shape (mem_filter.1 hd).1 (hX d (mem_filter.1 hd).2)).2.2.1,
          (hS.shape (mem_filter.1 hd).1 (hX d (mem_filter.1 hd).2)).2.2.2.1⟩)
        (fun d hd => hs d (mem_filter.1 hd).1 (hX d (mem_filter.1 hd).2))
      exact ⟨keyOf r, fun d hd hXd => hs d hd (hX d hXd), r, hrd, hst, rfl,
        fun d hd hXd => hp d (mem_filter.2 ⟨hd, hXd⟩)⟩
    obtain ⟨k3, h3⟩ := mk (L3 b w) (fun d h => Or.inl h)
    obtain ⟨kF, hF⟩ := mk (fun d => L15 b w u d ∧ ¬ 2 ∣ d) (fun d h => Or.inr h.1)
    obtain ⟨kS, hS'⟩ := mk (fun d => L15 b w u d ∧ 2 ∣ d) (fun d h => Or.inr h.1)
    exact ⟨k3, kF, kS, h3, hF, hS'⟩

end Assembly
end NDCS
