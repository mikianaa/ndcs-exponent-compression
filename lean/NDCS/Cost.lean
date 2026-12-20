/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Lemma 3, second half: `c_p(D) < 1` guarantees the lifts

The compression cost of the paper is
`c_p(D) = Σ_{j ≥ 2} p^{1-j} C_{p,j}(D)`, where `C_{p,j}(D)` counts the `p`-free parts `m` such that
`p^j m ∈ D` is marked. Marked moduli and such pairs `(m, j)` correspond one to one, so
`c_p(D) = Σ_{d ∈ D marked} p^{1 - v_p(d)}`, which is the definition used here.

Counting argument (paper, proof of Lemma 3): among the `p^{E-1}` lifts `r + p t` of a first digit `r`
modulo `p^E`, a marked modulus with exponent `v` forbids at most `p^{E-v}` of them.
The forbidden lifts therefore number at most `p^{E-1} c_p(D) < p^{E-1}`.
-/
import NDCS.Compression
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order

namespace NDCS

open Finset

open scoped Classical in
/-- The compression cost `c_p(D)` of the paper. -/
noncomputable def cost (p : ℕ) (D : Finset ℕ) : ℚ :=
  ∑ d ∈ D.filter (Marked p D), ((p : ℚ) ^ (vp p d - 1))⁻¹

theorem two_le_vp_of_marked {p : ℕ} {D : Finset ℕ} {d : ℕ} (h : Marked p D d) : 2 ≤ vp p d := by
  obtain ⟨_, _, _, h1, h2⟩ := h
  omega

/-- A marked modulus forbids at most `p ^ (E - v)` of the lifts `r + p t`, `t < p ^ (E - 1)`. -/
theorem card_bad_le (p : ℕ) (hp : p.Prime) (r : ℕ) (b : ℤ) (v E : ℕ) (hv : 1 ≤ v) (hvE : v ≤ E) :
    ((range (p ^ (E - 1))).filter
        (fun t : ℕ => ((r : ℤ) + p * (t : ℤ)) ≡ b [ZMOD ((p ^ v : ℕ) : ℤ)])).card ≤ p ^ (E - v) := by
  classical
  set q := p ^ (v - 1) with hq
  set B := (range (p ^ (E - 1))).filter
    (fun t : ℕ => ((r : ℤ) + p * (t : ℤ)) ≡ b [ZMOD ((p ^ v : ℕ) : ℤ)]) with hB
  have hq0 : 0 < q := pow_pos hp.pos _
  have hsplit : p ^ (E - 1) = q * p ^ (E - v) := by
    rw [hq, ← pow_add]; congr 1; omega
  -- Two forbidden values agree modulo `q`.
  have hmodq : ∀ t ∈ B, ∀ t' ∈ B, t % q = t' % q := by
    intro t ht t' ht'
    have h1 := (mem_filter.1 ht).2
    have h2 := (mem_filter.1 ht').2
    have h12 : ((p ^ v : ℕ) : ℤ) ∣ (p : ℤ) * ((t' : ℤ) - t) := by
      have := (Int.ModEq.trans h1 h2.symm)
      have := (Int.modEq_iff_dvd).1 this
      have e : ((r : ℤ) + p * t') - (r + p * t) = (p : ℤ) * ((t' : ℤ) - t) := by ring
      rw [e] at this; exact this
    have hpv : ((p ^ v : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) := by
      rw [hq]; push_cast; rw [← pow_succ']; congr 1; omega
    rw [hpv] at h12
    have hqd : (q : ℤ) ∣ (t' : ℤ) - t :=
      Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hp.ne_zero) h12
    exact (Nat.modEq_iff_dvd.2 hqd)
  -- Hence `t ↦ t / q` is injective on `B`, with values below `p ^ (E - v)`.
  calc B.card ≤ (range (p ^ (E - v))).card := by
        apply Finset.card_le_card_of_injOn (fun t => t / q)
        · intro t ht
          have htN : t < p ^ (E - 1) := mem_range.1 (mem_filter.1 ht).1
          simp only [coe_range, Set.mem_Iio]
          rw [hsplit] at htN
          exact Nat.div_lt_of_lt_mul htN
        · intro t ht t' ht' h
          have hm := hmodq t ht t' ht'
          simp only at h
          rw [← Nat.div_add_mod t q, ← Nat.div_add_mod t' q, h, hm]
    _ = p ^ (E - v) := card_range _

/-- **Lemma 3, existence of lifts.** If `c_p(D) < 1`, every first digit has a lift avoiding all
marked prefixes. -/
theorem lifts_of_cost_lt_one (p : ℕ) (hp : p.Prime) (D : Finset ℕ) (a : ℕ → ℤ)
    (hcost : cost p D < 1) (r : ℕ) :
    ∃ ℓ : ℤ, ℓ ≡ (r : ℤ) [ZMOD (p : ℤ)] ∧
      ∀ d ∈ D, Marked p D d → ¬ ℓ ≡ a d [ZMOD ((p ^ vp p d : ℕ) : ℤ)] := by
  classical
  set M := D.filter (Marked p D) with hM
  set E := D.sup (vp p) with hE
  have hvE : ∀ d ∈ M, 2 ≤ vp p d ∧ vp p d ≤ E := fun d hd =>
    ⟨two_le_vp_of_marked (mem_filter.1 hd).2, Finset.le_sup (f := vp p) (mem_filter.1 hd).1⟩
  set N := p ^ (E - 1) with hN
  set bad : ℕ → Finset ℕ := fun d => (range N).filter
    (fun t : ℕ => ((r : ℤ) + p * (t : ℤ)) ≡ a d [ZMOD ((p ^ vp p d : ℕ) : ℤ)]) with hbad
  -- Total number of forbidden lifts.
  have hsum : (M.biUnion bad).card ≤ ∑ d ∈ M, p ^ (E - vp p d) := by
    refine (card_biUnion_le).trans (sum_le_sum fun d hd => ?_)
    exact card_bad_le p hp r (a d) (vp p d) E (by have := (hvE d hd).1; omega) (hvE d hd).2
  have hlt : ∑ d ∈ M, p ^ (E - vp p d) < N := by
    by_cases hMe : M = ∅
    · rw [hMe, sum_empty]; exact pow_pos hp.pos _
    obtain ⟨d0, hd0⟩ := nonempty_iff_ne_empty.2 hMe
    have hE1 : 1 ≤ E := by have := hvE d0 hd0; omega
    have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have key : ((∑ d ∈ M, p ^ (E - vp p d) : ℕ) : ℚ) = (N : ℚ) * cost p D := by
      rw [cost, ← hM, mul_sum]
      push_cast
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨h2, hle⟩ := hvE d hd
      rw [hN]
      push_cast
      have : E - 1 = (E - vp p d) + (vp p d - 1) := by omega
      rw [this, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hpq.ne'), mul_one]
    have hNpos : (0 : ℚ) < N := by exact_mod_cast pow_pos hp.pos _
    have : ((∑ d ∈ M, p ^ (E - vp p d) : ℕ) : ℚ) < (N : ℚ) := by
      rw [key]; exact mul_lt_of_lt_one_right hNpos hcost
    exact_mod_cast this
  -- Some lift is not forbidden.
  have hcard : (M.biUnion bad).card < (range N).card := by
    rw [card_range]; exact lt_of_le_of_lt hsum hlt
  obtain ⟨t, htN, ht⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨(r : ℤ) + p * t, ?_, ?_⟩
  · apply (Int.modEq_iff_dvd).2
    exact ⟨-(t : ℤ), by ring⟩
  · intro d hd hmk hcong
    apply ht
    rw [mem_biUnion]
    exact ⟨d, mem_filter.2 ⟨hd, hmk⟩, mem_filter.2 ⟨htN, hcong⟩⟩

end NDCS
