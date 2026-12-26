/- Adapted from NDCS, Copyright (c) 2026 Yu Hashimoto; see LICENSE-upstream-NDCS.txt. -/
import NDCSGeneral.LocalCondition
import NDCS.NormalForm

namespace NDCSGeneral
open NDCS Finset

/-- Disjointness required only on a prescribed set of modulus pairs. -/
def PairSeparated (P : ℕ → ℕ → Prop) (D : Finset ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ d ∈ D, ∀ e ∈ D, d ≠ e → P d e → ¬ a d ≡ a e [ZMOD (Nat.gcd d e : ℤ)]

/-- See NDCS.insert_prime_class. The proof only needs separation on old pairs
    and the fact that every tested pair has gcd > 1; the new prime class is
    separated from *all* noncoprime survivors, regardless of the chosen P. -/
theorem insert_prime_preserving (P : ℕ → ℕ → Prop)
    (hP : ∀ d e, P d e → 1 < Nat.gcd d e)
    (D : Finset ℕ) (a : ℕ → ℤ) (hgt : ∀ d ∈ D, 1 < d)
    (hsep : PairSeparated P D a) (hcov : Covers D a)
    (p : ℕ) (hp : p.Prime) (r : ℤ) (hpD : p ∉ D) :
    ∃ D' : Finset ℕ, ∃ a' : ℕ → ℤ, (∀ d ∈ D', 1 < d) ∧
      PairSeparated P D' a' ∧ Covers D' a' ∧ p ∈ D' ∧ a' p = r ∧
      D' ⊆ insert p D ∧ ∀ d ∈ D, ¬ p ∣ d → d ∈ D' := by
  classical
  set K := D.filter (fun d => ¬ (p ∣ d ∧ a d ≡ r [ZMOD (p : ℤ)])) with hK
  set a' : ℕ → ℤ := Function.update a p r with ha'
  have ha'p : a' p = r := by simp [ha']
  have ha'd : ∀ d ∈ D, a' d = a d := fun d hd => by
    have : d ≠ p := fun h => hpD (h ▸ hd)
    simp [ha', this]
  have hKD : ∀ d ∈ K, d ∈ D ∧ ¬ (p ∣ d ∧ a d ≡ r [ZMOD (p : ℤ)]) := fun d hd => by
    simpa [hK] using hd
  refine ⟨insert p K, a', ?_, ?_, ?_, mem_insert_self p K, ha'p, ?_, ?_⟩
  · intro d hd
    rcases mem_insert.1 hd with rfl | hd
    · exact hp.one_lt
    · exact hgt d (hKD d hd).1
  · have hpd : ∀ d ∈ K, 1 < Nat.gcd p d → ¬ a' p ≡ a' d [ZMOD (Nat.gcd p d : ℤ)] := by
      intro d hd hg hcong
      have hpdv : p ∣ d := by
        rcases (Nat.coprime_or_dvd_of_prime hp d) with h | h
        · rw [Nat.Coprime] at h; omega
        · exact h
      have hg' : Nat.gcd p d = p := Nat.gcd_eq_left hpdv
      rw [hg', ha'p, ha'd d (hKD d hd).1] at hcong
      exact (hKD d hd).2 ⟨hpdv, hcong.symm⟩
    intro d hd e he hde hpair hcong
    have hg := hP d e hpair
    rcases mem_insert.1 hd with rfl | hd' <;> rcases mem_insert.1 he with rfl | he'
    · exact hde rfl
    · exact hpd e he' hg hcong
    · rw [Nat.gcd_comm] at hg hcong
      exact hpd d hd' hg hcong.symm
    · rw [ha'd d (hKD d hd').1, ha'd e (hKD e he').1] at hcong
      exact hsep d (hKD d hd').1 e (hKD e he').1 hde hpair hcong
  · intro x
    obtain ⟨d, hd, hx⟩ := hcov x
    by_cases hdel : p ∣ d ∧ a d ≡ r [ZMOD (p : ℤ)]
    · refine ⟨p, mem_insert_self p K, ?_⟩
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

/-- Weak local insertion is a direct instance of the reusable pair predicate theorem. -/
theorem insert_prime_weak (D : Finset ℕ) (a : ℕ → ℤ) (hgt : ∀ d ∈ D, 1 < d)
    (hW : WeakLocal D a) (hcov : Covers D a) (p : ℕ) (hp : p.Prime) (r : ℤ) (hpD : p ∉ D) :
    ∃ D' : Finset ℕ, ∃ a' : ℕ → ℤ, (∀ d ∈ D', 1 < d) ∧ WeakLocal D' a' ∧
      Covers D' a' ∧ p ∈ D' ∧ a' p = r ∧ D' ⊆ insert p D ∧
      ∀ d ∈ D, ¬ p ∣ d → d ∈ D' := by
  obtain ⟨D', a', hgt', hsep, hcov', hp', hr', hsub, hkeep⟩ :=
    insert_prime_preserving LocalPair (fun _ _ h => h.1) D a hgt
      ((weakLocal_iff D a).1 hW) hcov p hp r hpD
  exact ⟨D', a', hgt', (weakLocal_iff D' a').2 hsep, hcov', hp', hr', hsub, hkeep⟩

/-- Iterate prime insertion for an arbitrary tested-pair condition.
    The resulting family uses only old moduli or inserted primes, and
    retains every original modulus coprime to all inserted primes. -/
theorem saturate_primes (P : ℕ → ℕ → Prop)
    (hP : ∀ d e, P d e → 1 < Nat.gcd d e) :
    ∀ (l : List ℕ), (∀ q ∈ l, q.Prime) →
      ∀ (D : Finset ℕ) (a : ℕ → ℤ),
      (∀ d ∈ D, 1 < d) → PairSeparated P D a → Covers D a →
      ∃ D' : Finset ℕ, ∃ a' : ℕ → ℤ,
        (∀ d ∈ D', 1 < d) ∧ PairSeparated P D' a' ∧ Covers D' a' ∧
        (∀ q ∈ l, q ∈ D') ∧ (∀ d ∈ D', d ∈ D ∨ d ∈ l) ∧
        ∀ d ∈ D, (∀ q ∈ l, ¬ q ∣ d) → d ∈ D'
  | [], _, D, a, hgt, hs, hc =>
      ⟨D, a, hgt, hs, hc, by simp, fun d hd => Or.inl hd, fun d hd _ => hd⟩
  | q :: l, hl, D, a, hgt, hs, hc => by
    obtain ⟨D1, a1, hgt1, hs1, hc1, hq1, hsub1, hkeep1⟩ :
      ∃ D1 : Finset ℕ, ∃ a1 : ℕ → ℤ,
        (∀ d ∈ D1, 1 < d) ∧ PairSeparated P D1 a1 ∧ Covers D1 a1 ∧
        q ∈ D1 ∧ (∀ d ∈ D1, d ∈ D ∨ d = q) ∧
        ∀ d ∈ D, ¬ q ∣ d → d ∈ D1 := by
      by_cases hqD : q ∈ D
      · exact ⟨D, a, hgt, hs, hc, hqD, fun d hd => Or.inl hd, fun d hd _ => hd⟩
      · obtain ⟨D1, a1, hgt1, hs1, hc1, hq1, -, hsub, hkeep⟩ :=
          insert_prime_preserving P hP D a hgt hs hc q (hl q List.mem_cons_self) 0 hqD
        refine ⟨D1, a1, hgt1, hs1, hc1, hq1, fun d hd => ?_, hkeep⟩
        rcases mem_insert.1 (hsub hd) with h | h
        · exact Or.inr h
        · exact Or.inl h
    obtain ⟨D2, a2, hgt2, hs2, hc2, hl2, hsub2, hkeep2⟩ :=
      saturate_primes P hP l (fun r hr => hl r (List.mem_cons_of_mem _ hr)) D1 a1 hgt1 hs1 hc1
    have hqp : q.Prime := hl q List.mem_cons_self
    refine ⟨D2, a2, hgt2, hs2, hc2, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr'
      · by_cases hrl : r ∈ l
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

/-- Reduction to a saturated weak-local counterexample. The new moduli
    are primes, so the original squarefree hypothesis is preserved. -/
theorem saturate_weak_squarefree (l : List ℕ) (hl : ∀ q ∈ l, q.Prime)
    (D : Finset ℕ) (a : ℕ → ℤ) (hgt : ∀ d ∈ D, 1 < d)
    (hsq : ∀ d ∈ D, Squarefree d) (hW : WeakLocal D a) (hcov : Covers D a) :
    ∃ D' : Finset ℕ, ∃ a' : ℕ → ℤ,
      (∀ d ∈ D', 1 < d) ∧ (∀ d ∈ D', Squarefree d) ∧
      WeakLocal D' a' ∧ Covers D' a' ∧ (∀ q ∈ l, q ∈ D') ∧
      (∀ d ∈ D', d ∈ D ∨ d ∈ l) ∧
      ∀ d ∈ D, (∀ q ∈ l, ¬ q ∣ d) → d ∈ D' := by
  obtain ⟨D', a', hgt', hs', hc', hl', hsub, hkeep⟩ :=
    saturate_primes LocalPair (fun _ _ h => h.1) l hl D a hgt ((weakLocal_iff D a).1 hW) hcov
  refine ⟨D', a', hgt', ?_, (weakLocal_iff D' a').2 hs', hc', hl', hsub, hkeep⟩
  intro d hd
  rcases hsub d hd with h | h
  · exact hsq d h
  · exact (hl d h).squarefree

/-- It suffices to rule out covers containing prescribed prime moduli.
    This is a reduction of the target, not a proof of noncoverage. -/
theorem weak_noncoverage_of_saturated (l : List ℕ) (hl : ∀ q ∈ l, q.Prime)
    (H : ∀ (D : Finset ℕ) (a : ℕ → ℤ), (∀ d ∈ D, 1 < d) →
      (∀ d ∈ D, Squarefree d) → WeakLocal D a → (∀ q ∈ l, q ∈ D) →
      ¬ Covers D a) : WeakSquarefreeNoncoverage := by
  intro D a hgt hsq hW hc
  obtain ⟨D', a', hgt', hsq', hW', hc', hl', -, -⟩ :=
    saturate_weak_squarefree l hl D a hgt hsq hW hc
  exact H D' a' hgt' hsq' hW' hl' hc'

end NDCSGeneral

