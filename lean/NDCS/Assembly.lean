/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, assembly (part 3): exhaustiveness of the routing, and Theorem 4 from `CaseBounds`

This file proves:

* `normalize`: a counterexample to Theorem 4 (as quantified in `SixPrimeTheorem`) yields a
  normalized counterexample `Counter D a` (paper, Section 3, first paragraph: insert the classes
  of all primes up to `max 5 (largest modulus)` with `insert_prime_classes`).
* `routing`: **the routing of Section 3.1 is exhaustive.** For a normalized counterexample, with the
  parity residues `b` of `ternary_slice`, either the odd side is in one of the Section 3.2 cases
  (`C35Case`: a single `3`, a doubled `5`), or some admissible ternary slice `v` is in one of the
  slice cases (`SliceCase`). The proof follows the paper's three cases:
  1. `3` doubled (`6 ∈ D`): the remaining ternary digit; the extras `B ∪ C` are singleton-free
     (lists) or centred at the prime `p` of a singleton (`5t`, `7f`, large centre);
  2. `3` single, `A` singleton-free: a slice without a singleton in `B` gives lists; otherwise the
     singleton primes of the two slices coincide (`5f`, `7f`, large-centre mixture) or differ (the
     larger one: `7f` with two copies of `21`, else `mixed7`; a large-centre mixture);
  3. `3` single, `A` with a singleton at `p`: `p = 5` gives Section 3.2 (`35a`, `35c`, and `35b`,
     which `split35b` routes further to lists with a dummy `5`, `7n`, or a large centre); for
     `p ≥ 7` a slice
     without a singleton in `B` gives `mixed7` or a large-centre mixture, a slice with a singleton
     at `r ≠ p` gives two centres, and otherwise both slices are centred at `p` (`7f`, large).
  The two slices of a single `3` are `b 3 + 1` and `b 3 + 2`; for a doubled `3` the slice is
  `-(b 3 + b 6)`, the digit used by neither class.
* `sixPrimeTheorem_of_caseBounds`: **Theorem 4 (`SixPrimeTheorem`) follows from `CaseBounds`**,
  i.e. from the per-case contradictions, by `normalize`, `routing`, and a dispatch of each case to
  its certificate key (saturation flag, centres `5, 7, 11, 13, ≥ 17`, counts `a, b, c`).

Downstream, `sixPrimeTheorem_of_caseBounds` combines with `no_squarefree_NDCS`
(`Squarefree.lean`) and `Theorem1.lean`: once `CaseBounds` is proved, Corollary 2 and Theorem 1 are
unconditional. `CaseBounds` itself is **not** proved here (see `AssemblyDefs.lean`).
-/
import NDCS.AssemblyC35
import NDCS.AssemblyCopies

namespace NDCS
namespace Assembly

open Finset

variable {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}

/-! ## Normalization -/

/-- **Normalization** (Section 3): from a counterexample to Theorem 4, a normalized one. -/
theorem normalize (D : Finset ℕ) (a : ℕ → ℤ) (hsq : ∀ p ∈ sixPrimes, ¬ p ^ 2 ∣ D.lcm id)
    (hN : IsNDCS D a) : ∃ D' : Finset ℕ, ∃ a' : ℕ → ℤ, Counter D' a' := by
  set M := max 5 (D.sup id) with hM
  set l := (List.range (M + 1)).filter (fun q => decide q.Prime) with hl
  have hml : ∀ q, q ∈ l ↔ q < M + 1 ∧ q.Prime := by
    intro q; simp [hl, List.mem_filter, List.mem_range]
  have hlp : ∀ q ∈ l, q.Prime := fun q hq => ((hml q).1 hq).2
  obtain ⟨D', a', hN', hin, hsub, -⟩ := insert_prime_classes l hlp D a hN
  refine ⟨D', a', ⟨hN', ?_, ?_⟩⟩
  · intro p hp d hd hdiv
    have hpp : p.Prime := by
      simp only [sixPrimes, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    rcases hsub d hd with hdD | hdl
    · exact hsq p hp (hdiv.trans (Finset.dvd_lcm (f := id) hdD))
    · have hdp := hlp d hdl
      have h1 : p ∣ d := (dvd_pow_self p two_ne_zero).trans hdiv
      rcases hdp.eq_one_or_self_of_dvd p h1 with h | h
      · exact hpp.one_lt.ne' h
      · subst h
        have := Nat.le_of_dvd hdp.pos hdiv
        have := hpp.two_le
        nlinarith
  · intro p hp hle
    apply hin
    rw [hml]
    refine ⟨?_, hp⟩
    rcases hle with h | ⟨d, hd, h⟩
    · have : 5 ≤ M := le_max_left _ _
      omega
    · rcases hsub d hd with hdD | hdl
      · have : d ≤ M := (Finset.le_sup (f := id) hdD).trans (le_max_right _ _)
        omega
      · have := ((hml d).1 hdl).1
        omega

/-! ## Constructors for `SliceCase` -/

theorem SliceCase.ofLists {kA kB kC : ListKey} (h : ListsCase D b v kA kB kC) :
    SliceCase D b v := Or.inl ⟨kA, kB, kC, h⟩
theorem SliceCase.ofT5 (h : T5Case D b v) : SliceCase D b v := Or.inr (Or.inl h)
theorem SliceCase.ofF5 (h : F5Case D b v) : SliceCase D b v := Or.inr (Or.inr (Or.inl h))
theorem SliceCase.ofF7 (h : F7Case D b v) : SliceCase D b v := Or.inr (Or.inr (Or.inr (Or.inl h)))
theorem SliceCase.ofTwo {p r : ℕ} (h : TwoCase D b v p r) : SliceCase D b v :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, r, h⟩))))
theorem SliceCase.ofLarge {p : ℕ} {sA sB sC : Status} (h : LargeCase D b v p sA sB sC) :
    SliceCase D b v := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, sA, sB, sC, h⟩)))))
theorem SliceCase.ofMixed7 (h : Mixed7Case D b v) : SliceCase D b v :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

theorem Counter.two_mem (h : Counter D a) : 2 ∈ D := h.mem_of_le5 Nat.prime_two (by norm_num)
theorem Counter.three_mem (h : Counter D a) : 3 ∈ D := h.mem_of_le5 Nat.prime_three (by norm_num)
theorem Counter.five_mem (h : Counter D a) : 5 ∈ D := h.mem_of_le5 Nat.prime_five (by norm_num)

/-! ## Common building blocks -/

/-- Lists: no singleton in `A` and in `B` on the slice (hence none in `C`). -/
theorem SliceCtx.lists_of (ctx : SliceCtx D a b v)
    (hA : ∀ d ∈ slice D b v, InA D d → ¬ IsSing (proj d))
    (hB : ∀ d ∈ slice D b v, InB D b v d → ¬ IsSing (proj d)) : SliceCase D b v := by
  obtain ⟨kA, hkA⟩ := ctx.free_A hA
  obtain ⟨kB, hkB⟩ := ctx.free_B hB
  obtain ⟨kC, hkC⟩ := ctx.free_C (ctx.C_nosing hB)
  exact SliceCase.ofLists ⟨hkA, hkB, hkC⟩

/-- A large centre `p ≥ 11` at which all extras are centred. -/
theorem large_all {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) (hs : HasSing D b v p)
    (hc : AllCentred D b v p) : SliceCase D b v :=
  SliceCase.ofLarge (sA := .centred) (sB := .centred) (sC := .centred)
    ⟨hp, h11, hs, fun d hd hX => hc d hd (Or.inl hX), fun d hd hX => hc d hd (Or.inr (Or.inl hX)),
      fun d hd hX => hc d hd (Or.inr (Or.inr hX))⟩

/-- A large centre `p ≥ 11` of `B ∪ C` mixed with a singleton-free `A`. -/
theorem SliceCtx.large_mix (ctx : SliceCtx D a b v)
    (hA : ∀ d ∈ slice D b v, InA D d → ¬ IsSing (proj d)) {d₀ p : ℕ}
    (hd₀ : d₀ ∈ slice D b v) (hB₀ : InB D b v d₀) (hs : SingletonAt p (proj d₀)) (h11 : 11 ≤ p) :
    SliceCase D b v := by
  obtain ⟨kA, hkA⟩ := ctx.free_A hA
  have hc := ctx.BC_centred hd₀ (Or.inl hB₀) hs
  exact SliceCase.ofLarge (sA := .free kA) (sB := .centred) (sC := .centred)
    ⟨hs.1, h11, ⟨d₀, hd₀, Or.inr (Or.inl hB₀), hs⟩, hkA, fun d hd hX => hc d hd (Or.inl hX),
      fun d hd hX => hc d hd (Or.inr hX)⟩

theorem seven_mem : (7 : ℕ) ∈ sixPrimes := by simp [sixPrimes]
theorem five_mem : (5 : ℕ) ∈ sixPrimes := by simp [sixPrimes]

/-! ## Case 1: `3` doubled -/

/-- **Case 1** of the routing (`6 ∈ D`). -/
theorem SliceCtx.case1 (ctx : SliceCtx D a b v) (h6 : 6 ∈ D) : SliceCase D b v := by
  have hAe : ∀ d ∈ slice D b v, ¬ InA D d :=
    slice_A_empty_of_six D a ctx.counter.ndcs ctx.counter.two_mem ctx.counter.not4 h6 b v
  by_cases hs : ∃ d ∈ slice D b v, Extra D b v d ∧ IsSing (proj d)
  · obtain ⟨d₀, hd₀, hx₀, p, hsp⟩ := hs
    have hBC₀ : InB D b v d₀ ∨ InC D b v d₀ := hx₀.resolve_left (hAe d₀ hd₀)
    have hcen : AllCentred D b v p := by
      intro e he hx
      rcases hx with hA | hBC
      · exact absurd hA (hAe e he)
      · exact ctx.BC_centred hd₀ hBC₀ hsp e he hBC
    have hhs : HasSing D b v p := ⟨d₀, hd₀, hx₀, hsp⟩
    rcases prime_cases hsp.1 (ctx.sing_ge5 hd₀ hsp) with rfl | rfl | h | h | h
    · exact SliceCase.ofT5 ⟨h6, hcen, hhs⟩
    · exact SliceCase.ofF7 ⟨Or.inl h6, hcen, hhs,
      InstOne.copies_le_three_noA ctx 7 (fun d hd ha => (hAe d hd ha).elim)⟩
    · exact large_all hsp.1 (by omega) hhs hcen
    · exact large_all hsp.1 (by omega) hhs hcen
    · exact large_all hsp.1 (by omega) hhs hcen
  · push Not at hs
    exact ctx.lists_of (fun d hd hA => absurd hA (hAe d hd))
      (fun d hd hB => hs d hd (Or.inr (Or.inl hB)))

/-! ## Case 2: `3` single, `A` singleton-free -/

/-- Case 2 with the larger singleton prime `7` in `B` on the slice: `7f` if `21` is doubled,
`mixed7` otherwise. -/
theorem SliceCtx.case2_seven (ctx : SliceCtx D a b v) (h6 : 6 ∉ D)
    (hA : ∀ d ∈ slice D b v, InA D d → ¬ IsSing (proj d)) {d₀ : ℕ}
    (hd₀ : d₀ ∈ slice D b v) (hB₀ : InB D b v d₀) (hs : SingletonAt 7 (proj d₀)) :
    SliceCase D b v := by
  have hBC := ctx.BC_centred hd₀ (Or.inl hB₀) hs
  by_cases h21 : 21 ∈ D ∧ 42 ∈ D
  · have hAc := ctx.A_centred_of_copies Nat.prime_seven (by norm_num; exact h21.1)
      (by norm_num; exact h21.2)
    refine SliceCase.ofF7 ⟨Or.inr ⟨h6, h21⟩, ?_, ⟨d₀, hd₀, Or.inr (Or.inl hB₀), hs⟩,
      InstOne.copies_le_three_noA ctx 7 (InstOne.noA_core_of_nosing Nat.prime_seven hA)⟩
    intro e he hx
    rcases hx with hAe | hBCe
    · exact hAc e he hAe
    · exact hBC e he hBCe
  · have h7 : proj d₀ = 7 := ctx.sing_eq hd₀ seven_mem hs
    refine SliceCase.ofMixed7 ⟨h6, ⟨d₀, hd₀, Or.inr (Or.inl hB₀), h7, ?_⟩, Or.inl
      ⟨ctx.free_A hA, fun d hd hX => hBC d hd (Or.inl hX), fun d hd hX => hBC d hd (Or.inr hX)⟩⟩
    intro d hd hx ⟨q, hq⟩
    rcases hx with hAd | hBd | hCd
    · exact absurd ⟨q, hq⟩ (hA d hd hAd)
    · have hq7 : q = 7 := (ctx.BC_unique hd₀ hd (Or.inl hB₀) (Or.inl hBd) hs hq).symm
      subst hq7
      have hd7 := ctx.sing_eq hd seven_mem hq
      by_contra hne
      exact ctx.lists.1 d hd d₀ hd₀ hne (Or.inr (Or.inr (Or.inl ⟨hBd, hB₀⟩))) (hd7.trans h7.symm)
    · have hq7 : q = 7 := (ctx.BC_unique hd₀ hd (Or.inl hB₀) (Or.inr hCd) hs hq).symm
      subst hq7
      have hd7 := ctx.sing_eq hd seven_mem hq
      exfalso
      apply h21
      obtain ⟨h3, h2, -, hhD, -⟩ := hCd
      obtain ⟨k, hk⟩ := h3
      have hk7 : k = 7 := by rw [← proj_of_three hk]; exact hd7
      have hdD := (mem_erase.1 (mem_erase_of_slice hd)).2
      have hh : half d = 21 := by rw [hk, hk7]
      have hd42 : d = 42 := by
        have : half d = d / 2 := by simp [half, h2]
        omega
      exact ⟨hh ▸ hhD, hd42 ▸ hdD⟩

/-- **Case 2** of the routing (`6 ∉ D`, no singleton in `A`), given the two slices. -/
theorem case2 {v₁ v₂ : ℤ} (ctx₁ : SliceCtx D a b v₁) (ctx₂ : SliceCtx D a b v₂)
    (hvv : ¬ v₁ ≡ v₂ [ZMOD 3]) (h6 : 6 ∉ D)
    (hAs : ∀ d ∈ D.erase 2, InA D d → ¬ IsSing (half d)) :
    ∃ v, SliceCtx D a b v ∧ SliceCase D b v := by
  have hA : ∀ {w : ℤ}, ∀ d ∈ slice D b w, InA D d → ¬ IsSing (proj d) := by
    intro w d hd hAd
    rw [proj_of_not3 hAd.1]
    exact hAs d (mem_erase_of_slice hd) hAd
  by_cases hB₁ : ∃ d ∈ slice D b v₁, InB D b v₁ d ∧ IsSing (proj d)
  swap
  · push Not at hB₁
    exact ⟨v₁, ctx₁, ctx₁.lists_of hA hB₁⟩
  by_cases hB₂ : ∃ d ∈ slice D b v₂, InB D b v₂ d ∧ IsSing (proj d)
  swap
  · push Not at hB₂
    exact ⟨v₂, ctx₂, ctx₂.lists_of hA hB₂⟩
  obtain ⟨d₁, hd₁, hB1, p₁, hs₁⟩ := hB₁
  obtain ⟨d₂, hd₂, hB2, p₂, hs₂⟩ := hB₂
  have hp₁ := ctx₁.sing_ge5 hd₁ hs₁
  have hp₂ := ctx₂.sing_ge5 hd₂ hs₂
  by_cases hpp : p₁ = p₂
  · subst hpp
    have hsame : ∀ q ∈ sixPrimes, SingletonAt q (proj d₁) → SingletonAt q (proj d₂) →
        3 * q ∈ D ∧ 6 * q ∈ D ∧ ∀ e ∈ D.erase 2, InA D e → q ∣ half e := by
      intro q hq h1 h2
      exact case2_same_prime D a ctx₁.counter.ndcs ctx₁.counter.two_mem ctx₁.counter.not4 b v₁ v₂
        hvv (ctx₁.counter.sq q hq) (mem_erase_of_slice hd₁) (mem_erase_of_slice hd₂) hB1.1 hB2.1
        hB1.2.1 hB2.2.1 h1 h2
    have hBC := ctx₁.BC_centred hd₁ (Or.inl hB1) hs₁
    have hhs : HasSing D b v₁ p₁ := ⟨d₁, hd₁, Or.inr (Or.inl hB1), hs₁⟩
    rcases prime_cases hs₁.1 hp₁ with rfl | rfl | h | h | h
    · obtain ⟨h15, h30, hAc⟩ := hsame 5 five_mem hs₁ hs₂
      refine ⟨v₁, ctx₁, SliceCase.ofF5 ⟨h6, by simpa using h15, by simpa using h30, ?_, hhs,
        InstOne.copies_le_two_noAC ctx₁ 5 (InstOne.noA_core_of_nosing (by decide) hA)
          (InstOne.noC_core_of_other_slice ctx₁ hvv 5 d₂ hB2 (ctx₂.sing_eq hd₂ five_mem hs₂))⟩⟩
      intro e he hx
      rcases hx with hAe | hBCe
      · rw [proj_of_not3 hAe.1]; exact hAc e (mem_erase_of_slice he) hAe
      · exact hBC e he hBCe
    · obtain ⟨h21, h42, hAc⟩ := hsame 7 seven_mem hs₁ hs₂
      refine ⟨v₁, ctx₁, SliceCase.ofF7 ⟨Or.inr ⟨h6, by simpa using h21, by simpa using h42⟩, ?_, hhs,
        InstOne.copies_le_three_noA ctx₁ 7 (InstOne.noA_core_of_nosing Nat.prime_seven hA)⟩⟩
      intro e he hx
      rcases hx with hAe | hBCe
      · rw [proj_of_not3 hAe.1]; exact hAc e (mem_erase_of_slice he) hAe
      · exact hBC e he hBCe
    · exact ⟨v₁, ctx₁, ctx₁.large_mix hA hd₁ hB1 hs₁ (by omega)⟩
    · exact ⟨v₁, ctx₁, ctx₁.large_mix hA hd₁ hB1 hs₁ (by omega)⟩
    · exact ⟨v₁, ctx₁, ctx₁.large_mix hA hd₁ hB1 hs₁ (by omega)⟩
  · by_cases h11 : 11 ≤ p₁
    · exact ⟨v₁, ctx₁, ctx₁.large_mix hA hd₁ hB1 hs₁ h11⟩
    by_cases h11' : 11 ≤ p₂
    · exact ⟨v₂, ctx₂, ctx₂.large_mix hA hd₂ hB2 hs₂ h11'⟩
    rcases prime_cases hs₁.1 hp₁ with rfl | rfl | h | h | h <;>
      rcases prime_cases hs₂.1 hp₂ with rfl | rfl | h' | h' | h' <;>
      first
      | omega
      | exact ⟨v₂, ctx₂, ctx₂.case2_seven h6 hA hd₂ hB2 hs₂⟩
      | exact ⟨v₁, ctx₁, ctx₁.case2_seven h6 hA hd₁ hB1 hs₁⟩

/-! ## Case 3: `3` single, a singleton in `A` at `p ≥ 7` -/

/-- Case 3 on a slice without a singleton in `B`: `mixed7` (`p = 7`) or a large-centre mixture. -/
theorem SliceCtx.case3_free (ctx : SliceCtx D a b v) (h6 : 6 ∉ D) {d₀ p : ℕ}
    (hd₀ : d₀ ∈ D.erase 2) (hA₀ : InA D d₀) (hs₀ : SingletonAt p (half d₀)) (hp7 : 7 ≤ p)
    (hB : ∀ d ∈ slice D b v, InB D b v d → ¬ IsSing (proj d)) : SliceCase D b v := by
  have hAc := ctx.A_centred hd₀ hA₀ hs₀
  have hCc := ctx.C_centred hd₀ hA₀ hs₀ (by omega)
  have hd₀s : d₀ ∈ slice D b v := mem_slice_of_A hd₀ hA₀
  have hs₀' : SingletonAt p (proj d₀) := by rw [proj_of_not3 hA₀.1]; exact hs₀
  obtain ⟨kB, hkB⟩ := ctx.free_B hB
  rcases prime_cases hs₀.1 (by omega) with h | rfl | h | h | h
  · omega
  · have h7 : proj d₀ = 7 := ctx.sing_eq hd₀s seven_mem hs₀'
    refine SliceCase.ofMixed7 ⟨h6, ⟨d₀, hd₀s, Or.inl hA₀, h7, ?_⟩, Or.inr ⟨hAc, ⟨kB, hkB⟩, hCc⟩⟩
    intro d hd hx ⟨q, hq⟩
    rcases hx with hAd | hBd | hCd
    · have hq7 : q = 7 := (ctx.A_unique hd₀s hd hA₀ hAd hs₀' hq).symm
      subst hq7
      have hd7 := ctx.sing_eq hd seven_mem hq
      by_contra hne
      exact ctx.lists.1 d hd d₀ hd₀s hne (Or.inr (Or.inl ⟨hAd, hA₀⟩)) (hd7.trans h7.symm)
    · exact absurd ⟨q, hq⟩ (hB d hd hBd)
    · exact absurd ⟨q, hq⟩ (ctx.C_nosing hB d hd hCd)
  all_goals
    exact SliceCase.ofLarge (sA := .centred) (sB := .free kB) (sC := .centred)
      ⟨hs₀.1, by omega, ⟨d₀, hd₀s, Or.inl hA₀, hs₀'⟩, hAc, hkB, hCc⟩

/-- Case 3 with a singleton at `r ≠ p` in `B` on the slice: two centres. -/
theorem SliceCtx.case3_two (ctx : SliceCtx D a b v) (h6 : 6 ∉ D) {d₀ d₁ p r : ℕ}
    (hd₀ : d₀ ∈ D.erase 2) (hA₀ : InA D d₀) (hs₀ : SingletonAt p (half d₀)) (hp7 : 7 ≤ p)
    (hd₁ : d₁ ∈ slice D b v) (hB₁ : InB D b v d₁) (hs₁ : SingletonAt r (proj d₁))
    (hrp : r ≠ p) : SliceCase D b v :=
  SliceCase.ofTwo ⟨h6, hs₀.1, hs₁.1, Ne.symm hrp, hp7, ctx.sing_ge5 hd₁ hs₁, ⟨d₀, hd₀, hA₀, hs₀⟩,
    ⟨d₁, hd₁, hB₁, hs₁⟩,
    fun e he h2e => case3_doubled_centred D a ctx.counter.ndcs ctx.counter.two_mem
      ctx.counter.not4 hd₀ hA₀ hs₀ e he h2e,
    ctx.BC_centred hd₁ (Or.inl hB₁) hs₁, ctx.C_centred hd₀ hA₀ hs₀ (by omega)⟩

/-- **Case 3** of the routing (`6 ∉ D`, a singleton at `p ≥ 7` in `A`), given the two slices. -/
theorem case3 {v₁ v₂ : ℤ} (ctx₁ : SliceCtx D a b v₁) (ctx₂ : SliceCtx D a b v₂)
    (hvv : ¬ v₁ ≡ v₂ [ZMOD 3]) (h6 : 6 ∉ D) {d₀ p : ℕ}
    (hd₀ : d₀ ∈ D.erase 2) (hA₀ : InA D d₀) (hs₀ : SingletonAt p (half d₀)) (hp7 : 7 ≤ p) :
    ∃ v, SliceCtx D a b v ∧ SliceCase D b v := by
  by_cases hB₁ : ∃ d ∈ slice D b v₁, InB D b v₁ d ∧ IsSing (proj d)
  swap
  · push Not at hB₁
    exact ⟨v₁, ctx₁, ctx₁.case3_free h6 hd₀ hA₀ hs₀ hp7 hB₁⟩
  by_cases hB₂ : ∃ d ∈ slice D b v₂, InB D b v₂ d ∧ IsSing (proj d)
  swap
  · push Not at hB₂
    exact ⟨v₂, ctx₂, ctx₂.case3_free h6 hd₀ hA₀ hs₀ hp7 hB₂⟩
  obtain ⟨d₁, hd₁, hB1, r₁, hs₁⟩ := hB₁
  obtain ⟨d₂, hd₂, hB2, r₂, hs₂⟩ := hB₂
  by_cases hr₁ : r₁ = p
  swap
  · exact ⟨v₁, ctx₁, ctx₁.case3_two h6 hd₀ hA₀ hs₀ hp7 hd₁ hB1 hs₁ hr₁⟩
  by_cases hr₂ : r₂ = p
  swap
  · exact ⟨v₂, ctx₂, ctx₂.case3_two h6 hd₀ hA₀ hs₀ hp7 hd₂ hB2 hs₂ hr₂⟩
  rw [hr₁] at hs₁
  rw [hr₂] at hs₂
  -- both slices are centred at `p` in `B`
  have hAc := ctx₁.A_centred hd₀ hA₀ hs₀
  have hBC := ctx₁.BC_centred hd₁ (Or.inl hB1) hs₁
  have hcen : AllCentred D b v₁ p := by
    intro e he hx
    rcases hx with hAe | hBCe
    · exact hAc e he hAe
    · exact hBC e he hBCe
  have hhs : HasSing D b v₁ p := ⟨d₁, hd₁, Or.inr (Or.inl hB1), hs₁⟩
  rcases prime_cases hs₁.1 (by omega) with h | rfl | h | h | h
  · omega
  · obtain ⟨h21, h42, -⟩ := case2_same_prime D a ctx₁.counter.ndcs ctx₁.counter.two_mem
      ctx₁.counter.not4 b v₁ v₂ hvv (ctx₁.counter.sq 7 seven_mem) (mem_erase_of_slice hd₁)
      (mem_erase_of_slice hd₂) hB1.1 hB2.1 hB1.2.1 hB2.2.1 hs₁ hs₂
    exact ⟨v₁, ctx₁, SliceCase.ofF7 ⟨Or.inr ⟨h6, by simpa using h21, by simpa using h42⟩, hcen, hhs,
      InstOne.copies_le_three_noC ctx₁ 7
        (InstOne.noC_core_of_other_slice ctx₁ hvv 7 d₂ hB2 (ctx₂.sing_eq hd₂ seven_mem hs₂))⟩⟩
  all_goals exact ⟨v₁, ctx₁, large_all hs₁.1 (by omega) hhs hcen⟩

/-! ## Section 3.2: `A` with a singleton at `5` -/

/-- **Section 3.2**: a singleton at `5` in `A` gives one of the cases `35a`, `35b`, `35c`. -/
theorem case35 (hP : ParityCtx D a b) (h6 : 6 ∉ D) {d₀ : ℕ} (hd₀ : d₀ ∈ D.erase 2)
    (hA₀ : InA D d₀) (hs₀ : SingletonAt 5 (half d₀)) : C35Case D b := by
  have hC := hP.counter
  have hdD := (mem_erase.1 hd₀).2
  have h5 : half d₀ = 5 := sing_eq_of_dvd (hC.sq 5 five_mem d₀ hdD) (half_dvd d₀) hs₀
  have h10 : d₀ = 10 := by
    have : half d₀ = d₀ / 2 := by simp [half, hA₀.2.1]
    have := hA₀.2.1
    omega
  have hbase : C35Base D := ⟨h6, hC.five_mem, h10 ▸ hdD, fun e he h2e =>
    h5 ▸ case3_doubled_centred D a hC.ndcs hC.two_mem hC.not4 hd₀ hA₀ hs₀ e he h2e⟩
  by_cases h15 : 15 ∈ D ∨ 30 ∈ D
  · by_cases hc : 15 ∈ D ∧ 30 ∈ D ∧ b 15 ≡ b 30 [ZMOD 5]
    · exact Or.inr (Or.inr ⟨hbase, hc⟩)
    · exact Or.inr (Or.inl ⟨hbase, h15, hc⟩)
  · push Not at h15
    exact Or.inl ⟨hbase, h15⟩

/-! ## The routing -/

/-- **Exhaustiveness of the routing** (Sections 3, 3.1, 3.2). -/
theorem routing (D : Finset ℕ) (a : ℕ → ℤ) (hC : Counter D a) :
    ∃ b : ℕ → ℤ, ParityCtx D a b ∧
      (C35Case D b ∨ ∃ v, SliceCtx D a b v ∧ SliceCase D b v) := by
  obtain ⟨b, hb, hts⟩ := ternary_slice D a hC.ndcs hC.two_mem hC.not4
  have hP : ParityCtx D a b := ⟨hC, hb⟩
  refine ⟨b, hP, ?_⟩
  have mk : ∀ v, (∀ d ∈ D.erase 2, half d = 3 → ¬ b d ≡ v [ZMOD 3]) → SliceCtx D a b v :=
    fun v hv => ⟨hC, hb, hv, hts v⟩
  have h3E : 3 ∈ D.erase 2 := mem_erase.2 ⟨by norm_num, hC.three_mem⟩
  have hh3 : half 3 = 3 := by decide
  by_cases h6 : 6 ∈ D
  · -- `3` doubled: the classes of `3` and `6` use two ternary digits
    have h6E : 6 ∈ D.erase 2 := mem_erase.2 ⟨by norm_num, h6⟩
    have hh6 : half 6 = 3 := by decide
    have hne : ¬ b 3 ≡ b 6 [ZMOD 3] := by
      intro h
      have hND := (parity_family D a hC.ndcs b hb).1
      apply hND 3 h3E 6 h6E (by norm_num) (by rw [hh3, hh6]; norm_num) (b 3)
      refine ⟨?_, ?_⟩
      · rw [hh3]; exact Int.ModEq.refl _
      · rw [hh6]; exact h
    have ctx := mk (-(b 3 + b 6)) (by
      intro d hd hd3 hc
      rcases half_eq_three hd3 with rfl | rfl <;> unfold Int.ModEq at hc hne <;> omega)
    exact Or.inr ⟨_, ctx, ctx.case1 h6⟩
  · -- `3` single: two available slices
    have hav : ∀ k : ℤ, ¬ k ≡ 0 [ZMOD 3] →
        ∀ d ∈ D.erase 2, half d = 3 → ¬ b d ≡ b 3 + k [ZMOD 3] := by
      intro k hk d hd hd3 hc
      rcases half_eq_three hd3 with rfl | rfl
      · unfold Int.ModEq at hc hk; omega
      · exact h6 (mem_erase.1 hd).2
    have ctx₁ := mk (b 3 + 1) (hav 1 (by decide))
    have ctx₂ := mk (b 3 + 2) (hav 2 (by decide))
    have hvv : ¬ b 3 + 1 ≡ b 3 + 2 [ZMOD 3] := by unfold Int.ModEq; omega
    by_cases hAs : ∃ d ∈ D.erase 2, InA D d ∧ IsSing (half d)
    · obtain ⟨d₀, hd₀, hA₀, p, hs₀⟩ := hAs
      -- the singleton prime of `A` is at least `5`
      have hd₀s : d₀ ∈ slice D b (b 3 + 1) := mem_slice_of_A hd₀ hA₀
      have hp5 : 5 ≤ p := ctx₁.sing_ge5 hd₀s (by rw [proj_of_not3 hA₀.1]; exact hs₀)
      by_cases hp : p = 5
      · subst hp
        exact Or.inl (case35 hP h6 hd₀ hA₀ hs₀)
      · have hp7 : 7 ≤ p := by
          have := hs₀.1
          rcases prime_cases this hp5 with h | h | h | h | h <;> omega
        exact Or.inr (case3 ctx₁ ctx₂ hvv h6 hd₀ hA₀ hs₀ hp7)
    · push Not at hAs
      exact Or.inr (case2 ctx₁ ctx₂ hvv h6 hAs)

/-! ## Theorem 4 from the per-case bounds -/

/-- Dispatch of a slice case to the certificate keys. -/
theorem CaseBounds.slice (H : CaseBounds) (ctx : SliceCtx D a b v) (hc : SliceCase D b v) :
    False := by
  rcases hc with ⟨kA, kB, kC, h⟩ | h | h | h | ⟨p, r, h⟩ | ⟨p, sA, sB, sC, h⟩ | h
  · exact H.lists _ _ _ _ _ _ _ ctx h
  · exact H.k5t _ _ _ _ ctx h
  · by_cases hs : Saturated D b v 5 3
    · exact H.k5f_sat _ _ _ _ ctx h hs
    · exact H.k5f _ _ _ _ ctx h hs
  · by_cases hs : Saturated D b v 7 4
    · exact H.k7f_sat _ _ _ _ ctx h hs
    · exact H.k7f _ _ _ _ ctx h hs
  · have h' := h
    obtain ⟨-, hp, hr, hpr, hp7, hr5, -⟩ := h'
    rcases prime_cases hp (by omega) with rfl | rfl | rfl | rfl | hp17 <;>
      rcases prime_cases hr hr5 with rfl | rfl | rfl | rfl | hr17 <;>
      first
      | omega
      | exact H.k57 _ _ _ _ ctx h
      | exact H.k511 _ _ _ _ ctx h
      | exact H.k5g _ _ _ _ ctx h
      | exact H.k7g _ _ _ _ _ _ ctx (by omega) h
      | exact H.kgg _ _ _ _ _ _ ctx (by omega) (by omega) h
      | exact H.k5big _ _ _ _ _ ctx hp17 h
      | exact H.k7big _ _ _ _ _ _ ctx (by omega) h
      | exact H.k11big _ _ _ _ _ _ ctx (by omega) h
      | exact H.kbigbig _ _ _ _ _ _ ctx hp17 hr17 h
  · have hp := h.1
    have h11 := h.2.1
    rcases prime_cases hp (by omega) with rfl | rfl | rfl | rfl | hp17
    · omega
    · omega
    · exact H.star_small _ _ _ _ _ _ _ _ ctx (Or.inl rfl) h
    · exact H.star_small _ _ _ _ _ _ _ _ ctx (Or.inr rfl) h
    · exact H.star_large _ _ _ _ _ _ _ _ ctx hp17 h
  · exact H.mixed7 _ _ _ _ ctx h

/-- Dispatch of a Section 3.2 case to the certificate keys. -/
theorem CaseBounds.c35 (H : CaseBounds) (hP : ParityCtx D a b) (hc : C35Case D b) : False := by
  rcases hc with h | h | h
  · obtain h' | h' | h' | h' | h' : 6 ≤ (alone D 15).card ∨ (alone D 15).card = 5 ∨
        (alone D 15).card = 4 ∨ (alone D 15).card = 3 ∨ (alone D 15).card ≤ 2 := by omega
    · exact H.k35a0 _ _ _ hP h h'
    · exact H.k35a1 _ _ _ hP h h'
    · exact H.k35a2 _ _ _ hP h h'
    · exact H.k35a3 _ _ _ hP h h'
    · exact H.k35a4 _ _ _ hP h h'
  · obtain ⟨w, u, hS, ⟨k3, kF, kS, hl⟩ | ⟨p, hc⟩⟩ := split35b hP h
    · exact H.k35b_lists _ _ _ _ _ _ _ _ hS h hl
    · have hp := hc.1
      rcases prime_cases hp (by have := hc.2.1; omega) with rfl | rfl | rfl | rfl | hp17
      · have := hc.2.1; omega
      · exact H.k7n _ _ _ _ _ hS h hc
      · exact H.k35b_star_small _ _ _ _ _ _ hS h (Or.inl rfl) hc
      · exact H.k35b_star_small _ _ _ _ _ _ hS h (Or.inr rfl) hc
      · exact H.k35b_star_large _ _ _ _ _ _ hS h hp17 hc
  · obtain h' | h' | h' : (alone D 5).card = 0 ∨ (alone D 5).card = 1 ∨
        2 ≤ (alone D 5).card := by omega
    · exact H.k35c0 _ _ _ hP h h'
    · exact H.k35c1 _ _ _ hP h h'
    · exact H.k35c2 _ _ _ hP h h'

/-- **Theorem 4 from the per-case bounds.** If every case of the routing is contradictory
(`CaseBounds`), then no NDCS has `v_p(lcm D) ≤ 1` at `p = 2, 3, 5, 7, 11, 13`. -/
theorem sixPrimeTheorem_of_caseBounds (H : CaseBounds) : SixPrimeTheorem := by
  intro D a hsq hN
  obtain ⟨D', a', hC⟩ := normalize D a hsq hN
  obtain ⟨b, hP, h35 | ⟨v, ctx, hcase⟩⟩ := routing D' a' hC
  · exact H.c35 hP h35
  · exact H.slice ctx hcase

/-- **Corollary 2 from the per-case bounds**: no NDCS with square-free moduli. -/
theorem no_squarefree_NDCS_of_caseBounds (H : CaseBounds) (D : Finset ℕ) (a : ℕ → ℤ)
    (hsq : ∀ d ∈ D, Squarefree d) : ¬ IsNDCS D a :=
  no_squarefree_NDCS (sixPrimeTheorem_of_caseBounds H) D a hsq

end Assembly
end NDCS
