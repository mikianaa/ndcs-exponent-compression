/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 8: the stage list of the grid certificates, as a list of primes

The grid certificates (`GridRun<key>`, `GridChain.totalCost`) run over the stage list
`allStages l₃ = stagePrimes ++ (stagesN ++ (stagesJ ++ l₃))`: the primes `p_3 = 5, …, p_2500`, then
`p_2501, …, p_200000`, then the primes in `(p_200000, 2^25)`, then an arbitrary strictly increasing
list `l₃` of primes beyond `2^25` (Section 8: "continuation past the finite optimization"). A grid
case omits the primes of `skip` ("Omit" in the tables of Section 5); its stages are the members of
`allStages l₃` not in `skip`, in increasing order (`GridCaseCert.stagesOf`).

This file proves what the instantiation of the grid hypotheses needs about this list:

* `allStages_sorted`, `allStages_prime`, `allStages_ge`: strictly increasing, primes, all `≥ 5`;
* `mem_allStages`: every prime `5 ≤ p < 2^25` is a member, and so is every member of `l₃`;
* `stagesOf_fst`: the primes of `stagesOf skip T qs k` are `qs` without `skip`, in order; hence
  (`sq_mem`, `sq_inj`, `exists_sq`) the stage prime `sq st k` of stage `k < K` is a member of `qs`
  not in `skip`, distinct stages have distinct primes, and every member of `qs` not in `skip` is the
  prime of some stage `k < K`.
-/
import NDCS.GridCaseCert
import NDCS.GridRunPrimes
import NDCS.ContRunPrimes
import Mathlib.Data.Nat.Prime.Nth

namespace NDCS

namespace InstTwo

open Finset GridCert GridRun ContRun

/-- The stage list of the grid certificates with the primes `l₃` beyond `2^25`. -/
noncomputable def allStages (l₃ : List ℕ) : List ℕ := stagePrimes ++ (stagesN ++ (stagesJ ++ l₃))

theorem stagePrimes_append_stagesN : stagePrimes ++ stagesN = (Sieve.primes2500 ++ l1).drop 2 := by
  rw [← l1_eq_nth, stagePrimes, List.drop_append_of_le_length (by rw [Sieve.primes2500_length]; norm_num)]

theorem mem_stagesJ {x : ℕ} : x ∈ stagesJ ↔ x.Prime ∧ 2750160 ≤ x ∧ x < 2 ^ 25 := by
  unfold stagesJ
  rw [List.mem_filter, List.mem_range']
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hp⟩
    refine ⟨by simpa using hp, by omega, by omega⟩
  · rintro ⟨hp, h1, h2⟩
    exact ⟨⟨x - 2750160, by omega, by omega⟩, by simpa using hp⟩

/-- The first two entries of the list of primes are `2` and `3`. -/
theorem take_two : (Sieve.primes2500 ++ l1).take 2 = [2, 3] := by
  apply List.ext_getElem
  · rw [List.length_take, all_length]; rfl
  · intro i h1 h2
    simp only [List.length_cons, List.length_nil] at h2
    rw [List.getElem_take,
      Sieve.getElem_eq_nth_prime all_sorted (fun _ => all_mem) i (by rw [all_length]; omega)]
    interval_cases i
    · exact Nat.nth_prime_zero_eq_two
    · exact Nat.nth_prime_one_eq_three

theorem mem_first {x : ℕ} : x ∈ stagePrimes ++ stagesN ↔ x.Prime ∧ 5 ≤ x ∧ x < 2750160 := by
  rw [stagePrimes_append_stagesN]
  have hnd : (Sieve.primes2500 ++ l1).Nodup := all_sorted.nodup
  rw [← List.take_append_drop 2 (Sieve.primes2500 ++ l1), take_two] at hnd
  constructor
  · intro hx
    have hx' : x ∈ Sieve.primes2500 ++ l1 := List.mem_of_mem_drop hx
    obtain ⟨hp, hlt⟩ := all_mem.1 hx'
    refine ⟨hp, ?_, hlt⟩
    have hdisj := List.disjoint_of_nodup_append hnd
    have h2 : x ≠ 2 := fun h => hdisj (by simp [h]) hx
    have h3 : x ≠ 3 := fun h => hdisj (by simp [h]) hx
    have h0 := hp.two_le
    by_contra h5
    have h4 : x = 4 := by omega
    subst h4
    exact Nat.not_prime_mul (by norm_num : (2 : ℕ) ≠ 1) (by norm_num : (2 : ℕ) ≠ 1)
      (show Nat.Prime (2 * 2) from hp)
  · rintro ⟨hp, h5, hlt⟩
    have hx : x ∈ Sieve.primes2500 ++ l1 := all_mem.2 ⟨hp, hlt⟩
    rw [← List.take_append_drop 2 (Sieve.primes2500 ++ l1), List.mem_append, take_two] at hx
    rcases hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    · exact hx

theorem mem_allStages_iff (l₃ : List ℕ) {x : ℕ} :
    x ∈ allStages l₃ ↔ (x.Prime ∧ 5 ≤ x ∧ x < 2 ^ 25) ∨ x ∈ l₃ := by
  have e : x ∈ allStages l₃ ↔ x ∈ stagePrimes ++ stagesN ∨ x ∈ stagesJ ∨ x ∈ l₃ := by
    simp only [allStages, List.mem_append, or_assoc]
  rw [e, mem_first, mem_stagesJ]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h)
    · exact Or.inl ⟨h1, h2, by omega⟩
    · exact Or.inl ⟨h1, by omega, h3⟩
    · exact Or.inr h
  · rintro (⟨h1, h2, h3⟩ | h)
    · by_cases h : x < 2750160
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr (Or.inl ⟨h1, by omega, h3⟩)
    · exact Or.inr (Or.inr h)

/-- Every prime `5 ≤ p < 2^25` and every member of `l₃` is a stage. -/
theorem mem_allStages (l₃ : List ℕ) {p : ℕ} (h : (p.Prime ∧ 5 ≤ p ∧ p < 2 ^ 25) ∨ p ∈ l₃) :
    p ∈ allStages l₃ := (mem_allStages_iff l₃).2 h

theorem allStages_prime (l₃ : List ℕ) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) :
    ∀ q ∈ allStages l₃, q.Prime := by
  intro q hq
  rcases (mem_allStages_iff l₃).1 hq with h | h
  · exact h.1
  · exact (h₃p q h).1

theorem allStages_ge (l₃ : List ℕ) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) :
    ∀ q ∈ allStages l₃, 5 ≤ q := by
  intro q hq
  rcases (mem_allStages_iff l₃).1 hq with h | h
  · exact h.2.1
  · have := (h₃p q h).2; omega

theorem allStages_sorted (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·))
    (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) : (allStages l₃).Pairwise (· < ·) := by
  rw [show allStages l₃ = (stagePrimes ++ stagesN) ++ (stagesJ ++ l₃) by
    simp only [allStages, List.append_assoc]]
  have hJ : ∀ a ∈ stagesJ, a < 2 ^ 25 := fun a ha => (mem_stagesJ.1 ha).2.2
  have hJ' : ∀ a ∈ stagesJ, 2750160 ≤ a := fun a ha => (mem_stagesJ.1 ha).2.1
  have h3 : ∀ b ∈ l₃, 2 ^ 25 < b := fun b hb => (h₃p b hb).2
  have hF : ∀ a ∈ stagePrimes ++ stagesN, a < 2750160 := fun a ha => (mem_first.1 ha).2.2
  refine List.pairwise_append.2 ⟨?_, List.pairwise_append.2 ⟨stagesJ_sorted, h₃, ?_⟩, ?_⟩
  · rw [stagePrimes_append_stagesN]; exact all_sorted.drop
  · intro a ha b hb
    exact lt_trans (hJ a ha) (h3 b hb)
  · intro a ha b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact lt_of_lt_of_le (hF a ha) (hJ' b hb)
    · have h1 := hF a ha
      have h2 := h3 b hb
      have : (2750160 : ℕ) ≤ 2 ^ 25 := by norm_num
      omega

/-! ## The non-skipped stages -/

/-- The primes of the stages are the members of `qs` outside `skip`. -/
theorem stagesOf_fst (skip T : List ℕ) : ∀ (qs : List ℕ) (k : ℕ),
    (GridCase.stagesOf skip T qs k).map (·.1) = qs.filter (fun q => decide (q ∉ skip))
  | [], _ => rfl
  | q :: qs, k => by
    simp only [GridCase.stagesOf]
    by_cases hq : q ∈ skip
    · rw [if_pos hq, List.filter_cons_of_neg (by simpa using hq)]
      exact stagesOf_fst skip T qs (k + 1)
    · rw [if_neg hq, List.filter_cons_of_pos (by simpa using hq), List.map_cons]
      rw [stagesOf_fst skip T qs (k + 1)]

theorem stagesOf_length (skip T qs : List ℕ) (k : ℕ) :
    (GridCase.stagesOf skip T qs k).length = (qs.filter (fun q => decide (q ∉ skip))).length := by
  rw [← stagesOf_fst skip T qs k, List.length_map]

theorem sq_eq_getD (skip T qs : List ℕ) (k₀ : ℕ) {k : ℕ} (hk : k < (GridCase.stagesOf skip T qs k₀).length) :
    GridCase.sq (GridCase.stagesOf skip T qs k₀) k = (qs.filter (fun q => decide (q ∉ skip)))[k]'(by
      rw [← stagesOf_length skip T qs k₀]; exact hk) := by
  unfold GridCase.sq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have := congrArg (fun l => l[k]?) (stagesOf_fst skip T qs k₀)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some] at this
  rw [List.getElem?_eq_getElem (by rw [← stagesOf_length skip T qs k₀]; exact hk)] at this
  exact Option.some_injective _ this

/-- The prime of a stage is a member of `qs` outside `skip`. -/
theorem sq_mem (skip T qs : List ℕ) (k₀ : ℕ) {k : ℕ} (hk : k < (GridCase.stagesOf skip T qs k₀).length) :
    GridCase.sq (GridCase.stagesOf skip T qs k₀) k ∈ qs ∧ GridCase.sq (GridCase.stagesOf skip T qs k₀) k ∉ skip := by
  rw [sq_eq_getD skip T qs k₀ hk]
  have hk' : k < (qs.filter (fun q => decide (q ∉ skip))).length := by
    rw [← stagesOf_length skip T qs k₀]; exact hk
  have := List.getElem_mem hk'
  rw [List.mem_filter] at this
  exact ⟨this.1, by simpa using this.2⟩

/-- Distinct stages have distinct primes (for a strictly increasing `qs`). -/
theorem sq_inj (skip T qs : List ℕ) (k₀ : ℕ) (hs : qs.Pairwise (· < ·)) {j k : ℕ}
    (hj : j < (GridCase.stagesOf skip T qs k₀).length) (hk : k < (GridCase.stagesOf skip T qs k₀).length)
    (h : GridCase.sq (GridCase.stagesOf skip T qs k₀) j = GridCase.sq (GridCase.stagesOf skip T qs k₀) k) : j = k := by
  rw [sq_eq_getD skip T qs k₀ hj, sq_eq_getD skip T qs k₀ hk] at h
  have hnd : (qs.filter (fun q => decide (q ∉ skip))).Nodup := (hs.filter _).nodup
  exact (List.Nodup.getElem_inj_iff hnd).1 h

/-- Every member of `qs` outside `skip` is the prime of a stage. -/
theorem exists_sq (skip T qs : List ℕ) (k₀ : ℕ) {p : ℕ} (hp : p ∈ qs) (hps : p ∉ skip) :
    ∃ k < (GridCase.stagesOf skip T qs k₀).length, GridCase.sq (GridCase.stagesOf skip T qs k₀) k = p := by
  have hmem : p ∈ qs.filter (fun q => decide (q ∉ skip)) := List.mem_filter.2 ⟨hp, by simpa using hps⟩
  obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hmem
  have hk' : k < (GridCase.stagesOf skip T qs k₀).length := by rw [stagesOf_length]; exact hk
  exact ⟨k, hk', by rw [sq_eq_getD skip T qs k₀ hk']; exact hkp⟩

/-- The `t` of a stage is at most `P = stageP q`. -/
theorem stt_le (skip T qs : List ℕ) (k₀ : ℕ) {k : ℕ} (hk : k < (GridCase.stagesOf skip T qs k₀).length) :
    GridCase.stt (GridCase.stagesOf skip T qs k₀) k ≤ stageP (GridCase.sq (GridCase.stagesOf skip T qs k₀) k) := by
  unfold GridCase.stt GridCase.sq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact GridCase.stagesOf_t skip T qs k₀ _ (List.getElem_mem hk)

end InstTwo

end NDCS
