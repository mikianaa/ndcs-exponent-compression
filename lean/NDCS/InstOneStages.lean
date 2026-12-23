/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 5 / Section 8: the stage list of a grid case

The grid certificates (`GridChain.total_bound_<key>`) run over the stages
`stagePrimes ++ (stagesN ++ (stagesJ ++ l₃))`: the primes `p_3, …, p_2500`, the kernel stages
`p_2501, …, p_200000`, the primes of `(p_200000, 2^25)` and a strictly increasing list `l₃` of primes
beyond `2^25`, from the paper index `3`, skipping the ordinary positions of the case (`skip`).
`GridBridge.grid_cap_bridge` takes the stages of a slice to be the non-skipped primes of this list
(`GridCase.stagesOf`). This file proves the facts on this list that the instantiation needs
(paper, Section 4: "Expose the other primes `q` in increasing order. Retain the original index `k`").

* `qsOf l₃`: the list `stagePrimes ++ (stagesN ++ (stagesJ ++ l₃))`.
* `qsOf_sorted`, `qsOf_prime`, `qsOf_ge`: it is strictly increasing and consists of primes `≥ 5`
  (if `l₃` consists of primes beyond `2^25` and is strictly increasing).
* `mem_qsOf`: every prime `5 ≤ r < 2^25` belongs to it.
* `l3Of E`: the primes of `(2^25, 2^25 + E]`; with it every prime `5 ≤ r ≤ E` is a stage
  (`mem_qsOf_l3Of`).
* `stagesOf_fst`: the primes of `stagesOf skip T qs k` are the members of `qs` not in `skip`, in
  order; hence (`sq_inj`, `sq_mem`, `exists_sq`) the stage prime `sq st i` of a strictly increasing
  `qs` is injective in `i < length`, lies in `qs` outside `skip`, and every such member of `qs` is a
  stage prime.
-/
import NDCS.GridCaseCert
import NDCS.GridRunPrimes
import NDCS.ContRunPrimes
import Mathlib.Data.Nat.Prime.Nth

namespace NDCS

namespace InstOne

open Finset GridCase

/-! ## The stages of `stagesOf` -/

theorem stagesOf_fst (skip T : List ℕ) : ∀ (qs : List ℕ) (k : ℕ),
    (stagesOf skip T qs k).map Prod.fst = qs.filter (fun q => decide (q ∉ skip))
  | [], _ => rfl
  | q :: qs, k => by
    simp only [stagesOf]
    by_cases h : q ∈ skip
    · rw [if_pos h, List.filter_cons_of_neg (by simp [h])]
      exact stagesOf_fst skip T qs (k + 1)
    · rw [if_neg h, List.filter_cons_of_pos (by simp [h]), List.map_cons,
        stagesOf_fst skip T qs (k + 1)]

theorem sq_eq_getElem (st : List (ℕ × ℕ × ℕ)) (i : ℕ) (hi : i < st.length) :
    GridCase.sq st i = (st.map Prod.fst)[i]'(by simpa using hi) := by
  unfold GridCase.sq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_map]

/-- The stage primes lie in `qs` and outside `skip`. -/
theorem sq_mem (skip T qs : List ℕ) (k i : ℕ) (hi : i < (stagesOf skip T qs k).length) :
    GridCase.sq (stagesOf skip T qs k) i ∈ qs ∧ GridCase.sq (stagesOf skip T qs k) i ∉ skip := by
  have h := List.getElem_mem (l := (stagesOf skip T qs k).map Prod.fst) (by simpa using hi)
  rw [← sq_eq_getElem _ _ hi] at h
  rw [stagesOf_fst, List.mem_filter] at h
  simpa using h

/-- Every member of `qs` outside `skip` is a stage prime. -/
theorem exists_sq (skip T qs : List ℕ) (k r : ℕ) (hr : r ∈ qs) (hs : r ∉ skip) :
    ∃ i < (stagesOf skip T qs k).length, GridCase.sq (stagesOf skip T qs k) i = r := by
  have hm : r ∈ (stagesOf skip T qs k).map Prod.fst := by
    rw [stagesOf_fst, List.mem_filter]; exact ⟨hr, by simpa using hs⟩
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  have hi' : i < (stagesOf skip T qs k).length := by simpa using hi
  exact ⟨i, hi', by rw [sq_eq_getElem _ _ hi']; exact he⟩

/-- For a list without repetitions, the stage primes are distinct. -/
theorem sq_inj (skip T qs : List ℕ) (k : ℕ) (hqs : qs.Nodup) (i j : ℕ)
    (hi : i < (stagesOf skip T qs k).length) (hj : j < (stagesOf skip T qs k).length)
    (h : GridCase.sq (stagesOf skip T qs k) i = GridCase.sq (stagesOf skip T qs k) j) : i = j := by
  have hnd : ((stagesOf skip T qs k).map Prod.fst).Nodup := by
    rw [stagesOf_fst]; exact hqs.filter _
  rw [sq_eq_getElem _ _ hi, sq_eq_getElem _ _ hj] at h
  have := (List.Nodup.getElem_inj_iff hnd).1 h
  exact this

/-! ## The list of the certificate -/

/-- The stages of the grid certificates: `p_3, …, p_2500`, `p_2501, …, p_200000`, the primes of
`(p_200000, 2^25)`, then `l₃`. -/
noncomputable def qsOf (l₃ : List ℕ) : List ℕ :=
  GridRun.stagePrimes ++ (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃))

theorem primes2500_eq : Sieve.primes2500 = 2 :: 3 :: GridRun.stagePrimes := by
  have hl : 2 < Sieve.primes2500.length := by rw [Sieve.primes2500_length]; norm_num
  have e0 := List.cons_getElem_drop_succ (l := Sieve.primes2500) (n := 0) (h := by omega)
  have e1 := List.cons_getElem_drop_succ (l := Sieve.primes2500) (n := 1) (h := by omega)
  have h0 := Sieve.primes2500_eq_nth 0 (by norm_num)
  have h1 := Sieve.primes2500_eq_nth 1 (by norm_num)
  rw [Nat.nth_prime_zero_eq_two] at h0
  rw [Nat.nth_prime_one_eq_three] at h1
  rw [h0] at e0
  rw [h1] at e1
  simp only [List.drop_zero, zero_add] at e0
  rw [← e0, ← e1, GridRun.stagePrimes]

theorem mem_stagePrimes {x : ℕ} : x ∈ GridRun.stagePrimes ↔ x.Prime ∧ 5 ≤ x ∧ x < 22308 := by
  have hs := Sieve.primes2500_sorted
  rw [primes2500_eq] at hs
  have hs3 := (List.pairwise_cons.1 (List.pairwise_cons.1 hs).2).1
  have hs2 := (List.pairwise_cons.1 hs).1
  constructor
  · intro hx
    have hm : x ∈ Sieve.primes2500 := by rw [primes2500_eq]; simp [hx]
    obtain ⟨hp, hlt⟩ := Sieve.mem_primes2500.1 hm
    have h3 := hs3 x hx
    have h4 : x ≠ 4 := by
      rintro rfl
      exact absurd hp (by decide)
    exact ⟨hp, by omega, hlt⟩
  · rintro ⟨hp, h5, hlt⟩
    have hm := Sieve.mem_primes2500.2 ⟨hp, hlt⟩
    rw [primes2500_eq] at hm
    simp only [List.mem_cons] at hm
    rcases hm with h | h | h
    · omega
    · omega
    · exact h

theorem stagePrimes_sorted : GridRun.stagePrimes.Pairwise (· < ·) := by
  have hs := Sieve.primes2500_sorted
  rw [primes2500_eq] at hs
  exact (List.pairwise_cons.1 (List.pairwise_cons.1 hs).2).2

theorem mem_stagesN {x : ℕ} : x ∈ ContRun.stagesN ↔ x.Prime ∧ 22308 ≤ x ∧ x < 2750160 := by
  rw [← ContRun.l1_eq_nth, ContRun.mem_l1]; tauto

theorem stagesN_sorted : ContRun.stagesN.Pairwise (· < ·) := by
  rw [← ContRun.l1_eq_nth]; exact ContRun.l1_sorted

theorem mem_stagesJ {x : ℕ} : x ∈ ContRun.stagesJ ↔ x.Prime ∧ 2750160 ≤ x ∧ x < 2 ^ 25 := by
  unfold ContRun.stagesJ
  rw [List.mem_filter, List.mem_range'_1]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by simpa using h3, h1, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h2, by omega⟩, by simpa using h1⟩

/-- The hypotheses on `l₃` of `GridChain.total_bound_<key>`. -/
def L3OK (l₃ : List ℕ) : Prop := l₃.Pairwise (· < ·) ∧ ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q

theorem qsOf_sorted {l₃ : List ℕ} (h : L3OK l₃) : (qsOf l₃).Pairwise (· < ·) := by
  unfold qsOf
  rw [List.pairwise_append, List.pairwise_append, List.pairwise_append]
  refine ⟨stagePrimes_sorted, ⟨stagesN_sorted, ⟨ContRun.stagesJ_sorted, h.1, ?_⟩, ?_⟩, ?_⟩
  · intro a ha c hc
    have := (mem_stagesJ.1 ha).2.2
    have := (h.2 c hc).2
    omega
  · intro a ha c hc
    have := (mem_stagesN.1 ha).2.2
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · have := (mem_stagesJ.1 hc).2.1; omega
    · have := (h.2 c hc).2; omega
  · intro a ha c hc
    have := (mem_stagePrimes.1 ha).2.2
    rw [List.mem_append, List.mem_append] at hc
    rcases hc with hc | hc | hc
    · have := (mem_stagesN.1 hc).2.1; omega
    · have := (mem_stagesJ.1 hc).2.1; omega
    · have := (h.2 c hc).2; omega

theorem mem_qsOf_iff {l₃ : List ℕ} {x : ℕ} :
    x ∈ qsOf l₃ ↔ x ∈ GridRun.stagePrimes ∨ x ∈ ContRun.stagesN ∨ x ∈ ContRun.stagesJ ∨ x ∈ l₃ := by
  unfold qsOf; simp only [List.mem_append]

theorem qsOf_prime {l₃ : List ℕ} (h : L3OK l₃) : ∀ x ∈ qsOf l₃, x.Prime ∧ 5 ≤ x := by
  intro x hx
  rcases mem_qsOf_iff.1 hx with hx | hx | hx | hx
  · exact ⟨(mem_stagePrimes.1 hx).1, (mem_stagePrimes.1 hx).2.1⟩
  · exact ⟨(mem_stagesN.1 hx).1, by have := (mem_stagesN.1 hx).2.1; omega⟩
  · exact ⟨(mem_stagesJ.1 hx).1, by have := (mem_stagesJ.1 hx).2.1; omega⟩
  · exact ⟨(h.2 x hx).1, by have := (h.2 x hx).2; omega⟩

/-- Every prime `5 ≤ r < 2^25` is a member. -/
theorem mem_qsOf (l₃ : List ℕ) {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) (h25 : r < 2 ^ 25) :
    r ∈ qsOf l₃ := by
  rw [mem_qsOf_iff]
  by_cases h1 : r < 22308
  · exact Or.inl (mem_stagePrimes.2 ⟨hr, h5, h1⟩)
  by_cases h2 : r < 2750160
  · exact Or.inr (Or.inl (mem_stagesN.2 ⟨hr, by omega, h2⟩))
  · exact Or.inr (Or.inr (Or.inl (mem_stagesJ.2 ⟨hr, by omega, h25⟩)))

/-- The primes of `(2^25, 2^25 + E]`. -/
def l3Of (E : ℕ) : List ℕ := (List.range' (2 ^ 25 + 1) E).filter Nat.Prime

theorem l3Of_ok (E : ℕ) : L3OK (l3Of E) := by
  refine ⟨?_, ?_⟩
  · unfold l3Of
    refine List.Pairwise.filter _ ?_
    simpa using List.pairwise_lt_range' (s := 2 ^ 25 + 1) (n := E) (step := 1)
  · intro q hq
    unfold l3Of at hq
    rw [List.mem_filter, List.mem_range'_1] at hq
    exact ⟨by simpa using hq.2, by omega⟩

theorem two_pow_25_not_prime : ¬ (2 ^ 25 : ℕ).Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 (dvd_pow_self 2 (by norm_num)) with h | h <;> norm_num at h

/-- With `l₃ = l3Of E`, every prime `5 ≤ r ≤ E` is a stage. -/
theorem mem_qsOf_l3Of (E : ℕ) {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) (hE : r ≤ E) :
    r ∈ qsOf (l3Of E) := by
  by_cases h25 : r < 2 ^ 25
  · exact mem_qsOf _ hr h5 h25
  · have hne : r ≠ 2 ^ 25 := fun h => two_pow_25_not_prime (h ▸ hr)
    rw [mem_qsOf_iff]
    refine Or.inr (Or.inr (Or.inr ?_))
    unfold l3Of
    rw [List.mem_filter, List.mem_range'_1]
    exact ⟨⟨by omega, by omega⟩, by simpa using hr⟩

end InstOne

end NDCS
