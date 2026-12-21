/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 8, running the continuation: the primes `p_{2501}, …, p_{200000}` and those up to `2^25`

This file certifies the lists of stages over which the continuation of Section 8 is run.

* `len1_chunk*` (one kernel check per sieve segment, about one second each): the segments `seg1 i`
  of `NDCS/ContRunDefs.lean` hold `len1s[i]` primes; in total `l1.length = 197500`.
* `l1_eq_nth`: **the kernel stages are the primes `p_{2501}, …, p_{200000}`**, i.e.
  `l1 = [Nat.nth Nat.Prime 2500, …, Nat.nth Nat.Prime 199999]` (`Nat.nth Nat.Prime k` is
  `PS[k + 1]` of `verification/experiments/verify_general.py`). It combines `Sieve.primes2500`
  (the primes up to `22307 = p_{2500}`) with `mem_l1` and `Sieve.getElem_eq_nth_prime`.
* `nth_prime_199999`: `p_{200000} = Nat.nth Nat.Prime 199999 = 2750159` (the `assert` in `primes()`
  of the Python code, and `p_J` of the paper).
* `stagesJ`: the primes of `(p_J, 2^25]` in increasing order, written with `List.filter`; `l2_eq`:
  the concatenated sieve segments `l2` are exactly this list.

## How this is used downstream

`NDCS/ContRun.lean` states the continuation bound over the true stages
`stagesN ++ (stagesJ ++ l₃)` with `stagesN = [p_{N+1}, …, p_J]`; `l1_eq_nth` and `l2_eq` transport the
kernel runs over `l1`, `l2` to these lists.
-/
import NDCS.ContRunData
import Mathlib.Tactic.IntervalCases

namespace NDCS

namespace ContRun

set_option Elab.async false

/-! ## Lengths of the segments (kernel checks) -/

/-- Checked by the kernel. -/
theorem len1_chunk0 : (seg1 0).length = len1s.getD 0 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk1 : (seg1 1).length = len1s.getD 1 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk2 : (seg1 2).length = len1s.getD 2 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk3 : (seg1 3).length = len1s.getD 3 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk4 : (seg1 4).length = len1s.getD 4 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk5 : (seg1 5).length = len1s.getD 5 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk6 : (seg1 6).length = len1s.getD 6 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk7 : (seg1 7).length = len1s.getD 7 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk8 : (seg1 8).length = len1s.getD 8 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk9 : (seg1 9).length = len1s.getD 9 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk10 : (seg1 10).length = len1s.getD 10 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk11 : (seg1 11).length = len1s.getD 11 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk12 : (seg1 12).length = len1s.getD 12 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk13 : (seg1 13).length = len1s.getD 13 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk14 : (seg1 14).length = len1s.getD 14 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk15 : (seg1 15).length = len1s.getD 15 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk16 : (seg1 16).length = len1s.getD 16 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk17 : (seg1 17).length = len1s.getD 17 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk18 : (seg1 18).length = len1s.getD 18 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk19 : (seg1 19).length = len1s.getD 19 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk20 : (seg1 20).length = len1s.getD 20 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk21 : (seg1 21).length = len1s.getD 21 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk22 : (seg1 22).length = len1s.getD 22 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk23 : (seg1 23).length = len1s.getD 23 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk24 : (seg1 24).length = len1s.getD 24 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk25 : (seg1 25).length = len1s.getD 25 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk26 : (seg1 26).length = len1s.getD 26 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk27 : (seg1 27).length = len1s.getD 27 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk28 : (seg1 28).length = len1s.getD 28 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk29 : (seg1 29).length = len1s.getD 29 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk30 : (seg1 30).length = len1s.getD 30 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk31 : (seg1 31).length = len1s.getD 31 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk32 : (seg1 32).length = len1s.getD 32 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk33 : (seg1 33).length = len1s.getD 33 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk34 : (seg1 34).length = len1s.getD 34 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk35 : (seg1 35).length = len1s.getD 35 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk36 : (seg1 36).length = len1s.getD 36 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk37 : (seg1 37).length = len1s.getD 37 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk38 : (seg1 38).length = len1s.getD 38 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk39 : (seg1 39).length = len1s.getD 39 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk40 : (seg1 40).length = len1s.getD 40 0 := by decide +kernel

/-- Checked by the kernel. -/
theorem len1_chunk41 : (seg1 41).length = len1s.getD 41 0 := by decide +kernel

theorem len1_chunks (i : ℕ) (hi : i < 42) : (seg1 i).length = len1s.getD i 0 := by
  interval_cases i
  exacts [len1_chunk0, len1_chunk1, len1_chunk2, len1_chunk3, len1_chunk4, len1_chunk5, len1_chunk6, len1_chunk7, len1_chunk8, len1_chunk9, len1_chunk10, len1_chunk11, len1_chunk12, len1_chunk13, len1_chunk14, len1_chunk15, len1_chunk16, len1_chunk17, len1_chunk18, len1_chunk19, len1_chunk20, len1_chunk21, len1_chunk22, len1_chunk23, len1_chunk24, len1_chunk25, len1_chunk26, len1_chunk27, len1_chunk28, len1_chunk29, len1_chunk30, len1_chunk31, len1_chunk32, len1_chunk33, len1_chunk34, len1_chunk35, len1_chunk36, len1_chunk37, len1_chunk38, len1_chunk39, len1_chunk40, len1_chunk41]

/-- The kernel stages number `J - N = 197500`. -/
theorem l1_length : l1.length = 197500 := by
  unfold l1
  rw [List.length_flatMap]
  have : (List.range' 0 42).map (fun i => (seg1 i).length)
      = (List.range' 0 42).map (fun i => len1s.getD i 0) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range'] at hi
    exact len1_chunks i (by omega)
  rw [this]
  decide

/-- `p_J = 2750159` lies in the last segment (checked by the kernel). -/
theorem pJ_mem_seg1 : 2750159 ∈ seg1 41 := by decide +kernel

theorem pJ_mem_l1 : 2750159 ∈ l1 := by
  unfold l1
  rw [List.mem_flatMap]
  exact ⟨41, by simp, pJ_mem_seg1⟩

/-! ## The kernel stages are `p_{2501}, …, p_{200000}` -/

/-- The primes below `2750160`, in increasing order. -/
theorem all_mem {x : ℕ} : x ∈ Sieve.primes2500 ++ l1 ↔ x.Prime ∧ x < 2750160 := by
  rw [List.mem_append, Sieve.mem_primes2500, mem_l1]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, by omega⟩
    · exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩
    by_cases h : x < 22308
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨by omega, h2, h1⟩

theorem all_sorted : (Sieve.primes2500 ++ l1).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨Sieve.primes2500_sorted, l1_sorted, ?_⟩
  intro a ha b hb
  have := (Sieve.mem_primes2500.mp ha).2
  have := (mem_l1.mp hb).1
  omega

theorem all_length : (Sieve.primes2500 ++ l1).length = 200000 := by
  rw [List.length_append, Sieve.primes2500_length, l1_length]

theorem getElem_l1 (i : ℕ) (hi : i < l1.length) : l1[i] = Nat.nth Nat.Prime (2500 + i) := by
  have h := Sieve.getElem_eq_nth_prime all_sorted (fun _ => all_mem) (2500 + i)
    (by rw [all_length]; rw [l1_length] at hi; omega)
  rw [List.getElem_append_right (by rw [Sieve.primes2500_length]; omega)] at h
  simpa [Sieve.primes2500_length] using h

/-- The kernel stages of Section 8, `[p_{N+1}, …, p_J]` with `N = 2500`, `J = 200000`
(`p_k = Nat.nth Nat.Prime (k - 1)`). -/
noncomputable def stagesN : List ℕ := (List.range 197500).map (fun i => Nat.nth Nat.Prime (2500 + i))

/-- **The concatenated sieve segments `l1` are the primes `p_{2501}, …, p_{200000}`.** -/
theorem l1_eq_nth : l1 = stagesN := by
  apply List.ext_getElem
  · simp [stagesN, l1_length]
  · intro i h1 h2
    rw [getElem_l1 i h1]
    simp [stagesN]

/-- The last entry of a strictly increasing list below `B + 1` that contains `B` is `B`. -/
theorem last_eq_of_sorted {B : ℕ} : ∀ (L : List ℕ) (n : ℕ) (hn : n < L.length), n + 1 = L.length →
    L.Pairwise (· < ·) → (∀ x ∈ L, x < B + 1) → B ∈ L → L[n] = B := by
  intro L n hn hlen hs hb hm
  have hup := hb _ (List.getElem_mem hn)
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hm
  rcases Nat.lt_or_ge j n with hlt | hge
  · have := List.pairwise_iff_getElem.mp hs j n hj hn hlt
    omega
  · have : j = n := by omega
    subst this
    omega

/-- **`p_{200000} = 2750159`.** -/
theorem nth_prime_199999 : Nat.nth Nat.Prime 199999 = 2750159 := by
  have hl : 197499 < l1.length := by rw [l1_length]; norm_num
  have h := getElem_l1 197499 hl
  have hlen : 197499 + 1 = l1.length := by rw [l1_length]
  have hb : ∀ x ∈ l1, x < 2750159 + 1 := fun x hx => (mem_l1.mp hx).2.1
  have hlast := last_eq_of_sorted l1 197499 hl hlen l1_sorted hb pJ_mem_l1
  rw [show 2500 + 197499 = 199999 from rfl] at h
  exact h.symm.trans hlast

/-! ## The stages between `p_J` and `2^25` -/

/-- Two strictly increasing lists with the same members are equal. -/
theorem eq_of_sorted_mem_iff : ∀ (a b : List ℕ), a.Pairwise (· < ·) → b.Pairwise (· < ·) →
    (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).mpr (by simp)) (by simp)
  | x :: _, [], _, _, h => absurd ((h x).mp (by simp)) (by simp)
  | x :: a, y :: b, ha, hb, h => by
    rw [List.pairwise_cons] at ha hb
    have hxy : x = y := by
      have hx := (h x).mp (by simp)
      have hy := (h y).mpr (by simp)
      rw [List.mem_cons] at hx hy
      rcases hx with hx | hx
      · exact hx
      rcases hy with hy | hy
      · exact hy.symm
      have := hb.1 x hx
      have := ha.1 y hy
      omega
    subst hxy
    rw [eq_of_sorted_mem_iff a b ha.2 hb.2 ?_]
    intro z
    constructor
    · intro hz
      have h1 := ha.1 z hz
      have := (h z).mp (by simp [hz])
      rw [List.mem_cons] at this
      rcases this with h2 | h2
      · omega
      · exact h2
    · intro hz
      have h1 := hb.1 z hz
      have := (h z).mpr (by simp [hz])
      rw [List.mem_cons] at this
      rcases this with h2 | h2
      · omega
      · exact h2

/-- The true stages between `p_J = 2750159` and `2^25` (`2^25` itself is not prime): the primes
`p_{J+1}, p_{J+2}, …` up to `2^25`, in increasing order. -/
def stagesJ : List ℕ := (List.range' 2750160 (2 ^ 25 - 2750160)).filter Nat.Prime

theorem stagesJ_sorted : stagesJ.Pairwise (· < ·) := by
  unfold stagesJ
  refine List.Pairwise.filter _ ?_
  simpa using List.pairwise_lt_range' (s := 2750160) (n := 2 ^ 25 - 2750160) (step := 1)

/-- **The concatenated sieve segments `l2` are exactly the stages between `p_J` and `2^25`.** -/
theorem l2_eq : l2 = stagesJ := by
  apply eq_of_sorted_mem_iff _ _ l2_sorted stagesJ_sorted
  intro x
  rw [mem_l2]
  unfold stagesJ
  rw [List.mem_filter, List.mem_range']
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨x - 2750160, ?_, ?_⟩, decide_eq_true h3⟩
    · have : (2 : ℕ) ^ 25 = 33554432 := by norm_num
      omega
    · omega
  · rintro ⟨⟨i, hi, rfl⟩, h3⟩
    have : (2 : ℕ) ^ 25 = 33554432 := by norm_num
    refine ⟨by omega, by omega, of_decide_eq_true h3⟩

end ContRun

end NDCS
