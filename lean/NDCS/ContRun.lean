/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 8: the continuation past `N`, run in the kernel

This file assembles the kernel run of the continuation of Section 8 ("Continuation past the finite
optimization") and the third-moment tail, and proves the bound that replaces `tail(s)` of
`verification/experiments/verify_general.py` in the grid certificates.

## The runs (all checked by `decide +kernel`, one sieve segment per declaration)

* `krun_l1`: `krun W l1 0 = T1 0`: `kernel()` over the stages `N < k ≤ J` (`N = 2500`,
  `J = 200000`), from the zero table, gives the table `T1 0` (`NDCS/ContRunData.lean`). Chained
  from `NDCS/ContRunK1.lean`, `ContRunK2`, `ContRunK3` (42 segments).
* `momRun_l1`: `momRun W l1 W = mu 42`: the scaled third moment `∏_{N<k≤J} E 8^{Y_{p_k}}` from the
  unit moment (`NDCS/ContRunMom.lean`).
* `tailRun_l2`: `tailRun W l2 (mu 42) 0 = ms 30`: the exact third-moment accumulation over all
  `1 863 689` primes of `(p_J, 2^25]` (`NDCS/ContRunTail1.lean`, `ContRunTail2`).
* `NDCS/ContRunPrimes.lean`: `l1 = stagesN = [p_{2501}, …, p_{200000}]`, `p_{200000} = 2750159`,
  `l2 = stagesJ` (the primes of `(p_J, 2^25]`).

## The constant

`Ctail = s + ⌈1349 m / 10^18⌉` with `(m, s) = ms 30`. It is the scaled (by `W = 10^42`) bound for
`mom(l1) · (K(l2) + mom(l2) · 1349/10^18) ≥ mom(l1) · K(l2 ++ l₃)`, i.e. the third-moment cost of all
stages beyond `p_J` per unit third moment at the stage `N` (`Ctail_sound`). Its value is
`Ctail = 4963936571456616601375664856237 ≈ 4.964 · 10^30` (`Ctail_eq`), i.e. `4.964 · 10^{-12}`
per unit moment at `N`. Of it, `s ≈ 2.080 · 10^30` is the exact accumulation on `(p_J, 2^25]`
(`m ≈ 2.138 · 10^45`, i.e. `mom(l1) mom(l2) ≈ 2137.65`, `mom(l2) ≈ 8.867`), and
`⌈1349 m/10^18⌉ ≈ 2.884 · 10^30` the analytic part beyond `2^25`. The paper's term
`h³ m3(J) / (1000 J²)`, with `m3(J) = m₀ · mu 42 / W` (`mu 42 / W ≈ 241.068`), corresponds to
`mu 42 / (1000 J²) ≈ 6.027 · 10^30`; the ratio is about `0.824`.

## The bound (`continuation_bound`)

For any truncation `T` of the laws, any strictly increasing list `l₃` of primes beyond `2^25` (the
remaining stages), any list `u` of scaled masses at the stage `N` (`u_j ≥ W v_j`, where `v_j` is the
probability that the exponent `J'` equals `j`, `j < length u`), any `M₀ ≥ ∑_j v_j 8^j` with
`m₀ ≥ W M₀`, and any `h ≥ 1`:

`W ∑_j v_j F_{stagesN ++ stagesJ ++ l₃}(h 2^j) ≤ contTail h u m₀`,

where `F` is the backward cost of `NDCS/Continuation.lean` (`cost`), so the left side is `W` times
the expected cost of all stages beyond `N` at the input `h 2^{J'}`, restricted to `J' < length u`,
and

`contTail h u m₀ = ⌈∑_j u_j · tailValue(T1 0, 24, h, j) / W⌉ + ⌈h³ m₀ Ctail / W⌉`.

This is `tail(s)[h]` of `verify_general.py`, `ceil(∑ z·tail_value(h, j, f), W) + ceil(h³ m3, 1000 J²)`,
with the paper's moment term replaced: there `m3 = m3(J) = m₀ ∏_{N<k≤J} mass3/W`; here
`h³ m₀ Ctail / W`, with the exact primes up to `2^25` and `NDCS.tail_beyond` past `2^25`.

## How this is used downstream

The grid certificates (`NDCS/GridCert.lean`) compute the masses `u` at the stage `N` and the moment
`m3` at `N` for each schedule; `continuation_bound` with `h ∈ {1, 2, 3, 4, 5, 6, 9}` then bounds the
term `after` of `grid` (the cost of all stages beyond `N`). The truncation of the masses at
`L = 45` is handled separately (`NDCS/CertStep.lean`).

## Comparison with the certificate

The table `T1 0` equals the table returned by `kernel()` of the Python code exactly (checked in
Python). Evaluating `contTail` (in Python, with `T1 0`, `Ctail` and the masses
`u` and moment `m3` at `N` of `tail(s)`) gives, for every schedule
`ns, 5f, 7f, ab, c, plain` and every `h ∈ {1, 2, 3, 4, 5, 6, 9}`, a value **below** the value
`tails[s][h]` of `verification/results/general17_certificate.json`; the gain is the moment part,
between `0.95 · 10^{-5}` (`ns`, `h = 1`) and `1.18 · 10^{-2}` (`plain`, `h = 9`) in units of `W`.
For instance, for `plain`: `h = 1`: `0.000631710…` (JSON `0.000647831…`), `h = 9`: `0.260641…`
(JSON `0.272393…`). So the certificate's tails remain valid upper bounds after the replacement.

## Kernel time

Measured (`lake env lean`, one declaration at a time, several processes in parallel on the
machine): `ContRunK1/K2/K3` about `7` minutes each (about `5 ms` per stage including the sieve),
`ContRunTail1/2` about `7` minutes each, `ContRunMom` under `2` minutes, `ContRunPrimes` about
`3` minutes, this file about `2` minutes. In total about `40` minutes of wall time.
-/
import NDCS.ContRunK1
import NDCS.ContRunK2
import NDCS.ContRunK3
import NDCS.ContRunMom
import NDCS.ContRunTail1
import NDCS.ContRunTail2
import NDCS.ContRunPrimes

namespace NDCS

namespace ContRun

open Finset Continuation CertStep

/-! ## The chained runs -/

/-- **`kernel()` over the stages `N < k ≤ J`.** -/
theorem krun_l1 : krun Wsc l1 (List.replicate (24 + 1) 0) = T1 0 := by
  have h := krun_chain Wsc seg1 T1 42 0 (fun i _ h2 => by
    rcases Nat.lt_or_ge i 14 with h | h
    · exact krun_chunks_0_14 i (by omega) h
    rcases Nat.lt_or_ge i 28 with h' | h'
    · exact krun_chunks_14_28 i h h'
    · exact krun_chunks_28_42 i h' (by omega))
  have e : T1 (0 + 42) = List.replicate (24 + 1) 0 := by decide
  rw [e] at h
  exact h

/-- **The third moment along the kernel stages**, from the unit moment `W`. -/
theorem momRun_l1 : momRun Wsc l1 Wsc = mu 42 := by
  have h := momRun_chain Wsc seg1 mu 42 0 (fun i h1 h2 => momRun_chunks i h1 h2)
  have e : mu 0 = Wsc := by decide
  rw [e] at h
  exact h

/-- **The third-moment tail over `(p_J, 2^25)`.** -/
theorem tailRun_l2 : tailRun Wsc l2 (mu 42) 0 = ms 30 := by
  have h := tailRun_chain Wsc seg2 ms 30 0 (fun i h1 h2 => by
    rcases Nat.lt_or_ge i 15 with h | h
    · exact tailRun_chunks_0_15 i h1 h
    · exact tailRun_chunks_15_30 i h h2)
  have e1 : (ms 0).1 = mu 42 := by decide
  have e2 : (ms 0).2 = 0 := by decide
  rw [e1, e2] at h
  exact h

theorem l1_stages3 : Stages3 l1 := fun q hq => by have := (mem_l1.mp hq).1; omega

theorem l2_stages3 : Stages3 l2 := fun q hq => by have := (mem_l2.mp hq).1; omega

/-! ## The tail constant -/

/-- The scaled tail constant per unit third moment at the stage `N`:
`s + ⌈1349 m / 10^18⌉` with `(m, s) = ms 30`. -/
def Ctail : ℕ := (ms 30).2 + cdiv ((ms 30).1 * 1349) (10 ^ 18)

theorem Ctail_eq : Ctail = 4963936571456616601375664856237 := by decide

/-- **Soundness of the tail constant**: for every strictly increasing list `l₃` of primes beyond
`2^25`, `W · mom(l1) · K(l2 ++ l₃) ≤ Ctail`. -/
theorem Ctail_sound (T : ℕ → ℕ) (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·))
    (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) :
    (Wsc : ℝ) * mom T l1 * Kc T (l2 ++ l₃) ≤ Ctail := by
  have hs3 : Stages l₃ := fun q hq => by have := (h₃p q hq).2; omega
  have hW : (0 : ℝ) < Wsc := by exact_mod_cast Wsc_pos
  have hm1 := mom_ge_one T l1 l1_stages3.stages
  have hm2 := mom_ge_one T l2 l2_stages3.stages
  have hK3 := Kc_beyond T l₃ h₃ h₃p
  have hK3n := Kc_nonneg T l₃ hs3
  have hmom := momRun_sound T Wsc_pos l1 l1_stages3 1 Wsc zero_le_one (by simp)
  rw [momRun_l1, one_mul] at hmom
  obtain ⟨hA, hB⟩ := tailRun_sound T Wsc_pos l2 l2_stages3 (mom T l1) (mu 42) 0
    (by linarith) hmom
  rw [tailRun_l2] at hA hB
  have hc := le_cdiv ((ms 30).1 * 1349) (10 ^ 18) (by positivity)
  rw [Kc_append]
  unfold Ctail
  push_cast at hc hB ⊢
  have h1 : (Wsc : ℝ) * mom T l1 * (mom T l2 * Kc T l₃)
      ≤ (Wsc : ℝ) * (mom T l1 * mom T l2) * (1349 / 10 ^ 18) := by
    have : (0 : ℝ) ≤ (Wsc : ℝ) * (mom T l1 * mom T l2) :=
      mul_nonneg hW.le (mul_nonneg (by linarith) (by linarith))
    have := mul_le_mul_of_nonneg_left hK3 this
    linarith
  have h2 : (Wsc : ℝ) * (mom T l1 * mom T l2) * (1349 / 10 ^ 18)
      ≤ ((ms 30).1 : ℝ) * 1349 / 10 ^ 18 := by
    have := mul_le_mul_of_nonneg_right hA (by norm_num : (0 : ℝ) ≤ 1349 / 10 ^ 18)
    linarith
  nlinarith

/-! ## The bound for the continuation and the tail -/

/-- `tail(s)[h]` of `verify_general.py` with the moment term replaced by the exact accumulation up
to `2^25`: `⌈∑_j u_j tailValue(T1 0, 24, h, j) / W⌉ + ⌈h³ m₀ Ctail / W⌉`. -/
def contTail (h : ℕ) (u : List ℕ) (m₀ : ℕ) : ℕ :=
  cdiv (∑ j ∈ range u.length, u.getD j 0 * tailValue (T1 0) 24 h j) Wsc
    + cdiv (h ^ 3 * m₀ * Ctail) Wsc

/-- **The continuation and the tail beyond `N`.** Let `l₃` be the stages beyond `2^25` (any
strictly increasing list of primes `> 2^25`, e.g. all primes in `(2^25, X]`). Let `v_j ≥ 0`
(`j < length u`) be the probabilities of `J' = j` at the stage `N`, bounded by the scaled masses `u`
(`W v_j ≤ u_j`), with third moment `∑_j v_j 8^j ≤ M₀` and `W M₀ ≤ m₀`. Then for every `h ≥ 1`,
`W` times the expected cost of all stages `p_{N+1}, p_{N+2}, …` (the kernel stages `stagesN`, the
primes `stagesJ` up to `2^25`, and `l₃`) at the input `h 2^{J'}` is at most `contTail h u m₀`.

Downstream, the grid certificates use it with `h ∈ {1, 2, 3, 4, 5, 6, 9}` in place of `tail(s)[h]`. -/
theorem continuation_bound (T : ℕ → ℕ) (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·))
    (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) (u : List ℕ) (v : ℕ → ℝ)
    (hv : ∀ j < u.length, 0 ≤ v j) (hvu : ∀ j < u.length, (Wsc : ℝ) * v j ≤ u.getD j 0)
    (M₀ : ℝ) (hM : ∑ j ∈ range u.length, v j * 8 ^ j ≤ M₀) (m₀ : ℕ) (hm : (Wsc : ℝ) * M₀ ≤ m₀)
    (h : ℕ) (hh : 1 ≤ h) :
    (Wsc : ℝ) * ∑ j ∈ range u.length, v j * cost T (stagesN ++ (stagesJ ++ l₃)) ((h : ℝ) * 2 ^ j)
      ≤ contTail h u m₀ := by
  rw [← l1_eq_nth, ← l2_eq]
  have hs1 := l1_stages3.stages
  have hs3 : Stages l₃ := fun q hq => by have := (h₃p q hq).2; omega
  have hs23 : Stages (l2 ++ l₃) := by
    intro q hq; rw [List.mem_append] at hq; rcases hq with hq | hq
    · exact l2_stages3.stages q hq
    · exact hs3 q hq
  have hW : (0 : ℝ) < Wsc := by exact_mod_cast Wsc_pos
  have inv : KInv Wsc T l1 24 (T1 0) := by
    have := krun_zero_inv Wsc_pos T 24 l1 hs1
    rwa [krun_l1] at this
  have hC := Ctail_sound T l₃ h₃ h₃p
  have hm1 := mom_ge_one T l1 hs1
  -- pointwise bound
  have hpt : ∀ j ∈ range u.length,
      (Wsc : ℝ) * (v j * cost T (l1 ++ (l2 ++ l₃)) ((h : ℝ) * 2 ^ j))
        ≤ (u.getD j 0 : ℝ) * (tailValue (T1 0) 24 h j : ℝ) / Wsc
          + (Ctail : ℝ) * (h : ℝ) ^ 3 * (v j * 8 ^ j) := by
    intro j hj
    rw [mem_range] at hj
    have hvj := hv j hj
    have hx : (0 : ℝ) ≤ (h : ℝ) * 2 ^ j := by positivity
    have h1 := cost_append_le T (l2 ++ l₃) hs23 l1 hs1 _ hx
    have h2 := tailValue_sound inv hs1 h j hh
    have hx3 : ((h : ℝ) * 2 ^ j) ^ 3 = (h : ℝ) ^ 3 * 8 ^ j := by
      rw [mul_pow, ← pow_mul, mul_comm j 3, pow_mul]; norm_num
    have hvu' : v j ≤ (u.getD j 0 : ℝ) / Wsc := by
      rw [le_div_iff₀ hW]; linarith [hvu j hj]
    have htv : (0 : ℝ) ≤ (tailValue (T1 0) 24 h j : ℝ) := Nat.cast_nonneg _
    have e1 : (Wsc : ℝ) * (v j * cost T (l1 ++ (l2 ++ l₃)) ((h : ℝ) * 2 ^ j))
        ≤ v j * ((Wsc : ℝ) * cost T l1 ((h : ℝ) * 2 ^ j))
          + v j * ((h : ℝ) ^ 3 * 8 ^ j) * ((Wsc : ℝ) * mom T l1 * Kc T (l2 ++ l₃)) := by
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hW.le hvj)
      rw [hx3] at this
      nlinarith
    have e2 : v j * ((Wsc : ℝ) * cost T l1 ((h : ℝ) * 2 ^ j))
        ≤ (u.getD j 0 : ℝ) * (tailValue (T1 0) 24 h j : ℝ) / Wsc := by
      calc v j * ((Wsc : ℝ) * cost T l1 ((h : ℝ) * 2 ^ j))
          ≤ v j * (tailValue (T1 0) 24 h j : ℝ) := mul_le_mul_of_nonneg_left h2 hvj
        _ ≤ (u.getD j 0 : ℝ) / Wsc * (tailValue (T1 0) 24 h j : ℝ) :=
            mul_le_mul_of_nonneg_right hvu' htv
        _ = _ := by ring
    have e3 : v j * ((h : ℝ) ^ 3 * 8 ^ j) * ((Wsc : ℝ) * mom T l1 * Kc T (l2 ++ l₃))
        ≤ (Ctail : ℝ) * (h : ℝ) ^ 3 * (v j * 8 ^ j) := by
      have : (0 : ℝ) ≤ v j * ((h : ℝ) ^ 3 * 8 ^ j) := mul_nonneg hvj (by positivity)
      have := mul_le_mul_of_nonneg_left hC this
      linarith
    linarith
  have hsum := sum_le_sum hpt
  rw [← mul_sum, sum_add_distrib, ← sum_div, ← mul_sum] at hsum
  -- the moment term
  have hM' : (Ctail : ℝ) * (h : ℝ) ^ 3 * ∑ j ∈ range u.length, v j * 8 ^ j
      ≤ ((h ^ 3 * m₀ * Ctail : ℕ) : ℝ) / Wsc := by
    push_cast
    rw [le_div_iff₀ hW]
    have hCh : (0 : ℝ) ≤ (Ctail : ℝ) * (h : ℝ) ^ 3 := mul_nonneg (Nat.cast_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_left hM hCh
    have := mul_le_mul_of_nonneg_left hm hCh
    nlinarith
  have hA := le_cdiv (∑ j ∈ range u.length, u.getD j 0 * tailValue (T1 0) 24 h j) Wsc Wsc_pos
  have hB := le_cdiv (h ^ 3 * m₀ * Ctail) Wsc Wsc_pos
  unfold contTail
  push_cast at hA hB hsum hM' ⊢
  linarith

end ContRun

end NDCS
