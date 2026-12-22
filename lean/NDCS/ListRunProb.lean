/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6.1: the calculation check on all stages `3 ≤ k ≤ 2500`

The soundness theorem of the list program (`NDCS.ListProg.dp_sound`) assumes the calculation check
`probCheck qs0 T (2 + |qs0|)` (the asserts `2*P*b <= q*d*a` of `no_singleton` in
`verification/experiments/verify_general.py`): the success probabilities `a_m = 2P_m/(q_m d_m)` of the
positions `m = 3, 4, 5, 6` dominate those of all later stages. Evaluating `probCheck` literally on
`2498` stages is slow in the kernel (it looks every prime up from the start of the list), so this
file proves

* `probCheck_of_walk`: `probCheck qs0 T (2 + |qs0|)` follows from `walk`, a single pass over the
  list (`walk_sound`);
* `probCheck_full`: `probCheck qsAll schedNs (2 + qsAll.length) = true` for the stage primes
  `p_3, …, p_2500` (`qsAll = GridRun.stagePrimes`), by `decide +kernel` on `walk`.

`probCheck_full` is the hypothesis `hpc` of `dp_sound` and of the `rule_bound_*` theorems of
`NDCS/ListProgEvalCorr.lean`, used in `NDCS/ListRunValue.lean`.
-/
import NDCS.ListRunDefs

namespace NDCS

namespace ListProg

namespace Run

open GridCert

/-- The check of `probCheck` at the stage `s` with prime `q`, against the positions `3, 4, 5, 6`. -/
def checkAt (qs0 T : List ℕ) (s q : ℕ) : Bool :=
  [3, 4, 5, 6].all fun m =>
    !decide (m < s) ||
      decide (2 * stageP q * (qAt qs0 m * dAt qs0 T m) ≤
        q * (2 * stageP q - stageT T s (stageP q)) * (2 * PAt qs0 m))

/-- One pass over the primes `qs` (the stages `s, s + 1, …`). -/
def walk (qs0 T : List ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | q :: qs, s => checkAt qs0 T s q && walk qs0 T qs (s + 1)

theorem walk_sound (qs0 T : List ℕ) : ∀ (qs : List ℕ) (s : ℕ), 3 ≤ s → qs0.drop (s - 3) = qs →
    walk qs0 T qs s = true → ∀ s', s ≤ s' → s' < 3 + qs0.length →
      [3, 4, 5, 6].all (fun m => !decide (m < s') ||
        decide (2 * PAt qs0 s' * (qAt qs0 m * dAt qs0 T m) ≤
          qAt qs0 s' * dAt qs0 T s' * (2 * PAt qs0 m))) = true
  | [], s, hs, hd, _, s', hss, hlt => by
    have : qs0.length ≤ s - 3 := List.drop_eq_nil_iff.mp hd
    omega
  | q :: qs, s, hs, hd, hw, s', hss, hlt => by
    simp only [walk, Bool.and_eq_true] at hw
    obtain ⟨hq, hn, hd'⟩ := drop_cons_qAt hd
    rcases Nat.eq_or_lt_of_le hss with h | h
    · subst h
      have hqa : qAt qs0 s = q := hq
      unfold checkAt at hw
      simpa [PAt, dAt, tAt, hqa] using hw.1
    · exact walk_sound qs0 T qs (s + 1) (by omega) (by rw [← hd']; congr 1; omega) hw.2 s' (by omega)
        hlt

/-- **The calculation check from one pass.** -/
theorem probCheck_of_walk (qs0 T : List ℕ) (h : walk qs0 T qs0 3 = true) :
    probCheck qs0 T (2 + qs0.length) = true := by
  unfold probCheck
  rw [List.all_eq_true]
  intro s hs
  rw [List.mem_range'_1] at hs
  exact walk_sound qs0 T qs0 3 le_rfl (by simp) h s (by omega) (by omega)

theorem walk_full : walk qsAll schedNs qsAll 3 = true := by
  decide +kernel

/-- **The calculation check of Section 6.1 on all stages `3 ≤ k ≤ 2500`.** -/
theorem probCheck_full : probCheck qsAll schedNs (2 + qsAll.length) = true :=
  probCheck_of_walk qsAll schedNs walk_full

end Run

end ListProg

end NDCS
