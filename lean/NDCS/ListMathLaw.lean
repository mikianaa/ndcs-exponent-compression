/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the truncated law of the dominating variables satisfies `LawOK`

`NDCS/ListMathStage.lean` and `NDCS/ListMathTotal.lean` state the list bounds for any law `π` of the
dominating variables `Y_i` that is a probability law on `{0, …, B - 1}` and agrees with the
certificate's `CertStep.lawPt` below the truncation `L` (`LawOK`). This file shows that these
hypotheses are satisfiable, by the law of the paper truncated at a level `R ≥ L`: the masses of `lawPt`
below `R` and the remaining mass at `R` (`piTr`). This is the form that the comparison of Section 4
produces when the exponents of the slice are at most `2^R - 1` (`GridCase.lawY` uses the same
truncation of the tail `uY`).

* `sum_lawPt_le_one`: the masses of `lawPt` below any `R` add up to at most one.
* `lawOK_trunc`: `LawOK (piTr qs0 T R) (R + 1) L qs0 T` for `1 ≤ L ≤ R` and `Good qs0`.
-/
import NDCS.ListMathStage

namespace NDCS

namespace ListMath

open Finset ListProg CertStep

theorem sum_binPt (a : ℝ) : ∀ n, ∑ c ∈ range (n + 2), binPt a c = 1
  | 0 => by simp [sum_range_succ, binPt]
  | n + 1 => by
    rw [sum_range_succ, sum_binPt a n]
    simp [binPt]

theorem sum_binPt_le (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (R : ℕ) : ∑ c ∈ range R, binPt a c ≤ 1 := by
  rw [← sum_binPt a R]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
    fun c _ _ => binPt_nonneg a h0 h1 c

theorem uY_nonneg (a x : ℝ) (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hx1 : x < 1) : ∀ s, 0 ≤ uY a x s
  | 0 => by simp [uY]
  | 1 => by simpa [uY] using ha
  | s + 2 => by
    simp only [uY]
    have : 0 < 1 - x := by linarith
    positivity

/-- The masses of `lawPt` below `R` add up to at most one. -/
theorem sum_lawPt_le_one (q P d : ℕ) (hq : 2 ≤ q) (hd : 0 < d) (hx : 2 * P ≤ q * d) (R : ℕ) :
    ∑ c ∈ range R, lawPt q P d c ≤ 1 := by
  have hy : (0 : ℝ) < (q : ℝ) * d := by
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have ha0 : (0 : ℝ) ≤ (2 * P : ℝ) / (q * d) := by positivity
  have ha1 : (2 * P : ℝ) / (q * d) ≤ 1 := by
    rw [div_le_one hy]; exact_mod_cast hx
  unfold lawPt
  split_ifs
  · exact sum_binPt_le _ ha0 ha1 R
  · unfold ptY
    rw [sum_range_sub']
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have := uY_nonneg ((2 * P : ℝ) / (q * d)) (1 / q) ha0 (by positivity)
      (by rw [div_lt_one (by linarith)]; linarith) R
    simp only [uY] at this ⊢
    linarith

/-- The law of the paper truncated at `R`: the masses of `lawPt` below `R`, the rest at `R`. -/
noncomputable def piTr (qs0 T : List ℕ) (R i b : ℕ) : ℝ :=
  if b < R then lawPt (qAt qs0 i) (PAt qs0 i) (dAt qs0 T i) b
  else if b = R then 1 - ∑ c ∈ range R, lawPt (qAt qs0 i) (PAt qs0 i) (dAt qs0 T i) c
  else 0

/-- At every position the law is either at a stage of the certificate or the point mass at `0`. -/
theorem lawPt_cases (qs0 T : List ℕ) (hq : Good qs0) (i : ℕ) :
    (∀ b, 0 ≤ lawPt (qAt qs0 i) (PAt qs0 i) (dAt qs0 T i) b) ∧
      ∀ R, ∑ c ∈ range R, lawPt (qAt qs0 i) (PAt qs0 i) (dAt qs0 T i) c ≤ 1 := by
  rcases Nat.lt_or_ge (i - 3) qs0.length with hi | hi
  · obtain ⟨hd, hx, h2⟩ := stage_ok_at qs0 T hq i hi
    exact ⟨fun b => lawPt_nonneg _ _ _ h2 hd hx b, fun R => sum_lawPt_le_one _ _ _ h2 hd hx R⟩
  · have hq0 : qAt qs0 i = 0 := by unfold qAt; simp [List.getD_eq_getElem?_getD, hi]
    have hP0 : PAt qs0 i = 0 := by unfold PAt; rw [hq0]; rfl
    rw [hq0, hP0]
    have e : lawPt 0 0 (dAt qs0 T i) = binPt 0 := by unfold lawPt; simp
    rw [e]
    exact ⟨fun b => binPt_nonneg 0 le_rfl zero_le_one b,
      fun R => sum_binPt_le 0 le_rfl zero_le_one R⟩

/-- **`LawOK` is satisfiable**: the truncated law of the paper satisfies it. -/
theorem lawOK_trunc (qs0 T : List ℕ) (hq : Good qs0) (L R : ℕ) (hL : 1 ≤ L) (hLR : L ≤ R) :
    LawOK (piTr qs0 T R) (R + 1) L qs0 T where
  nonneg i b := by
    obtain ⟨h1, h2⟩ := lawPt_cases qs0 T hq i
    unfold piTr
    split_ifs
    · exact h1 b
    · linarith [h2 R]
    · exact le_rfl
  sum_one i := by
    rw [sum_range_succ]
    unfold piTr
    rw [if_neg (lt_irrefl R), if_pos rfl]
    have : ∑ x ∈ range R, (if x < R then lawPt (qAt qs0 i) (PAt qs0 i) (dAt qs0 T i) x
        else if x = R then 1 - ∑ c ∈ range R, lawPt (qAt qs0 i) (PAt qs0 i) (dAt qs0 T i) c
        else 0) = ∑ c ∈ range R, lawPt (qAt qs0 i) (PAt qs0 i) (dAt qs0 T i) c :=
      sum_congr rfl fun x hx => by rw [if_pos (mem_range.1 hx)]
    rw [this]; ring
  low i b hb := by unfold piTr; rw [if_pos (by omega)]
  LB := by omega
  L1 := hL

end ListMath

end NDCS
