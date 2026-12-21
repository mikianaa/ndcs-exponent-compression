/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Glue for the grid cases (Sections 5 and 8): the core expectation as an average over rows

The certificate (`NDCS/GridCert.lean`) averages over the rows of `GridCert.tables`: one row per
pattern of core indicators, with weight `w = ∏_{i inactive} (r_i - 1)` and normalisation
`norm = ∏ r_i`, so that `w / norm = ∏ (1/r_i or 1 - 1/r_i)` is the probability of the pattern. This
file proves that the expectation `Ex (lawC Rc) …` over the core indicators of `NDCS/GridCaseCore.lean`
is exactly this average.

* `bit a i`: the `i`-th binary digit of the pattern `a` (`1` = the core indicator `I_i` is one).
* `Ex_core_patterns`: `E_I f(I) = ∑_{a < 2^n} Pr(pattern a) f(bits of a)`.
* `rowW rs n a = ∏_{i<n} (1 or r_i - 1)`, `rowH parts mult a = 1 + ∑_{S} m_S ∏_{c ∈ S} bit a c`
  (the natural-number form of `H` at the pattern `a`), and `patRows rs parts mult n`, the list of rows
  `⟨rowW, rowH, 0⟩` for `a < 2^n` in the order of `GridCert.tables`.
* `Ex_core_rows`: **`E_I F(H(I)) = (∑_{rows} w F(h)) / ∏ r_i`** when the core position `i` has
  `r_i = rs[i]` remaining digits.

Downstream, for a concrete case one checks `GridCert.tables rs weights caps = patRows rs parts mult n`
by `decide` (the part `S` with bit mask `i + 1` has multiplicity `weights[i]`), see `patRows_7n`.
-/
import NDCS.GridCaseMass

namespace NDCS

namespace GridCase

open Finset

/-- The `i`-th binary digit of `a`. -/
def bit (a i : ℕ) : ℕ := if a.testBit i then 1 else 0

theorem bit_le_one (a i : ℕ) : bit a i ≤ 1 := by unfold bit; split_ifs <;> omega

theorem fillv_congr (val : ℕ → ℕ → ℝ) (β β' : ℕ → ℕ) (K : ℕ) (v : ℕ → ℝ)
    (h : ∀ i < K, β i = β' i) : fillv val β K v = fillv val β' K v := by
  funext i; simp only [fillv]; split_ifs with hi
  · rw [h i hi]
  · rfl

section core

variable (Rc : ℕ → Type) [∀ i, Fintype (Rc i)]

/-- The probability of the pattern `a` on the first `n` core positions. -/
noncomputable def patW (n a : ℕ) : ℝ := ∏ i ∈ range n, lawC Rc i (bit a i)

theorem bit_low (n a i : ℕ) (_ha : a < 2 ^ n) (hi : i < n) : bit (2 ^ n + a) i = bit a i := by
  simp [bit, Nat.testBit_two_pow_add_gt hi]

theorem bit_top_low (n a : ℕ) (ha : a < 2 ^ n) : bit a n = 0 := by
  simp [bit, Nat.testBit_lt_two_pow ha]

theorem bit_top_high (n a : ℕ) (ha : a < 2 ^ n) : bit (2 ^ n + a) n = 1 := by
  simp [bit, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ha]

/-- **The core expectation as a sum over patterns.** -/
theorem Ex_core_patterns : ∀ (n : ℕ) (f : (ℕ → ℝ) → ℝ) (v : ℕ → ℝ),
    Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) n f v =
      ∑ a ∈ range (2 ^ n), patW Rc n a * f (fillv (fun _ b => (b : ℝ)) (bit a) n v)
  | 0, f, v => by simp [Ex, patW, fillv_zero]
  | n + 1, f, v => by
    simp only [Ex]
    have hIH : ∀ b ∈ range 2, Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) n f
        (Function.update v n (b : ℝ)) = ∑ a ∈ range (2 ^ n), patW Rc n a *
          f (fillv (fun _ b => (b : ℝ)) (Function.update (bit a) n b) (n + 1) v) := by
      intro b _
      rw [Ex_core_patterns n f]
      apply sum_congr rfl
      intro a _
      rw [← fillv_update (fun _ b => (b : ℝ)) (bit a) n b v]
    rw [sum_congr rfl fun b hb => by rw [hIH b hb], pow_succ, mul_two, sum_range_add]
    simp only [sum_range_succ, sum_range_zero, zero_add, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro a ha
      have ha' := mem_range.1 ha
      have hw : patW Rc (n + 1) a = patW Rc n a * lawC Rc n 0 := by
        unfold patW; rw [prod_range_succ, bit_top_low n a ha']
      rw [hw, fillv_congr _ (Function.update (bit a) n 0) (bit a) (n + 1) v]
      · ring
      · intro i hi
        by_cases hin : i = n
        · subst hin; rw [Function.update_self, bit_top_low i a ha']
        · rw [Function.update_of_ne hin]
    · apply sum_congr rfl
      intro a ha
      have ha' := mem_range.1 ha
      have hw : patW Rc (n + 1) (2 ^ n + a) = patW Rc n a * lawC Rc n 1 := by
        unfold patW
        rw [prod_range_succ, bit_top_high n a ha']
        congr 1
        exact prod_congr rfl fun i hi => by rw [bit_low n a i ha' (mem_range.1 hi)]
      rw [hw, fillv_congr _ (Function.update (bit a) n 1) (bit (2 ^ n + a)) (n + 1) v]
      · ring
      · intro i hi
        by_cases hin : i = n
        · subst hin; rw [Function.update_self, bit_top_high i a ha']
        · rw [Function.update_of_ne hin, bit_low n a i ha' (by omega)]

end core

/-! ## Rows -/

/-- The row weight of the pattern `a`: `∏_{i<n} (1 if I_i = 1, r_i - 1 otherwise)`. -/
def rowW (rs : List ℕ) (n a : ℕ) : ℕ := ∏ i ∈ range n, (if a.testBit i then 1 else rs.getD i 0 - 1)

/-- `H` at the pattern `a`, as a natural number. -/
def rowH (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ) (a : ℕ) : ℕ :=
  1 + ∑ S ∈ parts, mult S * ∏ c ∈ S, bit a c

/-- The rows of the patterns `a < 2^n`, with no restored amount. -/
def patRows (rs : List ℕ) (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ) (n : ℕ) :
    List GridCert.Row :=
  (List.range (2 ^ n)).map fun a => ⟨rowW rs n a, rowH parts mult a, 0⟩

/-- The normalisation `∏_{i<n} r_i`. -/
def normR (rs : List ℕ) (n : ℕ) : ℕ := ∏ i ∈ range n, rs.getD i 0

theorem rowH_cast (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ) (a : ℕ) :
    (rowH parts mult a : ℝ) = Hr parts mult (fun c => (bit a c : ℝ)) := by
  unfold rowH Hr; push_cast; rfl

section rows

variable (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)] [∀ i, Nonempty (Rc i)]

theorem patW_eq (rs : List ℕ) (n a : ℕ) (hrs : ∀ i < n, Fintype.card (Rc i) = rs.getD i 0) :
    patW Rc n a = (rowW rs n a : ℝ) / (normR rs n : ℝ) := by
  unfold patW rowW normR
  push_cast
  rw [← prod_div_distrib]
  apply prod_congr rfl
  intro i hi
  have hr := hrs i (mem_range.1 hi)
  have hpos : 1 ≤ rs.getD i 0 := by rw [← hr]; exact Fintype.card_pos
  have hpos' : (0 : ℝ) < rs.getD i 0 := by exact_mod_cast hpos
  unfold bit
  by_cases hb : a.testBit i
  · simp only [hb, if_true]
    rw [lawC_one, hr]
  · simp only [hb, if_false, Bool.false_eq_true]
    rw [lawC_zero, hr, Nat.cast_sub hpos]
    field_simp
    norm_num

theorem list_sum_range_map (g : ℕ → ℝ) (N : ℕ) :
    ((List.range N).map g).sum = ∑ a ∈ range N, g a := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- **The core expectation as the average over the rows.** -/
theorem Ex_core_rows (rs : List ℕ) (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ) (n : ℕ)
    (hrs : ∀ i < n, Fintype.card (Rc i) = rs.getD i 0) (hparts : ∀ S ∈ parts, S ⊆ range n)
    (F : ℝ → ℝ) :
    Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) n (fun I => F (Hr parts mult I)) (fun _ => 0) =
      ((patRows rs parts mult n).map fun ρ => (ρ.w : ℝ) * F ρ.h).sum / (normR rs n : ℝ) := by
  rw [Ex_core_patterns]
  unfold patRows
  rw [List.map_map, list_sum_range_map, sum_div]
  apply sum_congr rfl
  intro a _
  simp only [Function.comp]
  rw [patW_eq Rc rs n a hrs, rowH_cast]
  have hH : Hr parts mult (fillv (fun _ b => (b : ℝ)) (bit a) n (fun _ => 0)) =
      Hr parts mult (fun c => (bit a c : ℝ)) := by
    unfold Hr
    congr 1
    apply sum_congr rfl
    intro S hS
    congr 1
    exact prod_congr rfl fun c hc => fillv_lt _ _ _ _ (mem_range.1 (hparts S hS hc))
  rw [hH]
  ring

end rows

/-- Sanity check: the rows of case `7n` (`r = 3`, one core position, part `{0}` with multiplicity
`4`) are those of `GridCert.tables [3] [4] [none]`. -/
theorem patRows_7n :
    GridCert.tables [3] [4] [none] = patRows [3] {{0}} (fun _ => 4) 1 := by decide

end GridCase

end NDCS
