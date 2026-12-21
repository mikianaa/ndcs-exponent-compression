/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Glue for the grid cases (Section 5): one stage

This file contains the three pointwise or one-stage steps between the aligned expectation of a stage
(`NDCS.Slice.slice_criterion_pow`, `NDCS.rep_eq_Ex`) and the cost `E φ_q(H 2^{J'})` of the paper.

* `fibre_weight`: the classes sharing a key (a list and a remaining factor `m`) have moduli `m q^b`
  with distinct `b ≥ 1`, so their weights `q^{-b}` add up to at most `1/P`: at most
  `∑_{b ≥ 1} q^{-b} = 1/(q-1)` when `P = q - 1`, and at most `1/q` when `P = q` and every exponent is
  one (paper, Section 4: "Each list contributes at most `1/q` per eligible `m` for `q < 17` and at most
  `∑_{b≥1} q^{-b} = 1/(q-1)` otherwise").
* `count_phi`: **the count step.** If the active indicators are constant on the fibres of the key, the
  hit `(∑_ℓ w_ℓ 1[ℓ active] - δ)₊ / (1 - δ)` with `δ = t/(2P)` is at most `φ_q(N)` as soon as the number
  of active keys is at most `N`. (`NDCS.sum_le_count_div`, then `NDCS.hit_eq_phi`.)
* `alignInd_fill`: the aligned stage indicator of a class at the integer values `β` of the replacement
  variables is `1[d_ℓ i ≤ β_i for all previous i]`.
* `stage_majorize`: **the dyadic majorization at one stage.** For `H ≥ 0`,
  `E φ_q(H ∏_{i<k} (1 + X_i)) ≤ E φ_q(H ∏_{i<k} 2^{Y_i})`, with `X_i` the alignment variables (tail
  `tailU a_i q_i e_i`: `Pr(X_i ≥ b) = a_i / q_i^{b-1}` for `1 ≤ b ≤ e_i`) and `Y_i` the paper's
  variables (`piY a_i (1/q_i) R_i`, eq:y, truncated at `R_i` with `e_i + 1 ≤ 2^{R_i}`). This is
  `NDCS.majorize` with the one-dimensional comparison `NDCS.paper_dyadic`; the cost is separately
  below its chords because `φ_q` is convex and nondecreasing and `H ∏ v_i` is separately linear with a
  nonnegative coefficient (`chordMono_phi_mul`). For `R_i = 1` the law `piY a 1` is the binary law
  `Pr(Y = 1) = a`, which is the paper's `Y_i = X_i` for `i < 17` (where `e_i ≤ 1`).
-/
import NDCS.SliceCriterion
import NDCS.Dyadic
import NDCS.GridCaseEx

namespace NDCS

namespace GridCase

open Finset

/-! ## Fibre weights -/

/-- **Fibre weights.** Distinct exponents `b ≥ 1` (all equal to one when `P = q`) give
`∑ q^{-b} ≤ 1/P` for `P ∈ {q, q - 1}`. -/
theorem fibre_weight {ι : Type*} (q P : ℕ) (hq : 2 ≤ q) (hP : P = q ∨ P + 1 = q) (F : Finset ι)
    (b : ι → ℕ) (hb1 : ∀ l ∈ F, 1 ≤ b l) (hqP : q = P → ∀ l ∈ F, b l ≤ 1)
    (hinj : ∀ l ∈ F, ∀ l' ∈ F, b l = b l' → l = l') :
    ∑ l ∈ F, 1 / (q : ℝ) ^ (b l) ≤ 1 / (P : ℝ) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rcases hP with hP | hP
  · -- `P = q`: at most one class, with exponent one
    have hb : ∀ l ∈ F, b l = 1 := fun l hl => le_antisymm (hqP hP.symm l hl) (hb1 l hl)
    have hcard : F.card ≤ 1 := card_le_one.2 fun l hl l' hl' =>
      hinj l hl l' hl' ((hb l hl).trans (hb l' hl').symm)
    rw [sum_congr rfl fun l hl => by rw [hb l hl, pow_one], sum_const, nsmul_eq_mul, hP]
    have : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have h0 : (0 : ℝ) ≤ 1 / q := by positivity
    nlinarith
  · have hPR : (P : ℝ) = q - 1 := by
      have : ((P + 1 : ℕ) : ℝ) = q := by rw [hP]
      push_cast at this; linarith
    rw [hPR]
    calc ∑ l ∈ F, 1 / (q : ℝ) ^ (b l) = ∑ l ∈ F, (1 / (q : ℝ)) ^ (b l) :=
          sum_congr rfl fun l _ => by rw [one_div_pow]
      _ = ∑ c ∈ F.image b, (1 / (q : ℝ)) ^ c := by
          rw [sum_image fun l hl l' hl' h => hinj l hl l' hl' h]
      _ ≤ 1 / ((q : ℝ) - 1) := sum_inv_pow_le (q : ℝ) (by linarith) _ (by
          intro c hc
          obtain ⟨l, hl, rfl⟩ := mem_image.1 hc
          exact hb1 l hl)

/-! ## The count step -/

/-- **The count step.** -/
theorem count_phi {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (w act : ι → ℝ) (g : ι → κ)
    (P t N : ℝ) (hP : 0 < P) (ht2 : t < 2 * P)
    (hfibw : ∀ k ∈ s.image g, ∑ l ∈ s.filter (fun l => g l = k), w l ≤ 1 / P)
    (hact : ∀ l ∈ s, act l = 0 ∨ act l = 1)
    (hfib : ∀ l ∈ s, ∀ l' ∈ s, g l = g l' → act l = act l')
    (hN : (((s.filter (fun l => act l = 1)).image g).card : ℝ) ≤ N) :
    pos (∑ l ∈ s, w l * act l - t / (2 * P)) / (1 - t / (2 * P)) ≤ phi P t N := by
  classical
  set A := (s.filter (fun l => act l = 1)).image g
  let J : κ → ℝ := fun k => if k ∈ A then 1 else 0
  have hJ : ∀ l ∈ s, act l = J (g l) := by
    intro l hl
    rcases hact l hl with h | h
    · have : g l ∉ A := by
        intro hm
        obtain ⟨l', hl', hgl⟩ := mem_image.1 hm
        obtain ⟨hl's, hl'1⟩ := mem_filter.1 hl'
        have := hfib l' hl's l hl hgl
        rw [h, hl'1] at this; norm_num at this
      simp [J, this, h]
    · have : g l ∈ A := mem_image.2 ⟨l, mem_filter.2 ⟨hl, h⟩, rfl⟩
      simp [J, this, h]
  have hsum : ∑ l ∈ s, w l * act l ≤ (A.card : ℝ) / P := by
    rw [sum_congr rfl fun l hl => by rw [hJ l hl]]
    refine (sum_le_count_div s w g J (fun k => by simp only [J]; split_ifs <;> norm_num) P
      hfibw).trans (le_of_eq ?_)
    congr 1
    simp only [J]
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    rw [inter_eq_right]
    exact image_subset_image (filter_subset _ _)
  have hδ : t / (2 * P) < 1 := by rw [div_lt_one (by linarith)]; exact ht2
  rw [← hit_eq_phi P t N hP ht2]
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply max_le_max _ le_rfl
  have : (A.card : ℝ) / P ≤ N / P := div_le_div_of_nonneg_right hN hP.le
  linarith

/-! ## Aligned indicators at integer values -/

/-- The aligned stage indicator at the integer values `β`. -/
theorem alignInd_fill {ι : Type*} (d : ι → ℕ → ℕ) (l : ι) (β : ℕ → ℕ) (K : ℕ) (v : ℕ → ℝ) :
    ∀ n ≤ K, alignInd d l n (fillv (fun _ b => (b : ℝ)) β K v) =
      if ∀ i < n, d l i ≤ β i then 1 else 0
  | 0, _ => by simp [alignInd]
  | n + 1, hn => by
    simp only [alignInd]
    rw [alignInd_fill d l β K v n (by omega), fillv_lt _ _ _ _ (by omega : n < K)]
    have hc : ((d l n : ℕ) : ℝ) ≤ ((β n : ℕ) : ℝ) ↔ d l n ≤ β n := Nat.cast_le
    by_cases h1 : ∀ i < n, d l i ≤ β i
    · by_cases h2 : d l n ≤ β n
      · have : ∀ i < n + 1, d l i ≤ β i := fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
          · exact h1 i h
          · exact h2
        rw [if_pos h1, if_pos (hc.2 h2), if_pos this, mul_one]
      · have : ¬ ∀ i < n + 1, d l i ≤ β i := fun h => h2 (h n (by omega))
        rw [if_pos h1, if_neg (fun h => h2 (hc.1 h)), if_neg this, mul_zero]
    · have : ¬ ∀ i < n + 1, d l i ≤ β i := fun h => h1 fun i hi => h i (by omega)
      rw [if_neg h1, if_neg this, zero_mul]

theorem alignInd_nonneg {ι : Type*} (d : ι → ℕ → ℕ) (l : ι) :
    ∀ n (v : ℕ → ℝ), 0 ≤ alignInd d l n v
  | 0, _ => by simp [alignInd]
  | n + 1, v => by
    simp only [alignInd]
    exact mul_nonneg (alignInd_nonneg d l n v) (by split_ifs <;> norm_num)

/-! ## The dyadic majorization at one stage -/

/-- The product of the coordinates `i < k` with coordinate `j` replaced by `x`. -/
theorem prod_update_range (v : ℕ → ℝ) (k j : ℕ) (x : ℝ) :
    ∏ i ∈ range k, Function.update v j x i =
      if j < k then x * ∏ i ∈ range k \ {j}, v i else ∏ i ∈ range k, v i := by
  split_ifs with h
  · exact prod_update_of_mem (mem_range.2 h) v x
  · exact prod_update_of_notMem (by simpa using h) v x

/-- **Dyadic majorization at one stage, for a general cost.** If `x ↦ Φ(c x)` lies below its chords
and is nondecreasing for every `c ≥ 0`, then `E Φ(∏_{i<k} (1 + X_i)) ≤ E Φ(∏_{i<k} 2^{Y_i})`. -/
theorem stage_majorize_gen (q e R : ℕ → ℕ) (a : ℕ → ℝ) (Φ : ℝ → ℝ) (k : ℕ) (hq : ∀ i, 2 ≤ q i)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hR : ∀ i, e i + 1 ≤ 2 ^ R i)
    (hΦ : ∀ c : ℝ, 0 ≤ c → ∀ hi : ℝ, ChordMono (fun x => Φ (c * x)) 1 hi) :
    Ex (lawX (fun i => Slice.tailU (a i) (q i) (e i))) (fun i => e i + 1) (fun _ b => 1 + (b : ℝ)) k
        (fun v => Φ (∏ i ∈ range k, v i)) (fun _ => 1) ≤
      Ex (fun i y => piY (a i) (1 / (q i : ℝ)) (R i) y) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y)
        k (fun v => Φ (∏ i ∈ range k, v i)) (fun _ => 1) := by
  have hqR : ∀ i, (2 : ℝ) ≤ q i := fun i => by exact_mod_cast hq i
  have hx0 : ∀ i, (0 : ℝ) < 1 / (q i : ℝ) := fun i => by have := hqR i; positivity
  have hx2 : ∀ i, 1 / (q i : ℝ) ≤ 1 / 2 := fun i =>
    one_div_le_one_div_of_le (by norm_num) (hqR i)
  have hanti : ∀ i, Antitone (Slice.tailU (a i) (q i) (e i)) := fun i =>
    Slice.tailU_antitone _ (ha0 i) (ha1 i) _ _ (by have := hq i; omega)
  have hR' : ∀ i, (e i : ℝ) + 1 ≤ (2 : ℝ) ^ R i := fun i => by exact_mod_cast hR i
  apply majorize (fun i => (2 : ℝ) ^ R i)
  · intro K b _
    simp only [lawX]
    linarith [hanti K (Nat.le_succ b)]
  · intro K b _
    exact piY_nonneg _ _ (ha0 K) (ha1 K) (hx0 K).le (hx2 K) _ _
  · intro K b hb
    have hb' : (b : ℝ) ≤ e K := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hb)
    constructor
    · have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      linarith
    · linarith [hR' K]
  · intro K y hy
    constructor
    · exact one_le_pow₀ (by norm_num)
    · exact pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (mem_range.1 hy))
  · intro K F hF
    apply paper_dyadic (Slice.tailU (a K) (q K) (e K)) (e K + 1) (hanti K)
      (fun b => Slice.tailU_nonneg _ (ha0 K) _ _ _) (Slice.tailU_zero _ _ _)
      (Slice.tailU_top _ _ _) (a K) (1 / (q K : ℝ)) (ha0 K) (hx0 K) (hx2 K)
    · intro c hc
      unfold Slice.tailU
      rw [if_neg (by omega)]
      split_ifs
      · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        have hq0 : (q K : ℝ) ≠ 0 := by linarith [hqR K]
        refine le_of_eq ?_
        rw [one_div_pow, pow_succ]
        field_simp
      · rw [mul_zero]; exact mul_nonneg (ha0 K) (pow_nonneg (hx0 K).le _)
    · intro b hb
      have hb' : (b : ℝ) ≤ e K := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hb)
      linarith [hR' K]
    · exact hF
  · intro i v hv
    show ChordMono (fun x => Φ (∏ j ∈ range k, Function.update v i x j)) 1 ((2 : ℝ) ^ R i)
    simp only [prod_update_range v k i]
    split_ifs with hik
    · have hc : 0 ≤ ∏ j ∈ range k \ {i}, v j :=
        prod_nonneg fun j _ => by linarith [(hv j).1]
      have := hΦ (∏ j ∈ range k \ {i}, v j) hc ((2 : ℝ) ^ R i)
      refine (show (fun x => Φ (x * ∏ j ∈ range k \ {i}, v j)) =
        (fun x => Φ ((∏ j ∈ range k \ {i}, v j) * x)) from ?_) ▸ this
      funext x; rw [mul_comm]
    · exact chordMono_const _ _ _
  · intro i; exact ⟨le_rfl, one_le_pow₀ (by norm_num)⟩

/-- **Dyadic majorization at one stage** for the cost `φ_q(H ∏ v_i)`. -/
theorem stage_majorize (q e R : ℕ → ℕ) (a : ℕ → ℝ) (P t H : ℝ) (k : ℕ) (hq : ∀ i, 2 ≤ q i)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hR : ∀ i, e i + 1 ≤ 2 ^ R i) (hd : 0 < 2 * P - t)
    (hH : 0 ≤ H) :
    Ex (lawX (fun i => Slice.tailU (a i) (q i) (e i))) (fun i => e i + 1) (fun _ b => 1 + (b : ℝ)) k
        (fun v => phi P t (H * ∏ i ∈ range k, v i)) (fun _ => 1) ≤
      Ex (fun i y => piY (a i) (1 / (q i : ℝ)) (R i) y) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y)
        k (fun v => phi P t (H * ∏ i ∈ range k, v i)) (fun _ => 1) := by
  apply stage_majorize_gen q e R a (fun x => phi P t (H * x)) k hq ha0 ha1 hR
  intro c hc hi
  have := chordMono_phi_mul P t (H * c) hd (mul_nonneg hH hc) 1 hi
  refine (show (fun x => phi P t ((H * c) * x)) = (fun x => phi P t (H * (c * x))) from ?_) ▸ this
  funext x; rw [mul_assoc]

end GridCase

end NDCS
