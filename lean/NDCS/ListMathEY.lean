/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the expectation over the dominating variables of the list case

The list case of Section 6 compares, at the stage `k` (prime `q_k`), the expectation of a cost of the
dominating variables `Y_i` of the previous positions `i = 3, …, k - 1` (Section 4.2, equation (4.2)
of the paper, `CertStep.lawPt`) with three quantities of the list program:

* the binary cost `ListProg.stageCost`, an expectation over the success indicators
  `I_i = 1[Y_i ≥ 1]` with roles (`ListProg.bexp`);
* the masses `ListProg.fLaw` of `J' = ∑ Y_i` (iterated convolutions of `lawPt`);
* the masses `ListProg.bLaw` of `T = ∑ I_i` (iterated binary convolutions).

This file fixes the probability model and proves these three identifications.

## The model

`EY π B P f y` is the expectation of `f` when the coordinates `i ∈ P` (a list of positions) of the
vector `y` are replaced by independent values `b < B` with probabilities `π i b`. In the intended use
`π i` is the law of `Y_i` truncated at a level `R ≥ L` (mass beyond `R` moved to `R`, as in
`GridCase.lawY`, which is what the comparison of Section 4 provides when the exponents of the slice
are at most `2^R - 1`), with `B = R + 1`; only the following is used:

* `π i b ≥ 0` and `∑_{b < B} π i b = 1`;
* `π i b = lawPt(q_i, P_i, d_i)(b)` for `b < L` (`L` the truncation of the certificate).

## Results

* `EY_congr`, `EY_add`, `EY_mul`, `EY_sub`, `EY_mono`, `EY_const`: elementary properties.
* `EY_perm`: the order of the positions does not matter.
* `EY_bexp`: for `f` depending only on the numbers of successful centres, leaves and ordinary
  positions, `EY = bexp (posList P prob ρ) G` with `prob i = 1 - π i 0`.
* `EY_jsum_fLaw`: `EY[g(J')] = ∑_{j < L} fLaw_j g(j)` when `g` vanishes from `L` on.
* `EY_tcnt_bLaw`: `EY[g(T)] = ∑_{j < L} bLaw_j g(j)` when `g` vanishes from `L` on.

Downstream: `NDCS/ListMathStage.lean` takes expectations of the pointwise inequalities of
`NDCS/ListMathCount.lean` and identifies each term with a quantity bounded by `ListProg.dp_sound`,
`ListProg.deltaRun_sound` or `ListProg.fifthRun_sound`.
-/
import NDCS.ListProgCorr

namespace NDCS

namespace ListMath

open Finset ListProg CertStep

/-! ### The expectation -/

/-- Expectation over the independent coordinates in `P`, with values `b < B` of probability
`π i b`. -/
noncomputable def EY (π : ℕ → ℕ → ℝ) (B : ℕ) : List ℕ → ((ℕ → ℕ) → ℝ) → (ℕ → ℕ) → ℝ
  | [], f, y => f y
  | i :: P, f, y => ∑ b ∈ range B, π i b * EY π B P f (Function.update y i b)

section basic

variable (π : ℕ → ℕ → ℝ) (B : ℕ)

theorem EY_cons (i : ℕ) (P : List ℕ) (f : (ℕ → ℕ) → ℝ) (y : ℕ → ℕ) :
    EY π B (i :: P) f y = ∑ b ∈ range B, π i b * EY π B P f (Function.update y i b) := rfl

/-- Only the values of `f` at vectors agreeing with `y` outside `P` matter. -/
theorem EY_congr : ∀ (P : List ℕ) (f g : (ℕ → ℕ) → ℝ) (y : ℕ → ℕ),
    (∀ z : ℕ → ℕ, (∀ j, j ∉ P → z j = y j) → f z = g z) → EY π B P f y = EY π B P g y
  | [], f, g, y, h => h y fun _ _ => rfl
  | i :: P, f, g, y, h => by
    simp only [EY]
    apply sum_congr rfl
    intro b _
    congr 1
    apply EY_congr P f g
    intro z hz
    apply h z
    intro j hj
    have hji : j ≠ i := fun e => hj (e ▸ List.mem_cons_self ..)
    have hjP : j ∉ P := fun e => hj (List.mem_cons_of_mem _ e)
    rw [hz j hjP, Function.update_of_ne hji]

theorem EY_add : ∀ (P : List ℕ) (f g : (ℕ → ℕ) → ℝ) (y : ℕ → ℕ),
    EY π B P (fun z => f z + g z) y = EY π B P f y + EY π B P g y
  | [], _, _, _ => rfl
  | i :: P, f, g, y => by
    simp only [EY, EY_add P f g, mul_add, sum_add_distrib]

theorem EY_mul (c : ℝ) : ∀ (P : List ℕ) (f : (ℕ → ℕ) → ℝ) (y : ℕ → ℕ),
    EY π B P (fun z => c * f z) y = c * EY π B P f y
  | [], _, _ => rfl
  | i :: P, f, y => by
    simp only [EY, EY_mul c P f, mul_sum]
    apply sum_congr rfl; intro b _; ring

theorem EY_sub (P : List ℕ) (f g : (ℕ → ℕ) → ℝ) (y : ℕ → ℕ) :
    EY π B P (fun z => f z - g z) y = EY π B P f y - EY π B P g y := by
  have h := EY_add π B P f (fun z => (-1) * g z) y
  rw [EY_mul] at h
  rw [show (fun z => f z - g z) = fun z => f z + (-1) * g z by funext z; ring, h]
  ring

theorem EY_mono (hπ : ∀ i b, 0 ≤ π i b) : ∀ (P : List ℕ) (f g : (ℕ → ℕ) → ℝ),
    (∀ z, f z ≤ g z) → ∀ y, EY π B P f y ≤ EY π B P g y
  | [], _, _, h, y => h y
  | i :: P, f, g, h, y => by
    simp only [EY]
    exact sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (EY_mono hπ P f g h _) (hπ i b)

theorem EY_const (hsum : ∀ i, ∑ b ∈ range B, π i b = 1) (c : ℝ) :
    ∀ (P : List ℕ) (y : ℕ → ℕ), EY π B P (fun _ => c) y = c
  | [], _ => rfl
  | i :: P, y => by
    simp only [EY, EY_const hsum c P, ← sum_mul, hsum i, one_mul]

/-- **The order of the positions does not matter.** -/
theorem EY_perm {P P' : List ℕ} (h : P.Perm P') (hnd : P.Nodup) :
    ∀ f y, EY π B P f y = EY π B P' f y := by
  induction h with
  | nil => intro f y; rfl
  | cons x _ ih =>
    intro f y
    simp only [EY]
    apply sum_congr rfl
    intro b _
    rw [ih (List.nodup_cons.1 hnd).2]
  | swap x x' l =>
    intro f y
    have hne : x ≠ x' := by
      have := (List.nodup_cons.1 hnd).1
      exact fun e => this (e ▸ List.mem_cons_self ..)
    simp only [EY, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro c _
    rw [Function.update_comm hne]
    ring
  | trans h1 _ ih1 ih2 =>
    intro f y
    rw [ih1 hnd, ih2 (h1.nodup_iff.1 hnd)]

end basic

/-! ### Functions of the success indicators -/

/-- The number of successful positions of role `r` in `P`. -/
def cntRole (ρ : ℕ → Role) (r : Role) (P : List ℕ) (z : ℕ → ℕ) : ℕ :=
  P.countP fun i => decide (ρ i = r ∧ 1 ≤ z i)

theorem cntRole_cons (ρ : ℕ → Role) (r : Role) (i : ℕ) (P : List ℕ) (z : ℕ → ℕ) :
    cntRole ρ r (i :: P) z = cntRole ρ r P z + if ρ i = r ∧ 1 ≤ z i then 1 else 0 := by
  unfold cntRole
  rw [List.countP_cons]
  simp

theorem cntRole_congr (ρ : ℕ → Role) (r : Role) (P : List ℕ) (z z' : ℕ → ℕ)
    (h : ∀ j ∈ P, z j = z' j) : cntRole ρ r P z = cntRole ρ r P z' := by
  unfold cntRole
  exact List.countP_congr fun i hi => by rw [h i hi]

/-- **Expectations of functions of the indicators are `bexp`.** -/
theorem EY_bexp (π : ℕ → ℕ → ℝ) (B : ℕ) (hB : 1 ≤ B) (prob : ℕ → ℝ) (ρ : ℕ → Role) :
    ∀ (P : List ℕ), P.Nodup → (∀ i ∈ P, ∑ b ∈ range B, π i b = 1) →
      (∀ i ∈ P, π i 0 = 1 - prob i) → ∀ (G : Cost3) (y : ℕ → ℕ),
      EY π B P (fun z => G (cntRole ρ .centre P z) (cntRole ρ .leaf P z) (cntRole ρ .ord P z)) y =
        bexp (posList P prob ρ) G
  | [], _, _, _, G, y => by simp [EY, cntRole, posList, bexp_nil]
  | i :: P, hnd, hsum, h0, G, y => by
    have hiP : i ∉ P := (List.nodup_cons.1 hnd).1
    simp only [EY]
    -- inside, the coordinate `i` is fixed at `b`
    have hin : ∀ b ∈ range B,
        EY π B P (fun z => G (cntRole ρ .centre (i :: P) z) (cntRole ρ .leaf (i :: P) z)
          (cntRole ρ .ord (i :: P) z)) (Function.update y i b) =
        bexp (posList P prob ρ) (if 1 ≤ b then (ρ i).shift G else G) := by
      intro b _
      rw [← EY_bexp π B hB prob ρ P (List.nodup_cons.1 hnd).2
        (fun j hj => hsum j (List.mem_cons_of_mem _ hj))
        (fun j hj => h0 j (List.mem_cons_of_mem _ hj))
        (if 1 ≤ b then (ρ i).shift G else G) (Function.update y i b)]
      apply EY_congr
      intro z hz
      have hzi : z i = b := by rw [hz i hiP, Function.update_self]
      simp only [cntRole_cons, hzi]
      by_cases hb : 1 ≤ b
      · rw [if_pos hb]
        cases hρ : ρ i <;> simp [Role.shift, hb]
      · rw [if_neg hb]
        simp [hb]
    rw [sum_congr rfl fun b hb => by rw [hin b hb]]
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    rw [sum_range_succ']
    simp only [show ∀ b : ℕ, (1 ≤ b + 1) = True from fun b => by simp, if_true,
      show ¬ (1 ≤ 0) from by omega, if_false, ← sum_mul]
    have hs := hsum i (List.mem_cons_self ..)
    rw [sum_range_succ'] at hs
    have hp : ∑ b ∈ range B', π i (b + 1) = prob i := by
      have := h0 i (List.mem_cons_self ..); linarith
    simp only [posList, List.map_cons, bexp_cons]
    rw [hp, h0 i (List.mem_cons_self ..)]
    ring

/-! ### The law of `J' = ∑ Y_i` -/

/-- Iterated convolution of the laws along the list. -/
noncomputable def massL (π : ℕ → ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [] => ListProg.delta0
  | i :: P => conv (π i) (massL π P)

/-- Summing a convolution against `G` (as `GridCase.conv_sum`). -/
theorem conv_sum' (p m G : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, conv p m n * G n = ∑ y ∈ range N, p y * ∑ j ∈ range (N - y), m j * G (y + j) := by
  unfold conv
  simp only [sum_mul]
  rw [range_eq_Ico]
  have : ∀ n ∈ Ico 0 N, ∑ i ∈ range (n + 1), p i * m (n - i) * G n =
      ∑ i ∈ Ico 0 (n + 1), p i * m (n - i) * G n := fun n _ => by rw [range_eq_Ico]
  rw [sum_congr rfl this, ← sum_Ico_Ico_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_Ico_eq_sum_range, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [show y + j - y = j by omega]
  ring

/-- **Expectations of functions of `J'`.** If `g` vanishes from `L` on and `L ≤ B`,
`EY[g(∑_{i ∈ P} y_i)] = ∑_{j < L} massL_j g(j)`. -/
theorem EY_jsum (π : ℕ → ℕ → ℝ) (B L : ℕ) (hLB : L ≤ B) :
    ∀ (P : List ℕ), P.Nodup → ∀ (g : ℕ → ℝ), (∀ j, L ≤ j → g j = 0) → ∀ y : ℕ → ℕ,
      EY π B P (fun z => g (P.map z).sum) y = ∑ j ∈ range L, massL π P j * g j
  | [], _, g, hg, y => by
    simp only [EY, List.map_nil, List.sum_nil, massL]
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0; simp [hg 0 le_rfl]
    · rw [← Finset.add_sum_erase _ _ (mem_range.2 h0)]
      rw [Finset.sum_eq_zero (fun j hj => by simp [ListProg.delta0, (mem_erase.1 hj).1])]
      simp [ListProg.delta0]
  | i :: P, hnd, g, hg, y => by
    have hiP : i ∉ P := (List.nodup_cons.1 hnd).1
    simp only [EY]
    have hin : ∀ b ∈ range B, EY π B P (fun z => g ((i :: P).map z).sum) (Function.update y i b) =
        ∑ j ∈ range L, massL π P j * g (b + j) := by
      intro b _
      rw [← EY_jsum π B L hLB P (List.nodup_cons.1 hnd).2 (fun j => g (b + j))
        (fun j hj => hg _ (by omega)) (Function.update y i b)]
      apply EY_congr
      intro z hz
      have hzi : z i = b := by rw [hz i hiP, Function.update_self]
      simp [hzi]
    rw [sum_congr rfl fun b hb => by rw [hin b hb]]
    simp only [massL]
    rw [conv_sum' (π i) (massL π P) g L]
    -- split the outer sum at `L`
    rw [← sum_range_add_sum_Ico _ hLB]
    rw [sum_eq_zero (s := Ico L B) (fun b hb => by
      rw [sum_eq_zero (fun j _ => by rw [hg _ (by have := (mem_Ico.1 hb).1; omega), mul_zero]),
        mul_zero]), add_zero]
    apply sum_congr rfl
    intro b hb
    congr 1
    have hb' := mem_range.1 hb
    rw [← sum_range_add_sum_Ico _ (show L - b ≤ L by omega)]
    rw [sum_eq_zero (s := Ico (L - b) L) (fun j hj => by
      rw [hg _ (by have := (mem_Ico.1 hj).1; omega), mul_zero]), add_zero]

/-- The positions `a, …, a + n - 1`, the latest first. -/
def revPos (a n : ℕ) : List ℕ := (List.range' a n).reverse

theorem revPos_succ (a n : ℕ) : revPos a (n + 1) = (a + n) :: revPos a n := by
  unfold revPos
  rw [List.range'_concat, List.reverse_append]
  simp

theorem revPos_nodup (a n : ℕ) : (revPos a n).Nodup :=
  List.nodup_reverse.2 (List.nodup_range' ..)

theorem mem_revPos {a n i : ℕ} : i ∈ revPos a n ↔ a ≤ i ∧ i < a + n := by
  simp [revPos, List.mem_range'_1]

/-- Below `L`, the iterated convolution of the truncated laws is `fLaw`. -/
theorem massL_fLaw (π : ℕ → ℕ → ℝ) (qs0 T : List ℕ) (L a : ℕ)
    (hlow : ∀ i b, b < L → π i b = lawPt (qAt qs0 i) (PAt qs0 i) (dAt qs0 T i) b) :
    ∀ n j, j < L → massL π (revPos a n) j = fLaw qs0 T a n j
  | 0, j, _ => by simp [revPos, massL, fLaw]
  | n + 1, j, hj => by
    rw [revPos_succ]
    simp only [massL, fLaw, conv]
    apply sum_congr rfl
    intro b hb
    have hb' := mem_range.1 hb
    rw [hlow _ b (by omega), massL_fLaw π qs0 T L a hlow n (j - b) (by omega)]

/-- **Expectations of functions of `J'`, with the certificate's law `fLaw`.** -/
theorem EY_jsum_fLaw (π : ℕ → ℕ → ℝ) (B L : ℕ) (hLB : L ≤ B) (qs0 T : List ℕ) (a n : ℕ)
    (hlow : ∀ i b, b < L → π i b = lawPt (qAt qs0 i) (PAt qs0 i) (dAt qs0 T i) b)
    (g : ℕ → ℝ) (hg : ∀ j, L ≤ j → g j = 0) (y : ℕ → ℕ) :
    EY π B (revPos a n) (fun z => g ((revPos a n).map z).sum) y =
      ∑ j ∈ range L, fLaw qs0 T a n j * g j := by
  rw [EY_jsum π B L hLB _ (revPos_nodup a n) g hg y]
  apply sum_congr rfl
  intro j hj
  rw [massL_fLaw π qs0 T L a hlow n j (mem_range.1 hj)]

/-! ### The law of `T = ∑ I_i` -/

/-- The number of successful positions. -/
def tL (P : List ℕ) (z : ℕ → ℕ) : ℕ := P.countP fun i => decide (1 ≤ z i)

theorem tL_eq_cnt (P : List ℕ) (z : ℕ → ℕ) : tL P z = cntRole (fun _ => .ord) .ord P z := by
  unfold tL cntRole; simp

theorem cnt_ord_other (P : List ℕ) (z : ℕ → ℕ) (r : Role) (hr : r ≠ .ord) :
    cntRole (fun _ => .ord) r P z = 0 := by
  unfold cntRole
  rw [List.countP_eq_zero]
  intro i _
  simp [Ne.symm hr]

theorem lawR_bLaw (qs0 T : List ℕ) (a : ℕ) :
    ∀ n, lawR ((revPos a n).map (probAt qs0 T)) = bLaw qs0 T a n
  | 0 => by simp [revPos, lawR, bLaw]
  | n + 1 => by
    rw [revPos_succ, List.map_cons]
    simp only [lawR, bLaw]
    rw [lawR_bLaw qs0 T a n]

/-- **Expectations of functions of `T`, with the certificate's law `bLaw`.** -/
theorem EY_tcnt_bLaw (π : ℕ → ℕ → ℝ) (B L : ℕ) (hB : 1 ≤ B) (qs0 T : List ℕ) (a n : ℕ)
    (hsum : ∀ i ∈ revPos a n, ∑ b ∈ range B, π i b = 1)
    (h0 : ∀ i ∈ revPos a n, π i 0 = 1 - probAt qs0 T i)
    (g : ℕ → ℝ) (hg : ∀ j, L ≤ j → g j = 0) (y : ℕ → ℕ) :
    EY π B (revPos a n) (fun z => g (tL (revPos a n) z)) y =
      ∑ j ∈ range L, bLaw qs0 T a n j * g j := by
  have h := EY_bexp π B hB (probAt qs0 T) (fun _ => .ord) (revPos a n) (revPos_nodup a n) hsum h0
    (fun _ _ j => g j) y
  simp only at h
  rw [← lawR_bLaw, ← bexp_ord _ (fun _ _ j => g j) L (fun j hj => hg j hj)]
  have hp : posList (revPos a n) (probAt qs0 T) (fun _ => .ord) =
      ordList ((revPos a n).map (probAt qs0 T)) := by
    simp [posList, ordList]
  rw [← hp, ← h]
  apply EY_congr
  intro z _
  rw [tL_eq_cnt]

/-- The positions `before k` in reverse order. -/
theorem before_perm (k : ℕ) : (before k).Perm (revPos 3 (k - 3)) := by
  unfold before revPos
  exact (List.reverse_perm _).symm

/-- The positions `before k` from `4` on (position `3`, the prime `5`, removed). -/
theorem before_eq_cons (k : ℕ) (hk : 4 ≤ k) : before k = 3 :: List.range' 4 (k - 4) := by
  unfold before
  rw [show k - 3 = (k - 4) + 1 by omega, List.range'_succ]

end ListMath

end NDCS
