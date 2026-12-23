/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 5 (`eq:sat`): the saturated stage bound in the aligned space

The paper (Section 5): *For `q ∉ Q`, conditional on centre success let `i` count previous binary
successes in `Q` and `j` those outside it. Relative to the full count deduct at least
`min{(2(1+m)2^{i+j} - t)₊, 2m 2^j} / D_q`. All `2^j` outside-only selections are forbidden in the
centred part.*

This file provides links (b) and (c) of `NDCS/GridSatDeduction.lean` at the level of one stage of
the grid glue `NDCS/GridCase.lean`.

## Main results

* (b) `Ex_cnt_pexp`: in the expectation `Ex` over independent coordinates (`NDCS/Majorize.lean`),
  any function of the numbers of successes (value `≥ θ_i`) in and outside `Q` has expectation
  `pexp G L` (`NDCS/SatInstExchange.lean`) with the success probabilities of the coordinates. For the
  aligned variables `X_i` of Section 4.1 (law `lawX (uTail q e δ)`, values `1 + X_i`, success
  `X_i ≥ 1`) the success probability is exactly `a_i = 1/(q_i(1-δ_i))` when `e_i ≥ 1`
  (`posList_eq_satList`): the binary laws used by `GridSat.satDed` are the laws of the binary
  successes of the aligned variables.
* (c) `phi_sat_le`: pointwise, if the count `C` of the active keys satisfies
  `C ≤ F - m 2^j` and `F ≥ (1+m) 2^{i+j}`, then `φ_q(C) ≤ φ_q(F) - cmin t m i j / D_q`
  (`GridSat.phi_sub_eq`); `prod_one_add_ge` gives `∏ (1 + β_i) ≥ 2^{#{β_i ≥ 1}}`, and
  `GridSat.sat_count` gives the forbidden count `2^j` from the saturation (`sat_forces_divisor_fam`).
* `stage_le_sat` (**one stage, saturated**): the analogue of `GridCase.stage_le_gen` in which the
  pointwise bound of the count is `φ(count) ≤ Φ(H, ∏(1+β)) - Ψ(I, i(β), j(β))`; the conclusion is
  `rep_k / (1 - δ_k) ≤ E_I [E_Y Φ(I, ∏ 2^{Y}) - pexp (Ψ I) (satList …)]`: the full part is majorized
  as in the grid cases and the deduction is the exact expectation over the binary successes of the
  aligned variables.
* `sat_criterion`: summing over the stages, a covering family on a grid slice satisfying
  `GridCase.GridHyp` and these per-stage saturated count bounds forces
  `1 ≤ coreMass + ∑_k E_I [E_Y Φ_k(I, 2^{J'}) - pexp (Ψ_k I) (satList … k)]`.
* `phi_count_sat`: the per-stage count bound in the form `hcnt` of `stage_le_sat` for
  `Φ = φ_q(H(I) x)` and the deduction `Ψ = I_c · [q ∉ Q] · cmin / D_q` of a single centre `c`
  (`m` lists centred at `c`), from the count `≤ H(βc) ∏(1+β) - βc_c [q ∉ Q] m 2^j`.

What is *not* done here: the derivation of that count from a concrete slice (it is `GridSat.sat_count`
per centred list, plus the uncentred part, at the keys of `GridCase.GridHyp.count`), and the
translation of `sat_criterion` into the certificate form `GridSat.satFull - qDed` (as
`NDCS/GridBridge.lean` does for `GridRun.exactCapOn`); see `NDCS/SatInstChain.lean`.
-/
import NDCS.SatInstExchange
import NDCS.GridCase

namespace NDCS

namespace SatInst

open Finset Slice GridCase

/-! ### (b) Binary successes of independent coordinates -/

/-- The number of coordinates `i < K` on the side `side` of `Q` whose value is at least `θ_i`. -/
noncomputable def cntS (Q : ℕ → Bool) (θ : ℕ → ℝ) (side : Bool) (K : ℕ) (v : ℕ → ℝ) : ℕ :=
  ∑ i ∈ range K, if Q i = side ∧ θ i ≤ v i then 1 else 0

/-- The success probability of coordinate `i`. -/
noncomputable def psucc (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ) (θ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ b ∈ range (B i), if θ i ≤ val i b then π i b else 0

/-- The positions of the coordinates `K - 1, …, 0`. -/
noncomputable def posList (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ) (θ : ℕ → ℝ)
    (Q : ℕ → Bool) : ℕ → List (ℝ × Bool)
  | 0 => []
  | K + 1 => (psucc π B val θ K, Q K) :: posList π B val θ Q K

theorem cntS_update (Q : ℕ → Bool) (θ : ℕ → ℝ) (side : Bool) (K : ℕ) (w : ℕ → ℝ) (x : ℝ) :
    cntS Q θ side (K + 1) (Function.update w K x) =
      cntS Q θ side K w + (if Q K = side ∧ θ K ≤ x then 1 else 0) := by
  unfold cntS
  rw [sum_range_succ, Function.update_self]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (by simp at hi; omega)]

theorem G_update (G : ℕ → ℕ → ℝ) (Q : ℕ → Bool) (θ : ℕ → ℝ) (K : ℕ) (w : ℕ → ℝ) (x : ℝ) :
    G (cntS Q θ true (K + 1) (Function.update w K x))
        (cntS Q θ false (K + 1) (Function.update w K x)) =
      (if θ K ≤ x then sh (Q K) G else G) (cntS Q θ true K w) (cntS Q θ false K w) := by
  rw [cntS_update, cntS_update]
  by_cases hx : θ K ≤ x
  · rw [if_pos hx]
    cases hQ : Q K <;> simp [sh, hx]
  · rw [if_neg hx]; simp [hx]

/-- **(b) Functions of the success counts.** If every coordinate law has total mass one, the
expectation of `G(#successes in Q, #successes outside Q)` over the independent coordinates
`0, …, K-1` is `pexp G` of their success probabilities. -/
theorem Ex_cnt_pexp (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ) (θ : ℕ → ℝ) (Q : ℕ → Bool)
    (h1 : ∀ i, ∑ b ∈ range (B i), π i b = 1) :
    ∀ (K : ℕ) (G : ℕ → ℕ → ℝ) (v : ℕ → ℝ),
      Ex π B val K (fun w => G (cntS Q θ true K w) (cntS Q θ false K w)) v =
        pexp G (posList π B val θ Q K)
  | 0, G, v => by simp [Ex, cntS, posList, pexp]
  | K + 1, G, v => by
    simp only [Ex]
    have hb : ∀ b ∈ range (B K), π K b *
        Ex π B val K (fun w => G (cntS Q θ true (K + 1) w) (cntS Q θ false (K + 1) w))
          (Function.update v K (val K b)) =
        (if θ K ≤ val K b then π K b else 0) * pexp (sh (Q K) G) (posList π B val θ Q K) +
          (π K b - (if θ K ≤ val K b then π K b else 0)) * pexp G (posList π B val θ Q K) := by
      intro b _
      rw [Ex_update π B val _ K (val K b) K le_rfl v]
      simp only [G_update]
      by_cases hx : θ K ≤ val K b
      · simp only [if_pos hx]
        rw [Ex_cnt_pexp π B val θ Q h1 K (sh (Q K) G) v]; ring
      · simp only [if_neg hx]
        rw [Ex_cnt_pexp π B val θ Q h1 K G v]; ring
    rw [sum_congr rfl hb, sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, h1 K]
    simp only [posList, pexp_cons, psucc]
    ring

/-- `Ex` of a difference. -/
theorem Ex_sub (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ) :
    ∀ K (f g : (ℕ → ℝ) → ℝ) v, Ex π B val K (fun w => f w - g w) v =
      Ex π B val K f v - Ex π B val K g v
  | 0, _, _, _ => rfl
  | K + 1, f, g, v => by simp only [Ex, Ex_sub π B val K f g, mul_sub, sum_sub_distrib]

/-- The replacement law has total mass one. -/
theorem lawX_tail_total (a : ℝ) (q e : ℕ) :
    ∑ b ∈ range (e + 1), (tailU a q e b - tailU a q e (b + 1)) = 1 := by
  rw [sum_range_sub', tailU_zero, tailU_top, sub_zero]

/-- The replacement variable succeeds (`X ≥ 1`, value `1 + X ≥ 2`) with probability `a`. -/
theorem lawX_tail_succ (a : ℝ) (q e : ℕ) (he : 1 ≤ e) :
    ∑ b ∈ range (e + 1), (if (2 : ℝ) ≤ 1 + (b : ℝ) then tailU a q e b - tailU a q e (b + 1)
      else 0) = a := by
  rw [sum_range_succ']
  have h0 : ¬ (2 : ℝ) ≤ 1 + ((0 : ℕ) : ℝ) := by norm_num
  rw [if_neg h0, add_zero]
  have hs : ∀ b ∈ range e, (if (2 : ℝ) ≤ 1 + ((b + 1 : ℕ) : ℝ) then
      tailU a q e (b + 1) - tailU a q e (b + 1 + 1) else 0) =
      tailU a q e (b + 1) - tailU a q e (b + 1 + 1) := by
    intro b _
    rw [if_pos (by push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)])]
  rw [sum_congr rfl hs, sum_range_sub' (fun b => tailU a q e (b + 1)), tailU_top]
  simp only [tailU]
  rw [if_neg (by omega), if_pos he]
  simp

/-- The binary positions of the stages `k - 1, …, 0` with the probabilities `a_i`. -/
noncomputable def satList (q : ℕ → ℕ) (δ : ℕ → ℝ) (Q : ℕ → Bool) : ℕ → List (ℝ × Bool)
  | 0 => []
  | k + 1 => (aq q δ k, Q k) :: satList q δ Q k

/-- **(b) The aligned binary successes have the probabilities `a_i`.** -/
theorem posList_eq_satList (q e : ℕ → ℕ) (δ : ℕ → ℝ) (Q : ℕ → Bool) (he : ∀ i, 1 ≤ e i) :
    ∀ k, posList (lawX (uTail q e δ)) (fun i => e i + 1) (fun _ b => 1 + (b : ℝ)) (fun _ => 2) Q k =
      satList q δ Q k
  | 0 => rfl
  | k + 1 => by
    simp only [posList, satList, posList_eq_satList q e δ Q he k]
    congr 2
    unfold psucc lawX uTail
    exact lawX_tail_succ _ _ _ (he k)

/-! ### (c) The saturated stage bound, pointwise -/

/-- `∏_{i<k} (1 + β_i) ≥ 2^{#{i < k : β_i ≥ 1}}`. -/
theorem prod_one_add_ge (β : ℕ → ℕ) : ∀ k,
    (2 : ℝ) ^ (∑ i ∈ range k, if 1 ≤ β i then 1 else 0) ≤ ∏ i ∈ range k, (1 + (β i : ℝ))
  | 0 => by simp
  | k + 1 => by
    rw [sum_range_succ, prod_range_succ, pow_add]
    have ih := prod_one_add_ge β k
    have h0 : (0 : ℝ) ≤ 2 ^ (∑ i ∈ range k, if 1 ≤ β i then 1 else 0) := by positivity
    split_ifs with hb
    · have : (2 : ℝ) ≤ 1 + (β k : ℝ) := by
        have : (1 : ℝ) ≤ β k := by exact_mod_cast hb
        linarith
      rw [pow_one]
      exact mul_le_mul ih this (by norm_num) (le_trans h0 ih)
    · rw [pow_zero, mul_one]
      have : (1 : ℝ) ≤ 1 + (β k : ℝ) := by linarith [(Nat.cast_nonneg (β k) : (0 : ℝ) ≤ β k)]
      calc (2 : ℝ) ^ (∑ i ∈ range k, if 1 ≤ β i then 1 else 0)
          ≤ ∏ i ∈ range k, (1 + (β i : ℝ)) := ih
        _ = (∏ i ∈ range k, (1 + (β i : ℝ))) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left this (le_trans h0 ih)

/-- **(c) The deduction of `eq:sat`, pointwise.** If the count `C` of active keys is at most the full
count `F` minus the `m 2^j` forbidden outside-only selections, and `F ≥ (1+m) 2^{i+j}`, then
`φ_q(C) ≤ φ_q(F) - cmin t m i j / (2P - t)`. -/
theorem phi_sat_le (P t : ℕ) (hd : 0 < 2 * (P : ℝ) - t) (m i j : ℕ) (C F : ℝ)
    (hC : C ≤ F - m * 2 ^ j) (hF : (1 + m : ℝ) * 2 ^ (i + j) ≤ F) :
    phi P t C ≤ phi P t F - GridSat.cmin t m i j / (2 * P - t) := by
  have h1 := phi_mono (P : ℝ) t hd hC
  have h2 := GridSat.phi_sub_eq (P : ℝ) t F (m * 2 ^ j) (by positivity)
  have h3 : GridSat.cmin t m i j ≤ min (pos (2 * F - t)) (2 * (m * 2 ^ j)) := by
    unfold GridSat.cmin
    refine min_le_min (GridSat.pos_mono (by linarith)) (le_of_eq (by ring))
  have h4 := div_le_div_of_nonneg_right h3 hd.le
  linarith

/-- The number of stages `i < k` on the side `side` of `Q` with `β_i ≥ 1`. -/
def nSucc (Q : ℕ → Bool) (side : Bool) (k : ℕ) (β : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range k, if Q i = side ∧ 1 ≤ β i then 1 else 0

theorem nSucc_add (Q : ℕ → Bool) (k : ℕ) (β : ℕ → ℕ) :
    nSucc Q true k β + nSucc Q false k β = ∑ i ∈ range k, if 1 ≤ β i then 1 else 0 := by
  unfold nSucc
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases Q i <;> by_cases h : 1 ≤ β i <;> simp [h]

/-- **(c) The count bound of a single centre in the form of `stage_le_sat`.** Let `c` be the core
position of the centre, `m` the number of lists centred there, `Q` the stages of `Q`. If the number
of active keys is at most `H(βc) ∏(1+β) - βc_c [q_k ∉ Q] m 2^j` and `H(βc) ≥ 1 + m` when the centre
succeeds, then `φ(count) ≤ φ(H ∏(1+β)) - βc_c [q_k ∉ Q] cmin(i, j) / (2P - t)`. -/
theorem phi_count_sat (P t : ℕ) (hd : 0 < 2 * (P : ℝ) - t) (m : ℕ) (Q : ℕ → Bool) (k : ℕ)
    (β : ℕ → ℕ) (Ic0 H C : ℝ) (hI : Ic0 = 0 ∨ Ic0 = 1) (hH : Ic0 = 1 → (1 + m : ℝ) ≤ H)
    (hH0 : 0 ≤ H)
    (hC : C ≤ H * ∏ i ∈ range k, (1 + (β i : ℝ)) -
      Ic0 * (if Q k then 0 else (m : ℝ) * 2 ^ nSucc Q false k β)) :
    phi P t C ≤ phi P t (H * ∏ i ∈ range k, (1 + (β i : ℝ))) -
      Ic0 * (if Q k then 0 else
        GridSat.cmin t m (nSucc Q true k β) (nSucc Q false k β) / (2 * P - t)) := by
  rcases hI with h0 | h1
  · subst h0; simp only [zero_mul, sub_zero] at hC ⊢; exact phi_mono _ _ hd hC
  · subst h1
    cases hQ : Q k
    · simp only [hQ, Bool.false_eq_true, if_false, one_mul] at hC ⊢
      apply phi_sat_le P t hd m _ _ C _ hC
      have hp := prod_one_add_ge β k
      rw [← nSucc_add Q k β] at hp
      have hm : (0 : ℝ) ≤ 1 + m := by positivity
      calc (1 + m : ℝ) * 2 ^ (nSucc Q true k β + nSucc Q false k β)
          ≤ H * 2 ^ (nSucc Q true k β + nSucc Q false k β) :=
            mul_le_mul_of_nonneg_right (hH rfl) (by positivity)
        _ ≤ H * ∏ i ∈ range k, (1 + (β i : ℝ)) := mul_le_mul_of_nonneg_left hp hH0
    · simp only [hQ, if_true, mul_zero, sub_zero] at hC ⊢
      exact phi_mono _ _ hd hC

/-! ### One saturated stage of the grid glue -/

section hyp

variable {ι : Type*} {κ : Type*} [DecidableEq κ]
variable {Rc : ℕ → Type} [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)] [∀ i, Nonempty (Rc i)]
variable {Y : ℕ → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]
variable {nC K : ℕ} {I : Finset ι} {cls : ι → SClass (Space Unit Rc nC) Y}
variable {q e P t R : ℕ → ℕ} {key : ι → κ} {Acore : ι → (i : ℕ) → Finset (Rc i)}
variable {cpart : ι → Finset ℕ} {parts : Finset (Finset ℕ)} {mult : Finset ℕ → ℕ}

set_option linter.unusedSectionVars false

theorem cntS_fill (Q : ℕ → Bool) (side : Bool) (k : ℕ) (β : ℕ → ℕ) :
    cntS Q (fun _ => 2) side k (fillv (fun _ b => 1 + (b : ℝ)) β k (fun _ => 1)) =
      nSucc Q side k β := by
  unfold cntS nSucc
  apply sum_congr rfl
  intro i hi
  rw [fillv_lt _ _ _ _ (mem_range.1 hi)]
  have : ((2 : ℝ) ≤ 1 + (β i : ℝ)) ↔ 1 ≤ β i := by
    constructor
    · intro h; have : (1 : ℝ) ≤ β i := by linarith
      exact_mod_cast this
    · intro h; have : (1 : ℝ) ≤ β i := by exact_mod_cast h
      linarith
  simp only [this]

open Classical in
/-- **One saturated stage.** As `GridCase.stage_le_gen`, but the pointwise bound of the count may
subtract a deduction `Ψ(I, i, j)` depending on the numbers `i`, `j` of stages `< k` in and outside `Q`
with `β ≥ 1` (`hcnt`). Then the aligned stage term is at most
`E_I [E_Y Φ(I, ∏ 2^{Y_i}) - pexp (Ψ I) (satList q δ Q k)]`: the expectation of the deduction is
taken over the independent binary successes of the aligned variables, with probabilities `a_i`. -/
theorem stage_le_sat (h : GridHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult) (k : ℕ)
    (he : ∀ i, 1 ≤ e i) (Q : ℕ → Bool)
    (Φ : (ℕ → ℝ) → ℝ → ℝ) (Ψ : (ℕ → ℝ) → ℕ → ℕ → ℝ)
    (hΦcongr : ∀ I I' : ℕ → ℝ, (∀ c < nC, I c = I' c) → Φ I = Φ I')
    (hΨcongr : ∀ I I' : ℕ → ℝ, (∀ c < nC, I c = I' c) → Ψ I = Ψ I')
    (hΦchord : ∀ I : ℕ → ℝ, (∀ c, 0 ≤ I c) → ∀ a : ℝ, 0 ≤ a → ∀ hi : ℝ,
      ChordMono (fun x => Φ I (a * x)) 1 hi)
    (hcnt : ∀ βc β : ℕ → ℕ, (∀ c, βc c ≤ 1) →
      phi (P k) (t k) ((((I.filter fun l => (cls l).stage = some k).filter fun l =>
        (∀ i < k, (cls l).d i ≤ β i) ∧ ∀ c ∈ cpart l, 1 ≤ βc c).image key).card : ℝ) ≤
      Φ (fun c => (βc c : ℝ)) (∏ i ∈ range k, (1 + (β i : ℝ))) -
        Ψ (fun c => (βc c : ℝ)) (nSucc Q true k β) (nSucc Q false k β)) :
    rep (mu (mCore Rc nC) (coverAt I cls) (deltaS P t)) (uTail q e (deltaS P t)) (fun i => e i + 1)
        (I.filter (fun l => (cls l).stage = some k)) (fun l => ind (cls l).F)
        (fun l => effD (cls l)) (deltaS P t k) k ({()} : Finset Unit) (fun _ => 1)
        (fun _ l => 1 / (q k : ℝ) ^ (cls l).d k) / (1 - deltaS P t k) ≤
      Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) nC
        (fun I => Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
          (fun v => Φ I (∏ i ∈ range k, v i)) (fun _ => 1) -
          pexp (Ψ I) (satList q (deltaS P t) Q k)) (fun _ => 0) := by
  set δ := deltaS P t
  set s := I.filter (fun l => (cls l).stage = some k)
  set w : ι → ℝ := fun l => 1 / (q k : ℝ) ^ (cls l).d k
  have hw : ∀ l, 0 ≤ w l := fun l => by simp only [w]; positivity
  have hanti : ∀ i, Antitone (uTail q e δ i) := fun i =>
    tailU_antitone _ (h.aq_mem i).1 (h.aq_mem i).2 _ _ (by have := h.q_two i; omega)
  have hπX : ∀ i, ∀ b ∈ range (e i + 1), 0 ≤ lawX (uTail q e δ) i b := fun i b _ => by
    simp only [lawX]; linarith [hanti i (Nat.le_succ b)]
  have hπC : ∀ i, ∀ b ∈ range 2, 0 ≤ lawC Rc i b := fun i b _ => lawC_nonneg Rc i b
  -- 1. `rep` as an expectation
  rw [rep_eq_Ex (mCore Rc nC) (uTail q e δ) (fun i => e i + 1) s (fun l => ind (cls l).F)
    (fun l => effD (cls l)) (δ k) (mu (mCore Rc nC) (coverAt I cls) δ) rfl (fun _ => 0)]
  simp only [sum_singleton, one_mul]
  -- 2. the core sum inside
  rw [← Ex_sum (lawX (uTail q e δ)) (fun i => e i + 1) (fun _ b => (b : ℝ)) univ (mCore Rc nC)]
  -- 3. align the core
  have h3 : ∀ v : ℕ → ℝ, ∑ ω, mCore Rc nC ω *
      pos (∑ l ∈ s, w l * alignInd (fun l => effD (cls l)) l k v * ind (cls l).F ω - δ k) ≤
      Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) nC
        (fun Ic => pos (∑ l ∈ s, (w l * alignInd (fun l => effD (cls l)) l k v) *
          alignInd (fun l => dcore (cpart l)) l nC Ic - δ k)) (fun _ => 0) := by
    intro v
    refine le_trans (le_of_eq ?_) (core_align Rc nC s
      (fun l => w l * alignInd (fun l => effD (cls l)) l k v)
      (fun l _ => mul_nonneg (hw l) (alignInd_nonneg _ _ _ _)) Acore cpart
      (fun l hl i hi => h.core_digit l (mem_filter.1 hl).1 k (mem_filter.1 hl).2 i hi) (δ k)
      (fun _ => 0))
    apply sum_congr rfl
    intro ω _
    have hin : ∀ l ∈ s, w l * alignInd (fun l => effD (cls l)) l k v * ind (cls l).F ω =
        w l * alignInd (fun l => effD (cls l)) l k v * cyl (fun _ : Unit => (1 : ℝ)) (Acore l) nC ω := by
      intro l hl
      obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
      congr 1
      have hind : ind (univ : Finset Unit) = fun _ => (1 : ℝ) := by funext x; simp [ind]
      rw [← hind, cyl_ind]
      unfold ind
      by_cases hω : ω ∈ (cls l).F
      · rw [if_pos hω, if_pos ((h.core_cyl l hlI k hlk ω).1 hω)]
      · rw [if_neg hω, if_neg (fun hc => hω ((h.core_cyl l hlI k hlk ω).2 hc))]
    rw [sum_congr rfl hin]
  refine (div_le_div_of_nonneg_right (Ex_mono_pt _ _ _ hπX k _
    (fun v => Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) nC
        (fun Ic => pos (∑ l ∈ s, (w l * alignInd (fun l => effD (cls l)) l k v) *
          alignInd (fun l => dcore (cpart l)) l nC Ic - δ k)) (fun _ => 0))
    _ fun β _ => h3 _) (by linarith [(h.delta_lt k).2])).trans ?_
  -- 4. Fubini
  rw [Ex_comm (lawX (uTail q e δ)) (fun i => e i + 1) (fun _ b => (b : ℝ)) (lawC Rc) (fun _ => 2)
    (fun _ b => (b : ℝ)) nC k
    (fun v Ic => pos (∑ l ∈ s, (w l * alignInd (fun l => effD (cls l)) l k v) *
          alignInd (fun l => dcore (cpart l)) l nC Ic - δ k))]
  rw [Ex_div]
  apply Ex_mono_pt _ _ _ hπC nC
  intro βc hβc
  set Ic := fillv (fun _ b => (b : ℝ)) βc nC (fun _ => 0)
  have hIc0 : ∀ i, 0 ≤ Ic i := fun i => by
    simp only [Ic, fillv]; split_ifs <;> simp
  -- the core values restricted to `{0, 1}`
  set βc' : ℕ → ℕ := fun c => if c < nC then βc c else 0
  have hβc' : ∀ c, βc' c ≤ 1 := fun c => by
    simp only [βc']; split_ifs with hc
    · have := hβc c hc; omega
    · omega
  have hIc : ∀ c < nC, Ic c = (βc' c : ℝ) := fun c hc => by
    simp only [Ic, βc', fillv, if_pos hc]
  have hΦI : Φ Ic = Φ (fun c => (βc' c : ℝ)) := hΦcongr _ _ hIc
  have hΨI : Ψ Ic = Ψ (fun c => (βc' c : ℝ)) := hΨcongr _ _ hIc
  rw [Ex_div]
  -- 5. the count, pointwise
  refine le_trans (Ex_le_Ex (lawX (uTail q e δ)) (fun i => e i + 1) (fun _ b => (b : ℝ))
    (fun _ b => 1 + (b : ℝ)) hπX k _
    (fun v => Φ Ic (∏ i ∈ range k, v i) -
      Ψ Ic (cntS Q (fun _ => 2) true k v) (cntS Q (fun _ => 2) false k v)) _ (fun _ => 1) ?_) ?_
  · intro β _
    simp only
    have hprod : ∏ i ∈ range k, fillv (fun _ b => 1 + (b : ℝ)) β k (fun _ => 1) i =
        ∏ i ∈ range k, (1 + (β i : ℝ)) :=
      prod_congr rfl fun i hi => fillv_lt _ _ _ _ (mem_range.1 hi)
    rw [hprod, cntS_fill, cntS_fill]
    -- the activity of a class
    set cond : ι → Prop := fun l =>
      (∀ i < k, (cls l).d i ≤ β i) ∧ ∀ c ∈ cpart l, 1 ≤ βc' c
    set act : ι → ℝ := fun l => if cond l then 1 else 0
    have hact : ∀ l ∈ s, alignInd (fun l => effD (cls l)) l k
        (fillv (fun _ b => (b : ℝ)) β k (fun _ => 0)) *
        alignInd (fun l => dcore (cpart l)) l nC Ic = act l := by
      intro l hl
      obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
      rw [alignInd_fill _ _ _ _ _ k le_rfl, alignIndC_eq cpart l nC Ic hIc0 (h.cpart_sub l hlI)]
      have e1 : (∀ i < k, effD (cls l) i ≤ β i) ↔ ∀ i < k, (cls l).d i ≤ β i := by
        constructor <;> intro H i hi <;> have := H i hi <;>
          simpa [effD_of_stage hlk, hi] using this
      have e2 : ∏ c ∈ cpart l, (if (1 : ℝ) ≤ Ic c then (1 : ℝ) else 0) =
          if ∀ c ∈ cpart l, 1 ≤ βc' c then 1 else 0 := by
        rw [← prod_boole]
        apply prod_congr rfl
        intro c hc
        rw [hIc c (mem_range.1 (h.cpart_sub l hlI hc))]
        simp only [Nat.one_le_cast]
      rw [e2]
      simp only [act, cond]
      by_cases h1 : ∀ i < k, effD (cls l) i ≤ β i
      · by_cases h2 : ∀ c ∈ cpart l, 1 ≤ βc' c
        · rw [if_pos h1, if_pos h2, if_pos ⟨e1.1 h1, h2⟩, one_mul]
        · rw [if_pos h1, if_neg h2, if_neg (fun H => h2 H.2), mul_zero]
      · rw [if_neg h1, zero_mul, if_neg (fun H : (∀ i < k, (cls l).d i ≤ β i) ∧
          ∀ c ∈ cpart l, 1 ≤ βc' c => h1 (e1.2 H.1))]
    have hsum : ∑ l ∈ s, w l * alignInd (fun l => effD (cls l)) l k
          (fillv (fun _ b => (b : ℝ)) β k (fun _ => 0)) *
          alignInd (fun l => dcore (cpart l)) l nC Ic =
        ∑ l ∈ s, w l * act l :=
      sum_congr rfl fun l hl => by rw [mul_assoc, hact l hl]
    rw [hsum, show δ k = (t k : ℝ) / (2 * (P k : ℝ)) from rfl, hΦI, hΨI]
    have hPpos : (0 : ℝ) < P k := by exact_mod_cast h.P_pos k
    refine le_trans (count_phi s w act key (P k) (t k) _ hPpos (by linarith [h.d_pos k])
      ?_ ?_ ?_ le_rfl) ?_
    · -- fibre weights
      intro κ0 _
      apply fibre_weight (q k) (P k) (h.q_two k) (h.P_eq k) _ (fun l => (cls l).d k)
      · intro l hl
        obtain ⟨hl, -⟩ := mem_filter.1 hl
        obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
        exact h.exp_pos k l hlI hlk
      · intro hqP l hl
        obtain ⟨hl, -⟩ := mem_filter.1 hl
        obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
        exact ((h.prefix_ok l hlI k hlk k le_rfl).1).trans (h.exp_one k hqP)
      · intro l hl l' hl' hd
        obtain ⟨hl, hk1⟩ := mem_filter.1 hl
        obtain ⟨hl', hk2⟩ := mem_filter.1 hl'
        obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
        obtain ⟨hlI', hlk'⟩ := mem_filter.1 hl'
        exact h.key_exp k l hlI l' hlI' hlk hlk' (hk1.trans hk2.symm) hd
    · intro l _
      simp only [act]; split_ifs <;> simp
    · intro l hl l' hl' hkey
      obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
      obtain ⟨hlI', hlk'⟩ := mem_filter.1 hl'
      obtain ⟨hd, hc⟩ := h.key_prev k l hlI l' hlI' hlk hlk' hkey
      have : cond l ↔ cond l' := by
        simp only [cond, hc]
        constructor
        · rintro ⟨H1, H2⟩; exact ⟨fun i hi => (hd i hi) ▸ H1 i hi, H2⟩
        · rintro ⟨H1, H2⟩; exact ⟨fun i hi => (hd i hi).symm ▸ H1 i hi, H2⟩
      simp only [act]
      by_cases hl1 : cond l
      · rw [if_pos hl1, if_pos (this.1 hl1)]
      · rw [if_neg hl1, if_neg (fun H => hl1 (this.2 H))]
    · -- the count
      have hf : s.filter (fun l => act l = 1) = s.filter cond := by
        apply filter_congr
        intro l _
        simp only [act]; split_ifs with H <;> simp [H]
      rw [hf]
      exact hcnt βc' β hβc'
  · -- 6. the full part is majorized, the deduction is computed exactly
    rw [Ex_sub]
    have h6 := stage_majorize_gen q e R (aq q δ) (Φ Ic) k h.q_two
      (fun i => (h.aq_mem i).1) (fun i => (h.aq_mem i).2) h.R_ge
      (fun c hc hi => hΦchord Ic hIc0 c hc hi)
    have h1 : ∀ i, ∑ b ∈ range (e i + 1), lawX (uTail q e δ) i b = 1 := fun i => by
      unfold lawX uTail; exact lawX_tail_total _ _ _
    have h7 := Ex_cnt_pexp (lawX (uTail q e δ)) (fun i => e i + 1) (fun _ b => 1 + (b : ℝ))
      (fun _ => 2) Q h1 k (Ψ Ic) (fun _ => 1)
    rw [posList_eq_satList q e δ Q he k] at h7
    rw [h7]
    exact sub_le_sub_right h6 _

/-- **The saturated criterion.** A covering family on a grid slice satisfying `GridHyp`, with
saturated count bounds at every stage `k < K` (deductions `Ψ k`), forces
`1 ≤ coreMass + ∑_{k<K} E_I [E_Y Φ_k(I, ∏_{i<k} 2^{Y_i}) - pexp (Ψ_k I) (satList q δ Q k)]`. -/
theorem sat_criterion (h : GridHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult)
    (he : ∀ i, 1 ≤ e i) (Q : ℕ → Bool)
    (Φ : ℕ → (ℕ → ℝ) → ℝ → ℝ) (Ψ : ℕ → (ℕ → ℝ) → ℕ → ℕ → ℝ)
    (hΦcongr : ∀ k < K, ∀ I I' : ℕ → ℝ, (∀ c < nC, I c = I' c) → Φ k I = Φ k I')
    (hΨcongr : ∀ k < K, ∀ I I' : ℕ → ℝ, (∀ c < nC, I c = I' c) → Ψ k I = Ψ k I')
    (hΦchord : ∀ k < K, ∀ I : ℕ → ℝ, (∀ c, 0 ≤ I c) → ∀ a : ℝ, 0 ≤ a → ∀ hi : ℝ,
      ChordMono (fun x => Φ k I (a * x)) 1 hi)
    (hcnt : ∀ k < K, ∀ βc β : ℕ → ℕ, (∀ c, βc c ≤ 1) →
      phi (P k) (t k) ((((I.filter fun l => (cls l).stage = some k).filter fun l =>
        (∀ i < k, (cls l).d i ≤ β i) ∧ ∀ c ∈ cpart l, 1 ≤ βc c).image key).card : ℝ) ≤
      Φ k (fun c => (βc c : ℝ)) (∏ i ∈ range k, (1 + (β i : ℝ))) -
        Ψ k (fun c => (βc c : ℝ)) (nSucc Q true k β) (nSucc Q false k β)) :
    1 ≤ coreMass (mCore Rc nC) I cls + ∑ k ∈ range K,
      Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) nC
        (fun I => Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
          (fun v => Φ k I (∏ i ∈ range k, v i)) (fun _ => 1) -
          pexp (Ψ k I) (satList q (deltaS P t) Q k)) (fun _ => 0) := by
  have hc := slice_criterion_pow (mCore Rc nC) (mCore_nonneg Rc nC) (mCore_sum Rc nC)
    (deltaS P t) h.delta_lt I cls K h.stage_lt h.covers q e (fun i => by have := h.q_two i; omega)
    h.card_Y h.one_le_qδ h.prefix_ok
  refine hc.trans (add_le_add le_rfl (sum_le_sum fun k hk => ?_))
  have hk' := mem_range.1 hk
  exact stage_le_sat h k he Q (Φ k) (Ψ k) (hΦcongr k hk') (hΨcongr k hk') (hΦchord k hk')
    (hcnt k hk')

end hyp

end SatInst

end NDCS
