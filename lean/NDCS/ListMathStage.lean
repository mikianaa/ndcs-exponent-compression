/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6.2: one stage of a singleton-free list, binary cost plus corrections

At the stage `k` (prime `q_k`, positions `3, …, k - 1` before it) the comparison of Section 4 bounds
the contribution of one extra list (tripled by the convexity step of Section 6) by
`E φ_{q_k}(nFull w (2^{Y} - 1))`, a weighted envelope of `NDCS/ListMathCount.lean` evaluated at the
dominating variables `Y_i` (law `π`, `NDCS/ListMathEY.lean`). This file proves, for that expectation,
the inequalities of Section 6.2 of the paper ("Restoring higher exponents") that split it into the
three kinds of terms computed by the list program:

  `E φ(nFull w) ≤ E[φ(nBin w) ; T < L] + Δ_ℓ(k) + tail(k)  (- s(k)) (- g5(k))`.

* `E[φ(nBin w) ; T < L]` is the binary cost: for the rule weights it is `ListProg.stageCost`
  (`NDCS/ListMathTotal.lean`, `binK_eq_stageCost`), bounded by `ListProg.dp_sound`;
* `Δ_ℓ(k) = ListProg.deltaK … w_ℓ k` (`ℓ = 0`: envelope `G_0`, `ℓ = 1`: `G_1`), bounded by
  `ListProg.deltaRun_sound`;
* `tail(k) = E[φ(G_0(J')) ; J' ≥ L]` is the part of the higher-exponent correction above the
  truncation `L` of the certificate (`tailK`, kept explicit; it is the term that the certificate covers
  by the `8^{J'}/4^L` estimate of Section 8, which is not part of this file);
* `s(k) = ListProg.sK` is the base-pair saving (rules rank4, triple, pair; stages after `5` where the
  base pair `5 q^e` is absent), bounded by `ListProg.fifthRun_sound`; it needs `a_5 ≥ 1/4`;
* `g5(k) = ListProg.g5K` is the deduction `3/4 (Δ_0 - Δ_1)` (position `5` omitted) for a star centred
  at `5`; it needs `a_5 ≤ 1/4`. (For the schedule `ns` of the list case, `a_5 = 2·5/(5·8) = 1/4`.)

## Main results

* `stage_mode0`: weights `≤ 4`, `w(∅) ≤ 1` give `E φ(nFull) ≤ E[binary] + Δ_0 + tail`.
* `stage_mode1`: if moreover singletons have weight `≤ 1` ("no extra pair can occur"),
  `E φ(nFull) ≤ E[binary] + Δ_1 + tail`.
* `stage_save`: with the base pair `5 q^e` absent (`wt + 1[S = {3}] ≤ w`, position `3` being the
  prime `5`; `w ≥ 1`), the saving `s(k)` is subtracted from either bound.
* `stage_gain`: for weights with singletons `≤ 1` whenever position `3` fails, `g5(k)` is subtracted
  from the `Δ_0` bound.

The pointwise inequalities (`pt_restore`, `pt_mode0`, `pt_mode1`) are the convexity argument of
Section 6.2: `φ(nFull) ≤ φ(nBin) + φ(G(J')) - φ(G(T))` with `nBin ≤ G(T)` and
`nFull - nBin ≤ G(J') - G(T)`, split at the truncation `L`.
-/
import NDCS.ListMathCount
import NDCS.ListMathEY

namespace NDCS

namespace ListMath

open Finset ListProg CertStep

/-! ### Real costs -/

/-- `φ(N) = (2N - t)₊ / d`. -/
noncomputable def cR (t d N : ℕ) : ℝ := ((2 * N - t : ℕ) : ℝ) / d

/-- `w(t, 2^j, j) / d`, e.g. `φ(G_0(j))` for `w = w0`. -/
noncomputable def psi (w : ℕ → ℕ → ℕ → ℕ) (t d j : ℕ) : ℝ := (w t (2 ^ j) j : ℝ) / d

theorem cR_mono (t d : ℕ) {N N' : ℕ} (h : N ≤ N') : cR t d N ≤ cR t d N' := by
  unfold cR
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 h) _

theorem psi_nonneg (w : ℕ → ℕ → ℕ → ℕ) (t d j : ℕ) : 0 ≤ psi w t d j := by
  unfold psi; positivity

theorem cR_nonneg (t d N : ℕ) : 0 ≤ cR t d N := by unfold cR; positivity

/-! ### The pointwise inequality -/

theorem div_four (a b c e d : ℝ) (hd : 0 ≤ d) (h : a + e ≤ b + c) :
    a / d + e / d ≤ b / d + c / d := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hd

/-- **The convexity step of Section 6.2, split at the truncation `L`.** -/
theorem pt_restore (t d L N Nb gT gJ T J : ℕ) (hTJ : T ≤ J) (h1 : N + gT ≤ Nb + gJ)
    (h2 : Nb ≤ gT) (h3 : Nb ≤ N) :
    cR t d N ≤ (if T < L then cR t d Nb else 0) +
      ((if J < L then ((2 * gJ - t : ℕ) : ℝ) / d else 0) -
        (if T < L then ((2 * gT - t : ℕ) : ℝ) / d else 0)) +
      (if L ≤ J then ((2 * gJ - t : ℕ) : ℝ) / d else 0) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have k1 := restore_nat t N Nb gT gJ h1 h2 h3
  have k2 : 2 * N - t ≤ 2 * gJ - t := by omega
  have k1' : ((2 * N - t : ℕ) : ℝ) + ((2 * gT - t : ℕ) : ℝ) ≤
      ((2 * Nb - t : ℕ) : ℝ) + ((2 * gJ - t : ℕ) : ℝ) := by exact_mod_cast k1
  have k2' : ((2 * N - t : ℕ) : ℝ) + 0 ≤ 0 + ((2 * gJ - t : ℕ) : ℝ) := by
    simp only [add_zero, zero_add]; exact_mod_cast k2
  unfold cR
  by_cases hT : T < L
  · by_cases hJ : J < L
    · rw [if_pos hT, if_pos hJ, if_pos hT, if_neg (by omega)]
      have := div_four _ _ _ _ _ hd k1'
      linarith
    · rw [if_pos hT, if_neg hJ, if_pos hT, if_pos (by omega)]
      have := div_four _ _ _ _ _ hd k1'
      linarith
  · rw [if_neg hT, if_neg (by omega), if_neg hT, if_pos (by omega)]
    have := div_four _ _ _ _ _ hd k2'
    simp only [zero_div] at this
    linarith

/-- The `G_0` form: `2 G_0(j) - t = w0 t 2^j j`. -/
theorem w0_eq (t j : ℕ) : 2 * (4 * 2 ^ j - 3) - t = w0 t (2 ^ j) j := by
  have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  unfold w0; omega

/-- `3 + 3j ≤ 4·2^j`. -/
theorem three_le (j : ℕ) : 3 + 3 * j ≤ 4 * 2 ^ j := by
  have := Nat.lt_two_pow_self (n := j)
  omega

/-- The `G_1` form: `2 G_1(j) - t = w1 t 2^j j`. -/
theorem w1_eq (t j : ℕ) : 2 * (4 * 2 ^ j - 3 - 3 * j) - t = w1 t (2 ^ j) j := by
  have := three_le j
  unfold w1; omega

theorem w1_le_w0 (t pw j : ℕ) : w1 t pw j ≤ w0 t pw j := by unfold w1 w0; omega

/-- **Pointwise, envelope `G_0`.** -/
theorem pt_mode0 (t d L : ℕ) (w : Finset ℕ → ℕ) (P : Finset ℕ) (z : ℕ → ℕ)
    (hw : ∀ S ⊆ supp P z, w S ≤ 4) (h0 : w ∅ ≤ 1) :
    cR t d (nFull w P z) ≤ (if tCnt P z < L then cR t d (nBin w P z) else 0) +
      ((if jSum P z < L then psi w0 t d (jSum P z) else 0) -
        (if tCnt P z < L then psi w0 t d (tCnt P z) else 0)) +
      (if L ≤ jSum P z then psi w0 t d (jSum P z) else 0) := by
  have e := env0 w P z hw
  have b := bin0 w P z hw h0
  have nb := nBin_le_nFull w P z
  have hTJ := tCnt_le_jSum P z
  have hp : 2 ^ tCnt P z ≤ 2 ^ jSum P z := Nat.pow_le_pow_right (by norm_num) hTJ
  have h1 : 1 ≤ 2 ^ tCnt P z := Nat.one_le_two_pow
  have := pt_restore t d L (nFull w P z) (nBin w P z) (4 * 2 ^ tCnt P z - 3) (4 * 2 ^ jSum P z - 3)
    (tCnt P z) (jSum P z) hTJ (by omega) (by omega) nb
  simpa only [psi, w0_eq] using this

/-- **Pointwise, envelope `G_1`.** -/
theorem pt_mode1 (t d L : ℕ) (w : Finset ℕ → ℕ) (P : Finset ℕ) (z : ℕ → ℕ)
    (hw : ∀ S ⊆ supp P z, w S ≤ 4) (h0 : w ∅ ≤ 1)
    (h1 : ∀ S ⊆ supp P z, S.card = 1 → w S ≤ 1) :
    cR t d (nFull w P z) ≤ (if tCnt P z < L then cR t d (nBin w P z) else 0) +
      ((if jSum P z < L then psi w1 t d (jSum P z) else 0) -
        (if tCnt P z < L then psi w1 t d (tCnt P z) else 0)) +
      (if L ≤ jSum P z then psi w1 t d (jSum P z) else 0) := by
  have e := env1 w P z hw h1
  have b := bin1 w P z hw h0 h1
  have nb := nBin_le_nFull w P z
  have hTJ := tCnt_le_jSum P z
  have hp : 2 ^ tCnt P z ≤ 2 ^ jSum P z := Nat.pow_le_pow_right (by norm_num) hTJ
  have hJ := three_le (jSum P z)
  have := pt_restore t d L (nFull w P z) (nBin w P z) (4 * 2 ^ tCnt P z - 3 - 3 * tCnt P z)
    (4 * 2 ^ jSum P z - 3 - 3 * jSum P z) (tCnt P z) (jSum P z) hTJ (by omega) (by omega) nb
  simpa only [psi, w1_eq] using this

theorem psi_w1_le (t d j : ℕ) : psi w1 t d j ≤ psi w0 t d j := by
  unfold psi
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast w1_le_w0 t _ j

/-! ### Stage quantities -/

/-- The previous positions as a finset. -/
def Pf (k : ℕ) : Finset ℕ := (before k).toFinset

/-- `J'` over the list of positions. -/
def jL (P : List ℕ) (z : ℕ → ℕ) : ℕ := (P.map z).sum

theorem jSum_Pf (k : ℕ) (z : ℕ → ℕ) : jSum (Pf k) z = jL (before k) z := by
  unfold jSum Pf jL
  exact List.sum_toFinset z (before_nodup k)

theorem tCnt_Pf (k : ℕ) (z : ℕ → ℕ) : tCnt (Pf k) z = tL (before k) z := by
  unfold tCnt Pf tL supp
  rw [countP_eq_card _ (before_nodup k)]
  simp

theorem k_notMem_Pf (k : ℕ) : k ∉ Pf k := by
  simp [Pf, mem_before]

section stage

variable (π : ℕ → ℕ → ℝ) (B L : ℕ) (qs0 T : List ℕ)

/-- The hypotheses on the law `π` of the dominating variables: a probability law on `b < B`, equal
to the certificate's `lawPt` below `L`. -/
structure LawOK : Prop where
  nonneg : ∀ i b, 0 ≤ π i b
  sum_one : ∀ i, ∑ b ∈ range B, π i b = 1
  low : ∀ i b, b < L → π i b = lawPt (qAt qs0 i) (PAt qs0 i) (dAt qs0 T i) b
  LB : L ≤ B
  L1 : 1 ≤ L

variable {π B L qs0 T}

theorem lawPt_zero (q P d : ℕ) : lawPt q P d 0 = 1 - (2 * P : ℝ) / (q * d) := by
  unfold lawPt
  split_ifs
  · simp [binPt]
  · simp [ptY, uY]

theorem LawOK.zero (h : LawOK π B L qs0 T) (i : ℕ) : π i 0 = 1 - probAt qs0 T i := by
  rw [h.low i 0 h.L1, lawPt_zero]
  rfl

/-- The truncated part of the `G_0` correction at stage `k`: `E[φ(G_0(J')) ; J' ≥ L]`. -/
noncomputable def tailK (π : ℕ → ℕ → ℝ) (B L : ℕ) (qs0 T : List ℕ) (k : ℕ) : ℝ :=
  EY π B (before k) (fun z => if L ≤ jSum (Pf k) z then
    psi w0 (tAt qs0 T k) (dAt qs0 T k) (jSum (Pf k) z) else 0) (fun _ => 0)

/-- The binary part `E[φ(nBin w) ; T < L]` at stage `k`. -/
noncomputable def binK (π : ℕ → ℕ → ℝ) (B L : ℕ) (qs0 T : List ℕ) (w : Finset ℕ → ℕ) (k : ℕ) : ℝ :=
  EY π B (before k) (fun z => if tCnt (Pf k) z < L then
    cR (tAt qs0 T k) (dAt qs0 T k) (nBin w (Pf k) z) else 0) (fun _ => 0)

/-- The full cost `E φ(nFull w)` at stage `k`. -/
noncomputable def fullK (π : ℕ → ℕ → ℝ) (B : ℕ) (qs0 T : List ℕ) (w : Finset ℕ → ℕ) (k : ℕ) : ℝ :=
  EY π B (before k) (fun z => cR (tAt qs0 T k) (dAt qs0 T k) (nFull w (Pf k) z)) (fun _ => 0)

theorem EY_zero (π : ℕ → ℕ → ℝ) (B : ℕ) : ∀ (P : List ℕ) (y : ℕ → ℕ), EY π B P (fun _ => 0) y = 0
  | [], _ => rfl
  | i :: P, y => by simp [EY, EY_zero π B P]

theorem EY_nonneg (h : LawOK π B L qs0 T) (P : List ℕ) (f : (ℕ → ℕ) → ℝ) (hf : ∀ z, 0 ≤ f z)
    (y : ℕ → ℕ) : 0 ≤ EY π B P f y := by
  have := EY_mono π B h.nonneg P (fun _ => 0) f hf y
  rwa [EY_zero] at this

/-- `EY[g(J')]` over `before k`. -/
theorem EY_J (h : LawOK π B L qs0 T) (k : ℕ) (g : ℕ → ℝ) (hg : ∀ j, L ≤ j → g j = 0)
    (y : ℕ → ℕ) :
    EY π B (before k) (fun z => g (jSum (Pf k) z)) y = ∑ j ∈ range L, fLaw qs0 T 3 (k - 3) j * g j := by
  rw [EY_perm π B (before_perm k) (before_nodup k)]
  rw [← EY_jsum_fLaw π B L h.LB qs0 T 3 (k - 3) h.low g hg y]
  apply EY_congr
  intro z _
  rw [jSum_Pf]
  unfold jL
  rw [((before_perm k).map z).sum_eq]

/-- `EY[g(T)]` over `before k`. -/
theorem EY_T (h : LawOK π B L qs0 T) (k : ℕ) (g : ℕ → ℝ) (hg : ∀ j, L ≤ j → g j = 0)
    (y : ℕ → ℕ) :
    EY π B (before k) (fun z => g (tCnt (Pf k) z)) y = ∑ j ∈ range L, bLaw qs0 T 3 (k - 3) j * g j := by
  rw [EY_perm π B (before_perm k) (before_nodup k)]
  rw [← EY_tcnt_bLaw π B L (by have := h.L1; have := h.LB; omega) qs0 T 3 (k - 3)
    (fun i _ => h.sum_one i) (fun i _ => h.zero i) g hg y]
  apply EY_congr
  intro z _
  rw [tCnt_Pf]
  unfold tL
  rw [(before_perm k).countP_eq]

/-- **The correction term is `deltaK`.** -/
theorem EY_delta (h : LawOK π B L qs0 T) (k : ℕ) (w : ℕ → ℕ → ℕ → ℕ) :
    EY π B (before k) (fun z =>
      (if jSum (Pf k) z < L then psi w (tAt qs0 T k) (dAt qs0 T k) (jSum (Pf k) z) else 0) -
        (if tCnt (Pf k) z < L then psi w (tAt qs0 T k) (dAt qs0 T k) (tCnt (Pf k) z) else 0))
      (fun _ => 0) = deltaK qs0 T L w k := by
  set g : ℕ → ℝ := fun j => if j < L then psi w (tAt qs0 T k) (dAt qs0 T k) j else 0
  have hg : ∀ j, L ≤ j → g j = 0 := fun j hj => by simp [g, show ¬ j < L by omega]
  rw [EY_sub, EY_J h k g hg, EY_T h k g hg]
  unfold deltaK
  rw [← sum_sub_distrib, sum_div]
  apply sum_congr rfl
  intro j hj
  simp only [g, if_pos (mem_range.1 hj), psi]
  ring

/-! ### The stage bounds -/

/-- **Stage bound with `G_0`.** -/
theorem stage_mode0 (h : LawOK π B L qs0 T) (k : ℕ) (w : Finset ℕ → ℕ)
    (hw : ∀ S ⊆ Pf k, w S ≤ 4) (h0 : w ∅ ≤ 1) :
    fullK π B qs0 T w k ≤ binK π B L qs0 T w k + deltaK qs0 T L w0 k + tailK π B L qs0 T k := by
  unfold fullK binK tailK
  rw [← EY_delta h k w0, ← EY_add, ← EY_add]
  apply EY_mono π B h.nonneg
  intro z
  exact pt_mode0 _ _ L w (Pf k) z (fun S hS => hw S (hS.trans (supp_sub _ _))) h0

/-- **Stage bound with `G_1`** (no extra pair). -/
theorem stage_mode1 (h : LawOK π B L qs0 T) (k : ℕ) (w : Finset ℕ → ℕ)
    (hw : ∀ S ⊆ Pf k, w S ≤ 4) (h0 : w ∅ ≤ 1)
    (h1 : ∀ S ⊆ Pf k, S.card = 1 → w S ≤ 1) :
    fullK π B qs0 T w k ≤ binK π B L qs0 T w k + deltaK qs0 T L w1 k + tailK π B L qs0 T k := by
  unfold fullK binK tailK
  rw [← EY_delta h k w1, ← EY_add, ← EY_add]
  apply EY_mono π B h.nonneg
  intro z
  refine (pt_mode1 _ _ L w (Pf k) z (fun S hS => hw S (hS.trans (supp_sub _ _))) h0
    (fun S hS => h1 S (hS.trans (supp_sub _ _)))).trans ?_
  have := psi_w1_le (tAt qs0 T k) (dAt qs0 T k) (jSum (Pf k) z)
  split_ifs <;> linarith

/-! ### Position `3` (the prime `5`) and the rest -/

/-- The positions `4, …, k - 1`. -/
def rest (k : ℕ) : List ℕ := List.range' 4 (k - 4)

theorem rest_perm (k : ℕ) : (rest k).Perm (revPos 4 (k - 4)) := by
  unfold rest revPos
  exact (List.reverse_perm _).symm

theorem rest_nodup (k : ℕ) : (rest k).Nodup := List.nodup_range' ..

theorem three_notMem_rest (k : ℕ) : 3 ∉ rest k := by simp [rest, List.mem_range'_1]

theorem jSum_split (k : ℕ) (hk : 4 ≤ k) (z : ℕ → ℕ) : jSum (Pf k) z = z 3 + jL (rest k) z := by
  rw [jSum_Pf, before_eq_cons k hk]
  simp [jL, rest]

theorem tCnt_split (k : ℕ) (hk : 4 ≤ k) (z : ℕ → ℕ) :
    tCnt (Pf k) z = (if 1 ≤ z 3 then 1 else 0) + tL (rest k) z := by
  rw [tCnt_Pf, before_eq_cons k hk]
  simp only [tL, List.countP_cons, rest]
  split_ifs <;> simp_all [add_comm]

theorem tL_le_jL (P : List ℕ) (z : ℕ → ℕ) : tL P z ≤ jL P z := by
  induction P with
  | nil => simp [tL, jL]
  | cons i P ih =>
    simp only [tL, jL, List.countP_cons, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs with h <;> simp_all; omega

/-- `EY[g(J'')]` over the positions `4, …, k - 1`. -/
theorem EY_J4 (h : LawOK π B L qs0 T) (k : ℕ) (g : ℕ → ℝ) (hg : ∀ j, L ≤ j → g j = 0)
    (y : ℕ → ℕ) :
    EY π B (rest k) (fun z => g (jL (rest k) z)) y = ∑ j ∈ range L, fLaw qs0 T 4 (k - 4) j * g j := by
  rw [EY_perm π B (rest_perm k) (rest_nodup k)]
  rw [← EY_jsum_fLaw π B L h.LB qs0 T 4 (k - 4) h.low g hg y]
  apply EY_congr
  intro z _
  unfold jL
  rw [((rest_perm k).map z).sum_eq]

/-- `EY[g(T'')]` over the positions `4, …, k - 1`. -/
theorem EY_T4 (h : LawOK π B L qs0 T) (k : ℕ) (g : ℕ → ℝ) (hg : ∀ j, L ≤ j → g j = 0)
    (y : ℕ → ℕ) :
    EY π B (rest k) (fun z => g (tL (rest k) z)) y = ∑ j ∈ range L, bLaw qs0 T 4 (k - 4) j * g j := by
  rw [EY_perm π B (rest_perm k) (rest_nodup k)]
  rw [← EY_tcnt_bLaw π B L (by have := h.L1; have := h.LB; omega) qs0 T 4 (k - 4)
    (fun i _ => h.sum_one i) (fun i _ => h.zero i) g hg y]
  apply EY_congr
  intro z _
  unfold tL
  rw [(rest_perm k).countP_eq]

/-- `EY[g(T'')]` over the positions `4, …, k - 1`, for `g ≥ 0` not truncated: at least the
truncated closed form. -/
theorem EY_T4_ge (h : LawOK π B L qs0 T) (k : ℕ) (g : ℕ → ℝ) (y : ℕ → ℕ) (hg0 : ∀ j, 0 ≤ g j) :
    ∑ j ∈ range L, bLaw qs0 T 4 (k - 4) j * g j ≤ EY π B (rest k) (fun z => g (tL (rest k) z)) y := by
  have hc := EY_T4 h k (fun j => if j < L then g j else 0)
    (fun j hj => by simp [show ¬ j < L by omega]) y
  have : ∑ j ∈ range L, bLaw qs0 T 4 (k - 4) j * g j =
      ∑ j ∈ range L, bLaw qs0 T 4 (k - 4) j * (if j < L then g j else 0) :=
    sum_congr rfl fun j hj => by rw [if_pos (mem_range.1 hj)]
  rw [this, ← hc]
  apply EY_mono π B h.nonneg
  intro z
  split_ifs
  · exact le_rfl
  · exact hg0 _

/-! ### The base-pair saving -/

/-- The price `min(2, (4·2^j - t)₊) / d`. -/
noncomputable def price (t d j : ℕ) : ℝ := (min 2 (4 * 2 ^ j - t) : ℕ) / d

theorem price_nonneg (t d j : ℕ) : 0 ≤ price t d j := by unfold price; positivity

/-- Pointwise saving: if the true count misses one term when position `3` succeeds and the
envelope contains the full base count, `φ(Ntrue) ≤ φ(N) - 1[Y_3 ≥ 1] price(T'')`. -/
theorem pt_save (t d k : ℕ) (hk : 4 ≤ k) (wt w : Finset ℕ → ℕ) (z : ℕ → ℕ)
    (hle : nFull wt (Pf k) z + (if 1 ≤ z 3 then 1 else 0) ≤ nFull w (Pf k) z)
    (hw1 : ∀ S ⊆ supp (Pf k) z, 1 ≤ w S) :
    cR t d (nFull wt (Pf k) z) ≤
      cR t d (nFull w (Pf k) z) - (if 1 ≤ z 3 then price t d (tL (rest k) z) else 0) := by
  set s := if 1 ≤ z 3 then 1 else 0 with hs
  have hbase := two_pow_le_nFull w (Pf k) z hw1
  have hsplit := jSum_split k hk z
  have htj := tL_le_jL (rest k) z
  have key := drop_one_nat t (nFull w (Pf k) z) (nFull wt (Pf k) z) (2 * 2 ^ tL (rest k) z) s
    (by rw [hs]; split_ifs <;> omega) hle (by
      intro h1
      have hz : 1 ≤ z 3 := by
        rw [hs] at h1; split_ifs at h1 with h
        exact h
      calc 2 * 2 ^ tL (rest k) z = 2 ^ (1 + tL (rest k) z) := by rw [pow_add]; ring
        _ ≤ 2 ^ jSum (Pf k) z := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ _ := hbase)
  unfold cR price
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [show 2 * (2 * 2 ^ tL (rest k) z) - t = 4 * 2 ^ tL (rest k) z - t by ring_nf] at key
  by_cases hz : 1 ≤ z 3
  · rw [if_pos hz]
    rw [hs, if_pos hz, one_mul] at key
    have key' : ((2 * nFull wt (Pf k) z - t : ℕ) : ℝ) + ((min 2 (4 * 2 ^ tL (rest k) z - t) : ℕ) : ℝ) ≤
        ((2 * nFull w (Pf k) z - t : ℕ) : ℝ) := by exact_mod_cast key
    have := div_le_div_of_nonneg_right key' hd
    rw [add_div] at this
    linarith
  · rw [if_neg hz, sub_zero]
    rw [hs, if_neg hz, zero_mul, add_zero] at key
    exact div_le_div_of_nonneg_right (by exact_mod_cast key) hd

/-- The true count with the base pair `5 q^e` removed: `nFull wt + 1[Y_3 ≥ 1] ≤ nFull w` when
`wt + 1[S = {3}] ≤ w`. -/
theorem nFull_save (k : ℕ) (hk : 4 ≤ k) (wt w : Finset ℕ → ℕ) (z : ℕ → ℕ)
    (hw : ∀ S ⊆ Pf k, wt S + (if S = {3} then 1 else 0) ≤ w S) :
    nFull wt (Pf k) z + (if 1 ≤ z 3 then 1 else 0) ≤ nFull w (Pf k) z := by
  have h3 : 3 ∈ Pf k := by simp [Pf, mem_before]; omega
  have hsing : ∑ S ∈ (Pf k).powerset, (if S = {3} then 1 else 0) * ∏ i ∈ S, (2 ^ z i - 1) =
      2 ^ z 3 - 1 := by
    rw [sum_eq_single ({3} : Finset ℕ)]
    · simp
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (mem_powerset.2 (singleton_subset_iff.2 h3)) h
  have hz : (if 1 ≤ z 3 then 1 else 0) ≤ 2 ^ z 3 - 1 := by
    split_ifs with h
    · exact one_le_two_pow_sub h
    · omega
  have : nFull wt (Pf k) z + (2 ^ z 3 - 1) ≤ nFull w (Pf k) z := by
    rw [← hsing, nFull, nFull, ← sum_add_distrib]
    apply sum_le_sum
    intro S hS
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (hw S (mem_powerset.1 hS))
  omega

/-- The expectation of the saving: `EY[1[Y_3 ≥ 1] price(T'')] ≥ a_3 ∑_{j<L} bLaw_j price_j ≥ s(k)`
when `a_3 ≥ 1/4`. -/
theorem EY_save_ge (h : LawOK π B L qs0 T) (k : ℕ) (hk : 4 ≤ k)
    (ha : 1 / 4 ≤ probAt qs0 T 3) :
    sK qs0 T L k ≤ EY π B (before k) (fun z => if 1 ≤ z 3 then
      price (tAt qs0 T k) (dAt qs0 T k) (tL (rest k) z) else 0) (fun _ => 0) := by
  obtain ⟨C, hCdef⟩ : ∃ C, C =
      ∑ j ∈ range L, bLaw qs0 T 4 (k - 4) j * price (tAt qs0 T k) (dAt qs0 T k) j := ⟨_, rfl⟩
  have hC : C = EY π B (rest k) (fun z => (fun j => if j < L then
      price (tAt qs0 T k) (dAt qs0 T k) j else 0) (tL (rest k) z)) (fun _ => 0) := by
    rw [EY_T4 h k (fun j => if j < L then price (tAt qs0 T k) (dAt qs0 T k) j else 0)
      (fun j hj => by simp [show ¬ j < L by omega]), hCdef]
    exact sum_congr rfl fun j hj => by rw [if_pos (mem_range.1 hj)]
  have hC0 : 0 ≤ C := by
    rw [hC]
    apply EY_nonneg h
    intro z
    simp only
    split_ifs
    · exact price_nonneg _ _ _
    · exact le_rfl
  have hsK : sK qs0 T L k = C / 4 := by
    unfold sK
    rw [hCdef, sum_div, sum_div]
    apply sum_congr rfl
    intro j _
    simp only [price, wPrice]
    field_simp
  rw [before_eq_cons k hk, EY_cons]
  have hb : ∀ b ∈ range B, π 3 b * (if 1 ≤ b then C else 0) ≤
      π 3 b * EY π B (rest k) (fun z => if 1 ≤ z 3 then
        price (tAt qs0 T k) (dAt qs0 T k) (tL (rest k) z) else 0)
        (Function.update (fun _ => 0) 3 b) := by
    intro b _
    apply mul_le_mul_of_nonneg_left _ (h.nonneg 3 b)
    have e : EY π B (rest k) (fun z => if 1 ≤ z 3 then
        price (tAt qs0 T k) (dAt qs0 T k) (tL (rest k) z) else 0)
        (Function.update (fun _ => 0) 3 b) =
        EY π B (rest k) (fun z => if 1 ≤ b then
          price (tAt qs0 T k) (dAt qs0 T k) (tL (rest k) z) else 0)
        (Function.update (fun _ => 0) 3 b) := by
      apply EY_congr
      intro z hz
      rw [hz 3 (three_notMem_rest k), Function.update_self]
    rw [e]
    split_ifs with hb1
    · rw [hCdef]; exact EY_T4_ge h k _ _ fun j => price_nonneg _ _ _
    · rw [EY_zero]
  refine le_trans ?_ (sum_le_sum hb)
  obtain ⟨B', hB'⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by have := h.L1; have := h.LB; omega⟩
  have hs := h.sum_one 3
  rw [hB', sum_range_succ'] at hs
  rw [hB', sum_range_succ']
  simp only [show ∀ b : ℕ, (1 ≤ b + 1) = True from fun b => by simp, if_true,
    show ¬ (1 ≤ 0) from by omega, if_false, mul_zero, add_zero, ← sum_mul]
  have h0 := h.zero 3
  have : ∑ b ∈ range B', π 3 (b + 1) = probAt qs0 T 3 := by linarith
  rw [this, hsK]
  nlinarith

/-- **Stage bound with the base-pair saving.** If the true weights `wt` miss the base pair
(`wt + 1[S = {5}] ≤ w`), `w ≥ 1` (no cut) and `a_5 ≥ 1/4`, then
`E φ(nFull wt) ≤ E φ(nFull w) - s(k)`. -/
theorem stage_save (h : LawOK π B L qs0 T) (k : ℕ) (hk : 4 ≤ k) (ha : 1 / 4 ≤ probAt qs0 T 3)
    (wt w : Finset ℕ → ℕ) (hwt : ∀ S ⊆ Pf k, wt S + (if S = {3} then 1 else 0) ≤ w S)
    (hw1 : ∀ S ⊆ Pf k, 1 ≤ w S) :
    fullK π B qs0 T wt k ≤ fullK π B qs0 T w k - sK qs0 T L k := by
  have hs := EY_save_ge h k hk ha
  have hm : fullK π B qs0 T wt k ≤ EY π B (before k) (fun z =>
      cR (tAt qs0 T k) (dAt qs0 T k) (nFull w (Pf k) z) -
        (if 1 ≤ z 3 then price (tAt qs0 T k) (dAt qs0 T k) (tL (rest k) z) else 0)) (fun _ => 0) := by
    unfold fullK
    apply EY_mono π B h.nonneg
    intro z
    exact pt_save _ _ k hk wt w z (nFull_save k hk wt w z hwt)
      (fun S hS => hw1 S (hS.trans (supp_sub _ _)))
  rw [EY_sub] at hm
  unfold fullK at hm ⊢
  linarith

/-! ### The deduction for a star centred at `5` -/

/-- `χ(j) = φ(G_0(j)) - φ(G_1(j)) = min(6j, (8·2^j - 6 - t)₊) / d`. -/
noncomputable def chi (t d j : ℕ) : ℝ := (wGain t (2 ^ j) j : ℝ) / d

theorem chi_eq (t d j : ℕ) : chi t d j = psi w0 t d j - psi w1 t d j := by
  unfold chi psi
  rw [← sub_div]
  congr 1
  have h : wGain t (2 ^ j) j + w1 t (2 ^ j) j = w0 t (2 ^ j) j := by
    unfold wGain w1 w0; omega
  rw [← h]; push_cast; ring

theorem chi_nonneg (t d j : ℕ) : 0 ≤ chi t d j := by unfold chi; positivity

theorem chi_mono (t d : ℕ) {j j' : ℕ} (h : j ≤ j') : chi t d j ≤ chi t d j' := by
  unfold chi
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hp : 2 ^ j ≤ 2 ^ j' := Nat.pow_le_pow_right (by norm_num) h
  have : wGain t (2 ^ j) j ≤ wGain t (2 ^ j') j' := by
    unfold wGain; omega
  exact_mod_cast this

/-- The expectation of the deduction: `EY[1[Y_3 = 0] (χ(J') - 1[T < L] χ(T))] ≥ g5(k)` when
`a_3 ≤ 1/4`. -/
theorem EY_gain_ge (h : LawOK π B L qs0 T) (k : ℕ) (hk : 4 ≤ k)
    (ha : probAt qs0 T 3 ≤ 1 / 4) :
    g5K qs0 T L k ≤ EY π B (before k) (fun z => if z 3 = 0 then
      chi (tAt qs0 T k) (dAt qs0 T k) (jSum (Pf k) z) -
        (if tCnt (Pf k) z < L then chi (tAt qs0 T k) (dAt qs0 T k) (tCnt (Pf k) z) else 0)
      else 0) (fun _ => 0) := by
  rw [before_eq_cons k hk, EY_cons, show List.range' 4 (k - 4) = rest k from rfl]
  obtain ⟨X, hXdef⟩ : ∃ X, X = EY π B (rest k) (fun z =>
      chi (tAt qs0 T k) (dAt qs0 T k) (jL (rest k) z) -
      (if tL (rest k) z < L then chi (tAt qs0 T k) (dAt qs0 T k) (tL (rest k) z) else 0))
      (Function.update (fun _ => 0) 3 0) := ⟨_, rfl⟩
  have hterm : ∀ b ∈ range B, π 3 b * EY π B (rest k) (fun z => if z 3 = 0 then
      chi (tAt qs0 T k) (dAt qs0 T k) (jSum (Pf k) z) -
        (if tCnt (Pf k) z < L then chi (tAt qs0 T k) (dAt qs0 T k) (tCnt (Pf k) z) else 0)
      else 0) (Function.update (fun _ => 0) 3 b) = if b = 0 then π 3 0 * X else 0 := by
    intro b _
    by_cases hb : b = 0
    · subst hb
      rw [if_pos rfl, hXdef]
      congr 1
      apply EY_congr
      intro z hz
      have hz3 : z 3 = 0 := by rw [hz 3 (three_notMem_rest k), Function.update_self]
      rw [if_pos hz3, jSum_split k hk, tCnt_split k hk, hz3]
      simp
    · rw [if_neg hb]
      have : EY π B (rest k) (fun z => if z 3 = 0 then
          chi (tAt qs0 T k) (dAt qs0 T k) (jSum (Pf k) z) -
            (if tCnt (Pf k) z < L then chi (tAt qs0 T k) (dAt qs0 T k) (tCnt (Pf k) z) else 0)
          else 0) (Function.update (fun _ => 0) 3 b) =
          EY π B (rest k) (fun _ => 0) (Function.update (fun _ => 0) 3 b) := by
        apply EY_congr
        intro z hz
        have hz3 : z 3 = b := by rw [hz 3 (three_notMem_rest k), Function.update_self]
        rw [if_neg (by rw [hz3]; exact hb)]
      rw [this, EY_zero, mul_zero]
  rw [sum_congr rfl hterm, sum_ite_eq' (range B) 0 (fun _ => π 3 0 * X),
    if_pos (mem_range.2 (by have := h.L1; have := h.LB; omega))]
  have hX0 : 0 ≤ X := by
    rw [hXdef]
    apply EY_nonneg h
    intro z
    have hm := chi_mono (tAt qs0 T k) (dAt qs0 T k) (tL_le_jL (rest k) z)
    have := chi_nonneg (tAt qs0 T k) (dAt qs0 T k) (tL (rest k) z)
    split_ifs <;> linarith
  have hg : ∀ j, L ≤ j → (fun j => if j < L then chi (tAt qs0 T k) (dAt qs0 T k) j else 0) j = 0 :=
    fun j hj => by simp [show ¬ j < L by omega]
  have hXC : g5K qs0 T L k ≤ 3 / 4 * X := by
    have e := EY_sub π B (rest k)
      (fun z => (fun j => if j < L then chi (tAt qs0 T k) (dAt qs0 T k) j else 0) (jL (rest k) z))
      (fun z => (fun j => if j < L then chi (tAt qs0 T k) (dAt qs0 T k) j else 0) (tL (rest k) z))
      (Function.update (fun _ => 0) 3 0)
    rw [EY_J4 h k _ hg, EY_T4 h k _ hg] at e
    have hle : EY π B (rest k) (fun z =>
        (fun j => if j < L then chi (tAt qs0 T k) (dAt qs0 T k) j else 0) (jL (rest k) z) -
        (fun j => if j < L then chi (tAt qs0 T k) (dAt qs0 T k) j else 0) (tL (rest k) z))
        (Function.update (fun _ => 0) 3 0) ≤ X := by
      rw [hXdef]
      apply EY_mono π B h.nonneg
      intro z
      simp only
      have := chi_nonneg (tAt qs0 T k) (dAt qs0 T k) (jL (rest k) z)
      split_ifs <;> linarith
    have hg5 : g5K qs0 T L k = 3 / 4 * (∑ j ∈ range L, fLaw qs0 T 4 (k - 4) j *
        (if j < L then chi (tAt qs0 T k) (dAt qs0 T k) j else 0) -
        ∑ j ∈ range L, bLaw qs0 T 4 (k - 4) j *
        (if j < L then chi (tAt qs0 T k) (dAt qs0 T k) j else 0)) := by
      unfold g5K
      rw [← sum_sub_distrib, mul_sum, mul_sum, sum_div]
      apply sum_congr rfl
      intro j hj
      rw [if_pos (mem_range.1 hj)]
      unfold chi
      field_simp
    rw [hg5, ← e]
    linarith
  have h0 := h.zero 3
  have hπ : 3 / 4 ≤ π 3 0 := by linarith
  nlinarith

/-- **Stage bound for a star centred at `5` (position `3`), at a stage `k ≥ 4`.** If the weights
satisfy the `G_0` hypotheses and, whenever position `3` fails, singletons have weight at most one
(without the centre, a star permits a support only if it contains the three leaves), then
`E φ(nFull) ≤ E[binary] + Δ_0 + tail - g5(k)` provided `a_5 ≤ 1/4`. -/
theorem stage_gain (h : LawOK π B L qs0 T) (k : ℕ) (hk : 4 ≤ k) (ha : probAt qs0 T 3 ≤ 1 / 4)
    (w : Finset ℕ → ℕ) (hw : ∀ S ⊆ Pf k, w S ≤ 4) (h0 : w ∅ ≤ 1)
    (h1 : ∀ z : ℕ → ℕ, z 3 = 0 → ∀ S ⊆ supp (Pf k) z, S.card = 1 → w S ≤ 1) :
    fullK π B qs0 T w k ≤
      binK π B L qs0 T w k + deltaK qs0 T L w0 k + tailK π B L qs0 T k - g5K qs0 T L k := by
  have hG := EY_gain_ge h k hk ha
  have hm : fullK π B qs0 T w k ≤ EY π B (before k) (fun z =>
      (if tCnt (Pf k) z < L then cR (tAt qs0 T k) (dAt qs0 T k) (nBin w (Pf k) z) else 0) +
      ((if jSum (Pf k) z < L then psi w0 (tAt qs0 T k) (dAt qs0 T k) (jSum (Pf k) z) else 0) -
        (if tCnt (Pf k) z < L then psi w0 (tAt qs0 T k) (dAt qs0 T k) (tCnt (Pf k) z) else 0)) +
      (if L ≤ jSum (Pf k) z then psi w0 (tAt qs0 T k) (dAt qs0 T k) (jSum (Pf k) z) else 0) -
      (if z 3 = 0 then
        chi (tAt qs0 T k) (dAt qs0 T k) (jSum (Pf k) z) -
          (if tCnt (Pf k) z < L then chi (tAt qs0 T k) (dAt qs0 T k) (tCnt (Pf k) z) else 0)
        else 0)) (fun _ => 0) := by
    unfold fullK
    apply EY_mono π B h.nonneg
    intro z
    have hw' : ∀ S ⊆ supp (Pf k) z, w S ≤ 4 := fun S hS => hw S (hS.trans (supp_sub _ _))
    by_cases hz : z 3 = 0
    · rw [if_pos hz]
      have := pt_mode1 (tAt qs0 T k) (dAt qs0 T k) L w (Pf k) z hw' h0 (h1 z hz)
      simp only [chi_eq] at *
      split_ifs at this ⊢ <;> linarith
    · rw [if_neg hz, sub_zero]
      exact pt_mode0 _ _ L w (Pf k) z hw' h0
  rw [EY_sub, EY_add, EY_add, EY_delta h k w0] at hm
  unfold binK tailK
  linarith

end stage

end ListMath

end NDCS
