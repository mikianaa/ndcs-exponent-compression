/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 5: the probabilistic glue for the grid cases with caps (eq:cap)

Section 5 of the paper refines the count `H 2^{J'}` by caps: "For fixed `S`, count the distinct
outside primes `q` for which a modulus with exactly that core part and outside factor `q^b` occurs.
[...] Denote a bound by `c_S`. For the parts where a cap is used, put `R = ∑ z_S`, summing only capped
parts, and `M = H 2^{J'} - R`. Start with `φ_q(M)`. If a capped part is present at this stage, add
`(z_S / R)(φ_q(M + R) - φ_q(M))` (eq:cap), with zero contribution for `R = 0`. Convexity bounds the
intermediate value by this chord. After taking expectations add only the `c_S` largest increments for
each part across stages."

This file proves this in the setting of `NDCS/GridCase.lean`.

## Hypotheses (`GridCapHyp`, extending `GridHyp`)

* `Kc ⊆ parts`: the capped parts; `z_S(I) = m_S ∏_{c ∈ S} I_c` (`zS`), `R(I) = ∑_{S ∈ Kc} z_S(I)`
  (`Rcap`).
* `pres S ⊆ range K`: the stages at which the capped part `S` is present (a modulus
  `(∏_{c ∈ S} c) q_k^b` occurs), with `|pres S| ≤ c_S` (`pres_card`). The bound `c_S` is supplied by
  `NDCS.cap_card_digits` / `NDCS.CapSlice.cap_slice_digits` (at most `∏_{i ∈ S} r_i`).
* `count_cap`: at stage `k`, the number of active keys is at most
  `H(βc) ∏_{i<k} (1 + β_i) - R(βc) + ∑_{S ∈ Kc present at k} z_S(βc)`: a capped part that is absent
  at stage `k` contributes no key with ordinary part `1`. This is the envelope
  (`NDCS.envelope_lists`) with the `m_S ∏ I_c` keys of ordinary part `1` removed for the absent
  capped parts. (It implies `GridHyp.count`.)

## Results

* `stage_le_cap`: **eq:cap at one stage, after expectations.** The aligned stage term is at most
  `E φ_{q_k}(M) + ∑_{S ∈ Kc present at k} E[(z_S/R)(φ_{q_k}(M + R) - φ_{q_k}(M))]` with
  `M = H(I) 2^{J'} - R(I)`. The pointwise chord bound is `NDCS.phi_cap_split`; the majorization
  `1 + X_i → 2^{Y_i}` is applied to the *whole* right side, which at fixed `I` is
  `(1 - Θ) φ(M) + Θ φ(M + R)` with `Θ = ∑_{present} z_S / R ∈ [0, 1]`, hence separately convex and
  nondecreasing in each coordinate (the increments alone are not convex, so this order matters).
* `grid_cap_criterion`: **the criterion with caps.** For all thresholds `λ_S ≥ 0`,
  `1 ≤ coreMass + ∑_k E φ_{q_k}(M_k) + ∑_{S ∈ Kc} (c_S λ_S + ∑_{k<K} (g_{S,k} - λ_S)₊)`,
  where `g_{S,k}` is the expected increment of `S` at stage `k` (`capInc`). With `λ_S` the `c_S`-th
  largest `g_{S,k}` the last sum is the sum of the `c_S` largest increments (`NDCS.sum_le_cap`).
-/
import NDCS.GridCase

namespace NDCS

namespace GridCase

open Finset Slice

set_option linter.unusedSectionVars false

/-! ## The cost with caps -/

/-- `z_S(I) = m_S ∏_{c ∈ S} I_c`. -/
noncomputable def zS (mult : Finset ℕ → ℕ) (I : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  (mult S : ℝ) * ∏ c ∈ S, I c

/-- `R(I) = ∑_{S ∈ Kc} z_S(I)`. -/
noncomputable def Rcap (Kc : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ) (I : ℕ → ℝ) : ℝ :=
  ∑ S ∈ Kc, zS mult I S

/-- The right side of eq:cap at count `H x`: `φ(M) + ∑_{S ∈ A} (z_S/R)(φ(M + R) - φ(M))`,
`M = H x - R`. -/
noncomputable def capPhi (P t : ℝ) (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ)
    (Kc A : Finset (Finset ℕ)) (I : ℕ → ℝ) (x : ℝ) : ℝ :=
  phi P t (Hr parts mult I * x - Rcap Kc mult I) +
    ∑ S ∈ A, zS mult I S / Rcap Kc mult I *
      (phi P t (Hr parts mult I * x - Rcap Kc mult I + Rcap Kc mult I) -
        phi P t (Hr parts mult I * x - Rcap Kc mult I))

theorem zS_nonneg (mult : Finset ℕ → ℕ) (I : ℕ → ℝ) (hI : ∀ c, 0 ≤ I c) (S : Finset ℕ) :
    0 ≤ zS mult I S :=
  mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun c _ => hI c)

/-- `x ↦ φ_q(a x + b)` with `a ≥ 0` lies below its chords and is nondecreasing. -/
theorem chordMono_phi_affine (P t a b : ℝ) (hd : 0 < 2 * P - t) (ha : 0 ≤ a) (lo hi : ℝ) :
    ChordMono (fun x => phi P t (a * x + b)) lo hi := by
  constructor
  · intro x0 x x1 _ hx0 hx1 _ hlt
    have hθ0 : 0 ≤ (x - x0) / (x1 - x0) := div_nonneg (by linarith) (by linarith)
    have hθ1 : (x - x0) / (x1 - x0) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hc := (phi_convexOn P t hd).2 (Set.mem_univ (a * x0 + b)) (Set.mem_univ (a * x1 + b))
      (sub_nonneg.2 hθ1) hθ0 (by ring)
    have hpt : (1 - (x - x0) / (x1 - x0)) • (a * x0 + b) + ((x - x0) / (x1 - x0)) • (a * x1 + b) =
        a * x + b := by
      have hne : x1 - x0 ≠ 0 := by linarith
      simp only [smul_eq_mul]; field_simp; ring
    rw [hpt] at hc
    simp only [smul_eq_mul] at hc
    simp only
    linarith
  · intro x0 x1 _ h _
    have := mul_le_mul_of_nonneg_left h ha
    exact phi_mono P t hd (by linarith)

/-- Nonnegative combinations of two functions below their chords. -/
theorem chordMono_add2 (F₁ F₂ : ℝ → ℝ) (c₁ c₂ lo hi : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (hF₁ : ChordMono F₁ lo hi) (hF₂ : ChordMono F₂ lo hi) :
    ChordMono (fun x => c₁ * F₁ x + c₂ * F₂ x) lo hi := by
  have := chordMono_sum (univ : Finset Bool) (fun b => if b then c₂ else c₁)
    (fun b _ => by cases b <;> simp [h₁, h₂]) (fun b => if b then F₂ else F₁) lo hi
    (fun b _ => by cases b <;> simpa using ‹_›)
  simpa [Fintype.sum_bool, add_comm] using this

/-- The capped cost as a combination `(1 - Θ) φ(M) + Θ φ(M + R)`. -/
theorem capPhi_eq (P t : ℝ) (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ)
    (Kc A : Finset (Finset ℕ)) (I : ℕ → ℝ) (x : ℝ) :
    capPhi P t parts mult Kc A I x =
      (1 - ∑ S ∈ A, zS mult I S / Rcap Kc mult I) *
          phi P t (Hr parts mult I * x - Rcap Kc mult I) +
        (∑ S ∈ A, zS mult I S / Rcap Kc mult I) *
          phi P t (Hr parts mult I * x - Rcap Kc mult I + Rcap Kc mult I) := by
  unfold capPhi
  rw [← sum_mul]
  ring

/-- The capped cost lies below its chords and is nondecreasing in `x` (at fixed `I ≥ 0`). -/
theorem chordMono_capPhi (P t : ℝ) (hd : 0 < 2 * P - t) (parts : Finset (Finset ℕ))
    (mult : Finset ℕ → ℕ) (Kc A : Finset (Finset ℕ)) (hA : A ⊆ Kc) (I : ℕ → ℝ)
    (hI : ∀ c, 0 ≤ I c) (a : ℝ) (ha : 0 ≤ a) (hi : ℝ) :
    ChordMono (fun x => capPhi P t parts mult Kc A I (a * x)) 1 hi := by
  have hH : 0 ≤ Hr parts mult I := Hr_nonneg _ _ _ hI
  have hz : ∀ S, 0 ≤ zS mult I S := zS_nonneg mult I hI
  have hR0 : 0 ≤ Rcap Kc mult I := sum_nonneg fun S _ => hz S
  have hΘ0 : 0 ≤ ∑ S ∈ A, zS mult I S / Rcap Kc mult I :=
    sum_nonneg fun S _ => div_nonneg (hz S) hR0
  have hΘ1 : ∑ S ∈ A, zS mult I S / Rcap Kc mult I ≤ 1 := by
    rw [← sum_div]
    have hle : ∑ S ∈ A, zS mult I S ≤ Rcap Kc mult I :=
      sum_le_sum_of_subset_of_nonneg hA fun S _ _ => hz S
    rcases hR0.lt_or_eq with hR | hR
    · rw [div_le_one hR]; exact hle
    · rw [← hR, div_zero]; norm_num
  have heq : (fun x => capPhi P t parts mult Kc A I (a * x)) = fun x =>
      (1 - ∑ S ∈ A, zS mult I S / Rcap Kc mult I) *
          phi P t ((Hr parts mult I * a) * x + -Rcap Kc mult I) +
        (∑ S ∈ A, zS mult I S / Rcap Kc mult I) *
          phi P t ((Hr parts mult I * a) * x + (-Rcap Kc mult I + Rcap Kc mult I)) := by
    funext x
    rw [capPhi_eq]
    congr 3 <;> ring
  rw [heq]
  exact chordMono_add2 _ _ _ _ 1 hi (by linarith) hΘ0
    (chordMono_phi_affine P t _ _ hd (mul_nonneg hH ha) 1 hi)
    (chordMono_phi_affine P t _ _ hd (mul_nonneg hH ha) 1 hi)

/-! ## The hypotheses with caps -/

section hyp

variable {ι : Type*} {κ : Type*} [DecidableEq κ]
variable (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)] [∀ i, Nonempty (Rc i)]
variable (Y : ℕ → Type) [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]

/-- **The abstract grid hypotheses with caps**, see the module docstring. -/
structure GridCapHyp (nC K : ℕ) (I : Finset ι) (cls : ι → SClass (Space Unit Rc nC) Y)
    (q e P t R : ℕ → ℕ) (key : ι → κ) (Acore : ι → (i : ℕ) → Finset (Rc i))
    (cpart : ι → Finset ℕ) (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ)
    (Kc : Finset (Finset ℕ)) (pres : Finset ℕ → Finset ℕ) (cap : Finset ℕ → ℕ) : Prop
    extends GridHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult where
  /-- The capped parts are parts of `H`. -/
  capped_sub : Kc ⊆ parts
  /-- The stages at which a capped part is present. -/
  pres_sub : ∀ S ∈ Kc, pres S ⊆ range K
  /-- **The cap**: a capped part is present at no more than `c_S` stages. -/
  pres_card : ∀ S ∈ Kc, (pres S).card ≤ cap S
  /-- **The count with caps.** -/
  count_cap : ∀ k < K, ∀ βc β : ℕ → ℕ, (∀ c, βc c ≤ 1) →
    ((((I.filter fun l => (cls l).stage = some k).filter fun l =>
        (∀ i < k, (cls l).d i ≤ β i) ∧ ∀ c ∈ cpart l, 1 ≤ βc c).image key).card : ℝ) ≤
      Hr parts mult (fun c => (βc c : ℝ)) * ∏ i ∈ range k, (1 + (β i : ℝ)) -
        Rcap Kc mult (fun c => (βc c : ℝ)) +
        ∑ S ∈ Kc.filter (fun S => k ∈ pres S), zS mult (fun c => (βc c : ℝ)) S

variable {Rc Y}
variable {nC K : ℕ} {I : Finset ι} {cls : ι → SClass (Space Unit Rc nC) Y}
variable {q e P t R : ℕ → ℕ} {key : ι → κ} {Acore : ι → (i : ℕ) → Finset (Rc i)}
variable {cpart : ι → Finset ℕ} {parts : Finset (Finset ℕ)} {mult : Finset ℕ → ℕ}
variable {Kc : Finset (Finset ℕ)} {pres : Finset ℕ → Finset ℕ} {cap : Finset ℕ → ℕ}

/-- The main part `E_I E_Y φ_{q_k}(H(I) 2^{J'} - R(I))` of the capped stage cost. -/
noncomputable def capMain (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] (nC : ℕ) (q P t R : ℕ → ℕ)
    (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ) (Kc : Finset (Finset ℕ)) (k : ℕ) : ℝ :=
  Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) nC
    (fun I => Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
      (fun v => phi (P k) (t k) (Hr parts mult I * ∏ i ∈ range k, v i - Rcap Kc mult I))
      (fun _ => 1)) (fun _ => 0)

/-- The expected increment `E[(z_S/R)(φ_{q_k}(M + R) - φ_{q_k}(M))]` of the capped part `S` at
stage `k`. -/
noncomputable def capInc (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] (nC : ℕ) (q P t R : ℕ → ℕ)
    (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ) (Kc : Finset (Finset ℕ)) (S : Finset ℕ)
    (k : ℕ) : ℝ :=
  Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) nC
    (fun I => Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
      (fun v => zS mult I S / Rcap Kc mult I *
        (phi (P k) (t k) (Hr parts mult I * ∏ i ∈ range k, v i - Rcap Kc mult I + Rcap Kc mult I) -
          phi (P k) (t k) (Hr parts mult I * ∏ i ∈ range k, v i - Rcap Kc mult I)))
      (fun _ => 1)) (fun _ => 0)

theorem Ex_add' (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ) :
    ∀ K (f g : (ℕ → ℝ) → ℝ) v, Ex π B val K (fun w => f w + g w) v =
      Ex π B val K f v + Ex π B val K g v
  | 0, _, _, _ => rfl
  | K + 1, f, g, v => by
    simp only [Ex, Ex_add' π B val K f g, mul_add, sum_add_distrib]

theorem Ex_finsum (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ) {β : Type*} (A : Finset β)
    (f : β → (ℕ → ℝ) → ℝ) (K : ℕ) (v : ℕ → ℝ) :
    Ex π B val K (fun w => ∑ b ∈ A, f b w) v = ∑ b ∈ A, Ex π B val K (f b) v := by
  have := Ex_sum π B val A (fun _ => 1) f K v
  simpa only [one_mul] using this

/-- The capped cost only depends on the core positions. -/
theorem capPhi_congr (h : GridCapHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult Kc pres cap)
    (P' t' : ℝ) (A : Finset (Finset ℕ)) (hA : A ⊆ Kc) (I₁ I₂ : ℕ → ℝ)
    (hI : ∀ c < nC, I₁ c = I₂ c) :
    capPhi P' t' parts mult Kc A I₁ = capPhi P' t' parts mult Kc A I₂ := by
  have hz : ∀ S ∈ parts, zS mult I₁ S = zS mult I₂ S := fun S hS => by
    unfold zS; congr 1
    exact prod_congr rfl fun c hc => hI c (mem_range.1 (h.parts_sub S hS hc))
  have hH : Hr parts mult I₁ = Hr parts mult I₂ := by
    unfold Hr; congr 1
    exact sum_congr rfl fun S hS => by have := hz S hS; unfold zS at this; exact this
  have hR : Rcap Kc mult I₁ = Rcap Kc mult I₂ :=
    sum_congr rfl fun S hS => hz S (h.capped_sub hS)
  funext x
  unfold capPhi
  rw [hH, hR]
  congr 1
  apply sum_congr rfl
  intro S hS
  rw [hz S (h.capped_sub (hA hS))]

open Classical in
/-- **eq:cap at one stage, after expectations.** -/
theorem stage_le_cap
    (h : GridCapHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult Kc pres cap) (k : ℕ)
    (hk : k < K) :
    rep (mu (mCore Rc nC) (coverAt I cls) (deltaS P t)) (uTail q e (deltaS P t)) (fun i => e i + 1)
        (I.filter (fun l => (cls l).stage = some k)) (fun l => ind (cls l).F)
        (fun l => effD (cls l)) (deltaS P t k) k ({()} : Finset Unit) (fun _ => 1)
        (fun _ l => 1 / (q k : ℝ) ^ (cls l).d k) / (1 - deltaS P t k) ≤
      capMain Rc nC q P t R parts mult Kc k +
        ∑ S ∈ Kc.filter (fun S => k ∈ pres S), capInc Rc nC q P t R parts mult Kc S k := by
  set A := Kc.filter (fun S => k ∈ pres S)
  have hA : A ⊆ Kc := filter_subset _ _
  have hd := h.d_pos k
  refine le_trans (stage_le_gen h.toGridHyp k
    (fun I x => capPhi (P k) (t k) parts mult Kc A I x)
    (fun I₁ I₂ hI => capPhi_congr h _ _ A hA I₁ I₂ hI)
    (fun I hI a ha hi => chordMono_capPhi (P k) (t k) hd parts mult Kc A hA I hI a ha hi) ?_)
    (le_of_eq ?_)
  · intro βc β hβc
    have hz : ∀ S ∈ Kc, 0 ≤ zS mult (fun c => (βc c : ℝ)) S :=
      fun S _ => zS_nonneg mult _ (fun c => Nat.cast_nonneg _) S
    exact phi_cap_split (P k) (t k) hd Kc A hA (zS mult (fun c => (βc c : ℝ))) hz _ _
      (h.count_cap k hk βc β hβc)
  · have hin : ∀ Ic : ℕ → ℝ,
        Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
          (fun v => capPhi (P k) (t k) parts mult Kc A Ic (∏ i ∈ range k, v i)) (fun _ => 1) =
        Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
          (fun v => phi (P k) (t k) (Hr parts mult Ic * ∏ i ∈ range k, v i - Rcap Kc mult Ic))
          (fun _ => 1) +
        ∑ S ∈ A, Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
          (fun v => zS mult Ic S / Rcap Kc mult Ic *
            (phi (P k) (t k) (Hr parts mult Ic * ∏ i ∈ range k, v i - Rcap Kc mult Ic +
                Rcap Kc mult Ic) -
              phi (P k) (t k) (Hr parts mult Ic * ∏ i ∈ range k, v i - Rcap Kc mult Ic)))
          (fun _ => 1) := by
      intro Ic
      unfold capPhi
      rw [Ex_add', Ex_finsum]
    rw [funext hin, Ex_add', Ex_finsum]
    rfl

/-- **The grid criterion with caps.** For all thresholds `λ_S ≥ 0`,
`1 ≤ coreMass + ∑_k E φ_{q_k}(M_k) + ∑_{S ∈ Kc} (c_S λ_S + ∑_{k<K} (g_{S,k} - λ_S)₊)`. -/
theorem grid_cap_criterion
    (h : GridCapHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult Kc pres cap)
    (lam : Finset ℕ → ℝ) (hlam : ∀ S, 0 ≤ lam S) :
    1 ≤ coreMass (mCore Rc nC) I cls + ∑ k ∈ range K, capMain Rc nC q P t R parts mult Kc k +
      ∑ S ∈ Kc, ((cap S : ℝ) * lam S +
        ∑ k ∈ range K, pos (capInc Rc nC q P t R parts mult Kc S k - lam S)) := by
  classical
  have hc := slice_criterion_pow (mCore Rc nC) (mCore_nonneg Rc nC) (mCore_sum Rc nC)
    (deltaS P t) h.delta_lt I cls K h.stage_lt h.covers q e (fun i => by have := h.q_two i; omega)
    h.card_Y h.one_le_qδ h.prefix_ok
  refine hc.trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  refine (sum_le_sum fun k hk => stage_le_cap h k (mem_range.1 hk)).trans ?_
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  have hswap : ∑ k ∈ range K, ∑ S ∈ Kc.filter (fun S => k ∈ pres S),
        capInc Rc nC q P t R parts mult Kc S k =
      ∑ S ∈ Kc, ∑ k ∈ (range K).filter (fun k => k ∈ pres S),
        capInc Rc nC q P t R parts mult Kc S k := by
    simp only [sum_filter]
    exact sum_comm
  rw [hswap]
  apply sum_le_sum
  intro S hS
  apply sum_le_cap (range K) _ (filter_subset _ _) (cap S)
  · refine (card_le_card ?_).trans (h.pres_card S hS)
    intro k hk; exact (mem_filter.1 hk).2
  · exact hlam S

end hyp

end GridCase

end NDCS
