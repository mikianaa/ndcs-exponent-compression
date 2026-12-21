/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Glue for the grid cases: the criterion in the form bounded by the certificate program

`NDCS.GridCase.grid_criterion` (`NDCS/GridCase.lean`) gives, for a covering family on a grid slice,
`1 ≤ coreMass + ∑_k E_I E_Y φ_{q_k}(H(I) 2^{J'_k})`. This file rewrites the right side in exactly the
form whose truncated part is bounded by the certificate program of `NDCS/GridCert.lean`
(`GridCert.grid_sound_norm`):

> **`grid_cert_criterion`.**
> `1 ≤ coreMass + GridCert.exactGo rows skip T L qs k₀ δ₀ / norm + ∑_k tailCost_k`,

where
* the stages are the primes of the list `qs` not in `skip`, in order, the first one having paper index
  `k₀` (`stagesOf`): stage `k` has `q_k`, `t_k = stageT T k' (stageP q_k)` and
  `d_k = stageD T k' q_k = 2P_k - t_k` (`k'` its paper index), exactly as in `GridCert.exactOn`;
* `rows = patRows rs parts mult nC` are the rows of the core patterns, `norm = ∏ r_i`
  (`NDCS/GridCaseRows.lean`; for a concrete case they are `GridCert.tables …`, checked by `decide`);
* `tailCost_k = E_I ∑_{L ≤ j < N} Pr(J'_k = j) φ_{q_k}(H(I) 2^j)` is the mass of `J'` at `j ≥ L`,
  which the program does not claim (Section 8 of the paper bounds it by the `8^{J'}/4^L` estimate).

The truncation `R_i` of the paper's `Y_i` must be `1` at the stages with `q = P` (the binary law of
`CertStep.lawPt`) and at least `L` elsewhere, so that the masses below `L` agree with the exact
masses of `GridCert.exactOn` (`NDCS/GridCaseMass.lean`).

Chaining with `GridCert.grid_sound_norm`: `(core + exactGo …) / norm ≤ ⌈base / norm⌉ / W`, and
`coreMass ≤ core / norm` (`coreMass_le_points`), a certified value below one minus the tail bound
contradicts coverage.
-/
import NDCS.GridCaseRows

namespace NDCS

namespace GridCase

open Finset CertStep GridCert Slice

set_option linter.unusedSectionVars false

/-! ## The stages of the certificate -/

/-- The non-skipped stages `(q, t, d)` of the list `qs`, the first having paper index `k`. -/
def stagesOf (skip T : List ℕ) : List ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | [], _ => []
  | q :: qs, k =>
    if q ∈ skip then stagesOf skip T qs (k + 1)
    else (q, stageT T k (stageP q), stageD T k q) :: stagesOf skip T qs (k + 1)

/-- The exact quantity of `GridCert.exactOn`, over an explicit list of stages. -/
noncomputable def exactList (rows : List Row) (s : Finset ℕ) : List (ℕ × ℕ × ℕ) → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | x :: st, v => rowsExactOn rows x.2.1 x.2.2 s v +
      exactList rows s st (conv (lawPt x.1 (stageP x.1) x.2.2) v)

theorem exactOn_eq_exactList (rows : List Row) (skip T : List ℕ) (s : Finset ℕ) :
    ∀ qs k v, exactOn rows skip T s qs k v = exactList rows s (stagesOf skip T qs k) v
  | [], _, _ => rfl
  | q :: qs, k, v => by
    simp only [exactOn, stagesOf]
    split_ifs
    · exact exactOn_eq_exactList rows skip T s qs (k + 1) v
    · simp only [exactList]
      rw [exactOn_eq_exactList rows skip T s qs (k + 1)]

theorem stagesOf_d (skip T : List ℕ) :
    ∀ qs k, ∀ x ∈ stagesOf skip T qs k, x.2.2 = 2 * stageP x.1 - x.2.1
  | [], _, x, hx => by simp [stagesOf] at hx
  | q :: qs, k, x, hx => by
    simp only [stagesOf] at hx
    split_ifs at hx
    · exact stagesOf_d skip T qs (k + 1) x hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · exact stagesOf_d skip T qs (k + 1) x hx

theorem stagesOf_t (skip T : List ℕ) :
    ∀ qs k, ∀ x ∈ stagesOf skip T qs k, x.2.1 ≤ stageP x.1
  | [], _, x, hx => by simp [stagesOf] at hx
  | q :: qs, k, x, hx => by
    simp only [stagesOf] at hx
    split_ifs at hx
    · exact stagesOf_t skip T qs (k + 1) x hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact stageT_le _ _ _
      · exact stagesOf_t skip T qs (k + 1) x hx

/-- The prime, `t` and `d` of stage `k` of a list of stages. -/
def sq (st : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ := (st.getD k (0, 0, 0)).1
def stt (st : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ := (st.getD k (0, 0, 0)).2.1
def std (st : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ := (st.getD k (0, 0, 0)).2.2

/-- The law of `Y` at stage `k` in the certificate. -/
noncomputable def stLaw (st : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ → ℝ :=
  lawPt (sq st k) (stageP (sq st k)) (std st k)

/-- Iterated convolution from `v`. -/
noncomputable def iterConvV (p : ℕ → ℕ → ℝ) (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => v
  | k + 1 => conv (p k) (iterConvV p v k)

theorem iterConvV_succ (p : ℕ → ℕ → ℝ) (v : ℕ → ℝ) :
    ∀ k, iterConvV p v (k + 1) = iterConvV (fun i => p (i + 1)) (conv (p 0) v) k
  | 0 => rfl
  | k + 1 => by
    show conv (p (k + 1)) (iterConvV p v (k + 1)) = conv (p (k + 1)) _
    rw [iterConvV_succ p v k]

theorem iterConv_eq (p : ℕ → ℕ → ℝ) : ∀ k, iterConv p k = iterConvV p delta0 k
  | 0 => rfl
  | k + 1 => by simp only [iterConv, iterConvV, iterConv_eq p k]

theorem exactList_eq_sum (rows : List Row) (s : Finset ℕ) :
    ∀ (st : List (ℕ × ℕ × ℕ)) (v : ℕ → ℝ), exactList rows s st v =
      ∑ k ∈ range st.length, rowsExactOn rows (stt st k) (std st k) s (iterConvV (stLaw st) v k)
  | [], _ => by simp [exactList]
  | x :: st, v => by
    rw [exactList, exactList_eq_sum rows s st, List.length_cons, sum_range_succ']
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [iterConvV_succ]
    rfl

/-! ## Linearity -/

theorem Ex_add (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ) :
    ∀ K (f g : (ℕ → ℝ) → ℝ) v, Ex π B val K (fun w => f w + g w) v =
      Ex π B val K f v + Ex π B val K g v
  | 0, _, _, _ => rfl
  | K + 1, f, g, v => by
    simp only [Ex, Ex_add π B val K f g, mul_add, sum_add_distrib]

/-! ## Masses below `L` for a range of stages -/

theorem massY_eq_iterConv_lt (π : ℕ → ℕ → ℝ) (R : ℕ → ℕ) (p : ℕ → ℕ → ℝ) (L K : ℕ)
    (h : ∀ i < K, ∀ y < L, lawT π R i y = p i y) : ∀ k ≤ K, ∀ j < L, massY π R k j = iterConv p k j
  | 0, _, j, _ => rfl
  | k + 1, hk, j, hj => by
    simp only [massY, iterConv, conv]
    apply sum_congr rfl
    intro y hy
    have hy' := mem_range.1 hy
    rw [h k (by omega) y (by omega), massY_eq_iterConv_lt π R p L K h k (by omega) (j - y) (by omega)]

/-! ## The core-only charge -/

open Classical in
/-- The core-only charge is at most the total core mass of the core-only classes. -/
theorem coreMass_le_points {Ω₀ : Type} [Fintype Ω₀] {Y' : ℕ → Type} {ι : Type*} (μ₀ : Ω₀ → ℝ)
    (hμ₀ : ∀ x, 0 ≤ μ₀ x) (I : Finset ι) (cls : ι → SClass Ω₀ Y') :
    coreMass μ₀ I cls ≤ ∑ l ∈ I.filter (fun l => (cls l).stage = none), ∑ ω ∈ (cls l).F, μ₀ ω := by
  unfold coreMass
  calc ∑ ω, (if coreCov I cls ω then μ₀ ω else 0)
      ≤ ∑ ω, ∑ l ∈ I.filter (fun l => (cls l).stage = none), (if ω ∈ (cls l).F then μ₀ ω else 0) := by
        apply sum_le_sum
        intro ω _
        split_ifs with hc
        · obtain ⟨l, hl, hs, hω⟩ := hc
          have hmem : l ∈ I.filter (fun l => (cls l).stage = none) := mem_filter.2 ⟨hl, hs⟩
          rw [← add_sum_erase _ _ hmem, if_pos hω]
          have : 0 ≤ ∑ x ∈ (I.filter (fun l => (cls l).stage = none)).erase l,
              (if ω ∈ (cls x).F then μ₀ ω else 0) :=
            sum_nonneg fun x _ => by split_ifs <;> simp [hμ₀ ω]
          linarith
        · exact sum_nonneg fun x _ => by split_ifs <;> simp [hμ₀ ω]
    _ = ∑ l ∈ I.filter (fun l => (cls l).stage = none), ∑ ω ∈ (cls l).F, μ₀ ω := by
        rw [sum_comm]
        apply sum_congr rfl
        intro l _
        rw [← sum_filter]
        congr 1
        ext ω; simp

/-- Every core point has mass `∏_{i<k} 1/r_i`: a core-only class fixing all core digits costs
`1 / ∏ r_i` ("Initial core-only classes remaining on this grid cost at most their number divided by
`∏_i r_i`"). -/
theorem mCore_eq (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] :
    ∀ k (x : Space Unit Rc k), mCore Rc k x = ∏ i ∈ range k, (1 / (Fintype.card (Rc i) : ℝ))
  | 0, _ => by simp [mCore]
  | k + 1, x => by rw [prod_range_succ, ← mCore_eq Rc k x.1]; rfl

/-! ## The criterion in the certificate's form -/

section cert

variable {ι : Type*} {κ : Type*} [DecidableEq κ]
variable {Rc : ℕ → Type} [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)] [∀ i, Nonempty (Rc i)]
variable {Y : ℕ → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]
variable {nC K : ℕ} {I : Finset ι} {cls : ι → SClass (Space Unit Rc nC) Y}
variable {q e P t R : ℕ → ℕ} {key : ι → κ} {Acore : ι → (i : ℕ) → Finset (Rc i)}
variable {cpart : ι → Finset ℕ} {parts : Finset (Finset ℕ)} {mult : Finset ℕ → ℕ}

/-- The truncation point used for the full sum over `J'`. -/
def Ntot (R : ℕ → ℕ) (K L : ℕ) : ℕ := L + ∑ i ∈ range K, R i + 1

/-- The part of the stage cost at `J' ≥ L`, not claimed by the certificate program. -/
noncomputable def tailCost (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] (nC : ℕ) (q P t R : ℕ → ℕ)
    (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ) (K L k : ℕ) : ℝ :=
  Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) nC
    (fun I => ∑ j ∈ Ico L (Ntot R K L), massY (lawY q P t R) R k j *
      phi (P k) (t k) (Hr parts mult I * 2 ^ j)) (fun _ => 0)

theorem sum_range_lt_Ntot (R : ℕ → ℕ) (K L k : ℕ) (hk : k ≤ K) :
    ∑ i ∈ range k, R i < Ntot R K L := by
  have : ∑ i ∈ range k, R i ≤ ∑ i ∈ range K, R i :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk) fun _ _ _ => Nat.zero_le _
  unfold Ntot; omega

/-- **The grid criterion in the form of the certificate.** -/
theorem grid_cert_criterion (h : GridHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult)
    (skip T qs : List ℕ) (k₀ L : ℕ) (hK : K = (stagesOf skip T qs k₀).length)
    (hq : ∀ k < K, q k = sq (stagesOf skip T qs k₀) k)
    (hP : ∀ k < K, P k = stageP (q k))
    (ht : ∀ k < K, t k = stt (stagesOf skip T qs k₀) k)
    (hR1 : ∀ k < K, q k = P k → R k = 1) (hRL : ∀ k < K, q k ≠ P k → L ≤ R k)
    (rs : List ℕ) (hrs : ∀ i < nC, Fintype.card (Rc i) = rs.getD i 0) :
    1 ≤ coreMass (mCore Rc nC) I cls +
      exactGo (patRows rs parts mult nC) skip T L qs k₀ delta0 / (normR rs nC : ℝ) +
      ∑ k ∈ range K, tailCost Rc nC q P t R parts mult K L k := by
  set st := stagesOf skip T qs k₀
  have hmain := grid_criterion h
  -- the stage data of `st`
  have hmem : ∀ k < K, st.getD k (0, 0, 0) ∈ st := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  have hd : ∀ k < K, std st k = 2 * P k - t k := fun k hk => by
    rw [hP k hk, ht k hk, hq k hk]
    exact stagesOf_d skip T qs k₀ _ (hmem k hk)
  have hlaw : ∀ i < K, ∀ y < L, lawT (lawY q P t R) R i y = stLaw st i y := by
    intro i hi y hy
    rw [lawT_lawY_eq_lawPt q P t R L i (h.P_pos i) (h.t_le i) (by have := h.q_two i; omega)
      (hR1 i hi) (hRL i hi) y hy]
    unfold stLaw
    rw [← hq i hi, ← hP i hi, hd i hi]
  -- each stage cost splits into the part below `L` and the tail
  have hsplit : ∀ k < K, stageCost Rc nC q P t R parts mult k =
      rowsExactOn (patRows rs parts mult nC) (stt st k) (std st k) (range L)
          (iterConvV (stLaw st) delta0 k) / (normR rs nC : ℝ) +
        tailCost Rc nC q P t R parts mult K L k := by
    intro k hk
    unfold stageCost tailCost
    have hN := sum_range_lt_Ntot R K L k hk.le
    have hLN : L ≤ Ntot R K L := by unfold Ntot; omega
    have hin : ∀ Ic : ℕ → ℝ,
        Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
          (fun v => phi (P k) (t k) (Hr parts mult Ic * ∏ i ∈ range k, v i)) (fun _ => 1) =
        (fun x => ∑ j ∈ range L, iterConvV (stLaw st) delta0 k j *
            phi (P k) (t k) (x * 2 ^ j)) (Hr parts mult Ic) +
          ∑ j ∈ Ico L (Ntot R K L), massY (lawY q P t R) R k j *
            phi (P k) (t k) (Hr parts mult Ic * 2 ^ j) := by
      intro Ic
      have := Ex_pow_mass (lawY q P t R) R k (Ntot R K L) hN
        (fun x => phi (P k) (t k) (Hr parts mult Ic * x)) (fun _ => 1)
      simp only at this
      rw [this, ← sum_range_add_sum_Ico _ hLN]
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [massY_eq_iterConv_lt _ R (stLaw st) L K hlaw k hk.le j (mem_range.1 hj), iterConv_eq]
    simp only [hin]
    rw [Ex_add]
    congr 1
    have key := Ex_core_rows Rc rs parts mult nC hrs h.parts_sub
      (fun x => ∑ j ∈ range L, iterConvV (stLaw st) delta0 k j * phi (P k) (t k) (x * 2 ^ j))
    simp only at key
    rw [key]
    congr 1
    unfold rowsExactOn
    apply congrArg
    apply List.map_congr_left
    intro ρ hρ
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hρ
    simp only
    congr 1
    apply sum_congr rfl
    intro j _
    rw [hd k hk, ← ht k hk, rowPhi_zero (t k) (P k) _ _ (by have := h.t_le k; omega)]
  -- assemble
  refine hmain.trans (le_of_eq ?_)
  rw [add_assoc]
  congr 1
  rw [sum_congr rfl fun k hk => hsplit k (mem_range.1 hk), sum_add_distrib, ← sum_div]
  congr 2
  unfold exactGo
  rw [exactOn_eq_exactList, exactList_eq_sum, ← hK]

end cert

end GridCase

end NDCS
