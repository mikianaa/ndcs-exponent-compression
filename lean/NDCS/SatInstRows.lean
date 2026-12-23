/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Real-valued one-centre row and deduction expectations.
-/
import NDCS.SatInstAlign

namespace NDCS
namespace SatInst

open Finset Slice GridCase GridBridge GridCert CertStep GridRun GridSat

theorem pexp_zero : ∀ (L : List (ℝ × Bool)), pexp (fun _ _ => 0) L = 0
  | [] => rfl
  | (a,b) :: L => by cases b <;> rw [pexp_cons] <;> simp [sh, pexp_zero L]

theorem pexp_div (g : ℕ → ℕ → ℝ) (d : ℝ) :
    ∀ (L : List (ℝ × Bool)), pexp (fun i j => g i j / d) L = pexp g L / d
  | [] => rfl
  | (a,b) :: L => by
    rw [pexp_cons, pexp_cons, pexp_div g d L]
    have e : sh b (fun i j => g i j / d) = fun i j => sh b g i j / d := by cases b <;> rfl
    rw [e, pexp_div (sh b g) d L]
    ring

theorem pexp_ite (b : Bool) (g : ℕ → ℕ → ℝ) (L : List (ℝ × Bool)) :
    pexp (fun i j => if b then 0 else g i j) L = if b then 0 else pexp g L := by
  cases b <;> simp [pexp_zero]

theorem core_one_avg (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)]
    [∀ i, Nonempty (Rc i)] (r1 : ℕ) (hr : Fintype.card (Rc 0) = r1 + 1)
    (F : ℝ → ℝ) :
    Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) 1 (fun U => F (U 0)) (fun _ => 0) =
      ((r1 : ℝ) * F 0 + F 1) / (r1 + 1) := by
  simp only [Ex, sum_range_succ, range_one, sum_singleton, Nat.cast_zero, Nat.cast_one,
    Function.update_self, lawC_zero, lawC_one, hr, Nat.cast_add, Nat.cast_one]
  have h : (r1 : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem sat_row_eq (P t r1 m : ℕ) (ht : t ≤ P) (s : Finset ℕ) (v : ℕ → ℝ) :
    rowsExactOn ((satRows r1 m).map CRow.toRow) t (2*P-t) s v =
      (r1 : ℝ) * (∑ j ∈ s, v j * phi P t (2 ^ j)) +
      ∑ j ∈ s, v j * phi P t ((1+(m : ℝ))*2 ^ j) := by
  simp only [rowsExactOn, satRows, CRow.toRow, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Nat.cast_one, one_mul]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro j _
    unfold rowPhi phi
    push_cast [Nat.cast_sub (show t ≤ 2*P by omega)]
    ring_nf
  · apply sum_congr rfl
    intro j _
    unfold rowPhi phi
    push_cast [Nat.cast_sub (show t ≤ 2*P by omega)]
    ring_nf

theorem satFull_eq_sum (skip T qs : List ℕ) (k₀ r1 m : ℕ) (s : Finset ℕ)
    (q P t : ℕ → ℕ) (K : ℕ) (hK : K = (stagesOf skip T qs k₀).length)
    (hq : ∀ k < K, q k = sq (stagesOf skip T qs k₀) k)
    (hP : ∀ k < K, P k = stageP (q k))
    (ht : ∀ k < K, t k = stt (stagesOf skip T qs k₀) k)
    (htle : ∀ k, t k ≤ P k) :
    satFull skip T r1 m s qs k₀ delta0 =
      ∑ k ∈ range K, ((r1 : ℝ) * (∑ j ∈ s, iterConv (fullLaw q P t) k j * phi (P k) (t k) (2 ^ j)) +
        ∑ j ∈ s, iterConv (fullLaw q P t) k j * phi (P k) (t k) ((1+(m : ℝ))*2 ^ j)) := by
  set st := stagesOf skip T qs k₀
  have hmem : ∀ k < K, st.getD k (0,0,0) ∈ st := by
    intro k hk
    have hk' : k < st.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    exact List.getElem_mem _
  have hd : ∀ k < K, std st k = 2 * P k - t k := by
    intro k hk
    rw [hP k hk, hq k hk, ht k hk]
    exact stagesOf_d skip T qs k₀ _ (hmem k hk)
  unfold satFull
  rw [exactCapOn_eq_capList _ skip T _ _ (fun _ _ => false) _ qs k₀ 0 delta0
    (by simp), capList_eq_sum, ← hK]
  simp only [range_zero, sum_empty, add_zero]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  have hlaw : iterConvV (stLaw st) delta0 k = iterConv (fullLaw q P t) k := by
    rw [← iterConv_eq]
    apply iterConv_congr
    intro i hi
    have hiK : i < K := by omega
    simp only [stLaw, fullLaw]
    rw [← hq i hiK, hd i hiK, ← hP i hiK]
  rw [hlaw, ← ht k hk', hd k hk']
  exact sat_row_eq (P k) (t k) r1 m (htle k) s _

theorem qDed_eq_sum (skip T qs : List ℕ) (k₀ m : ℕ)
    (q P t : ℕ → ℕ) (Q : ℕ → Bool) (K : ℕ)
    (hK : K = (stagesOf skip T qs k₀).length)
    (hq : ∀ k < K, q k = sq (stagesOf skip T qs k₀) k)
    (hP : ∀ k < K, P k = stageP (q k))
    (ht : ∀ k < K, t k = stt (stagesOf skip T qs k₀) k)
    (hPpos : ∀ k, 0 < P k) (htle : ∀ k, t k ≤ P k) :
    qDed skip T m Q qs k₀ [] =
      ∑ k ∈ range K, if Q (q k) then 0 else
        pexp (cmin (t k) m) (satList q (deltaS P t) (fun i => Q (q i)) k) /
          (2 * (P k : ℝ) - t k) := by
  set st := stagesOf skip T qs k₀
  rw [qDed_eq_dedList, dedList_eq_sum, ← hK]
  simp only [List.reverse_nil, List.append_nil]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  have hmem : st.getD k (0,0,0) ∈ st := by
    have hk'' : k < st.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'', Option.getD_some]
    exact List.getElem_mem _
  have hd : std st k = 2 * P k - t k := by
    rw [hP k hk', hq k hk', ht k hk']
    exact stagesOf_d skip T qs k₀ _ hmem
  rw [stageHist_eq_satList skip T qs k₀ q P t Q K hK hq hP ht hPpos htle k hk'.le,
    ← hq k hk', ← ht k hk', hd, Nat.cast_sub (by have := htle k; omega)]
  push_cast
  rfl

end SatInst
end NDCS


