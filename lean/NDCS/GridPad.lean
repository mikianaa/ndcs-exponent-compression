/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Monotone payoff and selection alignment for adding independent dummy stages.
-/
import NDCS.GridBridge
import NDCS.GridChain

namespace NDCS
namespace GridPad

open Finset GridRun GridCert GridBridge CertStep

noncomputable def basePay (rows : List Row) (t d j : ℕ) : ℝ :=
  (rows.map fun ρ => (ρ.w:ℝ) * rowPhi t d ρ.r ρ.h j).sum

noncomputable def incPay (rows : List CRow) (t d i j : ℕ) : ℝ :=
  (rows.map fun ρ => (ρ.w:ℝ) * ((ρ.tags.getD i 0:ℝ) / ρ.r) * capPhi t d ρ.r ρ.h j).sum

noncomputable def stagePay (rows : List CRow) (t d np : ℕ) (sel : ℕ → Bool) (j : ℕ) : ℝ :=
  basePay (rows.map CRow.toRow) t d j + ∑ i ∈ range np, if sel i then incPay rows t d i j else 0

theorem rowPhi_mono' (t d r h : ℕ) : Monotone (rowPhi t d r h) := by
  intro a b hab
  unfold rowPhi pos
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  have he : (2:ℝ)^a ≤ 2^b := pow_le_pow_right₀ (by norm_num) hab
  apply max_le_max ?_ le_rfl
  have hm := mul_le_mul_of_nonneg_left he (show 0≤2*(h:ℝ) by positivity)
  linarith

theorem capPhi_mono' (t d r h : ℕ) : Monotone (capPhi t d r h) := by
  intro a b hab
  unfold capPhi pos
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  apply min_le_min_right
  have he : (2:ℝ)^a ≤ 2^b := pow_le_pow_right₀ (by norm_num) hab
  apply max_le_max ?_ le_rfl
  have hm := mul_le_mul_of_nonneg_left he (show 0≤2*(h:ℝ) by positivity)
  linarith

theorem basePay_mono (rows : List Row) (t d : ℕ) : Monotone (basePay rows t d) := by
  intro a b hab
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [basePay,List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (rowPhi_mono' t d x.r x.h hab) (Nat.cast_nonneg _)) ih

theorem incPay_mono (rows : List CRow) (t d i : ℕ) : Monotone (incPay rows t d i) := by
  intro a b hab
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [incPay,List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (capPhi_mono' t d x.r x.h hab) (by positivity)) ih

theorem basePay_nonneg (rows : List Row) (t d j : ℕ) : 0 ≤ basePay rows t d j := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [basePay,List.map_cons,List.sum_cons]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (rowPhi_nonneg _ _ _ _ _)) ih

theorem incPay_nonneg (rows : List CRow) (t d i j : ℕ) : 0 ≤ incPay rows t d i j := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [incPay,List.map_cons,List.sum_cons]
    exact add_nonneg (mul_nonneg (by positivity) (capPhi_nonneg _ _ _ _ _)) ih

theorem stagePay_mono (rows : List CRow) (t d np : ℕ) (sel : ℕ → Bool) :
    Monotone (stagePay rows t d np sel) := by
  intro a b hab
  unfold stagePay
  apply add_le_add (basePay_mono _ _ _ hab)
  apply sum_le_sum
  intro i hi
  split_ifs
  · exact incPay_mono rows t d i hab
  · rfl

theorem stagePay_nonneg (rows : List CRow) (t d np : ℕ) (sel : ℕ → Bool) (j : ℕ) :
    0 ≤ stagePay rows t d np sel j := by
  unfold stagePay
  apply add_nonneg (basePay_nonneg _ _ _ _)
  apply sum_nonneg
  intro i hi
  split_ifs
  · exact incPay_nonneg _ _ _ _ _
  · rfl

theorem rowsExactOn_pay (rows : List Row) (t d : ℕ) (s : Finset ℕ) (v : ℕ → ℝ) :
    rowsExactOn rows t d s v = ∑ j∈s, v j * basePay rows t d j := by
  induction rows with
  | nil => simp [rowsExactOn,basePay]
  | cons x xs ih =>
    simp only [rowsExactOn,List.map_cons,List.sum_cons,basePay,mul_add]
    simp only [rowsExactOn,basePay,partIncr,incPay,rowIncr] at ih
    rw [sum_add_distrib, ← ih]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl (fun j hj=>by ring)

theorem partIncr_pay (rows : List CRow) (t d i : ℕ) (s : Finset ℕ) (v : ℕ → ℝ) :
    partIncr rows t d i s v = ∑ j∈s, v j * incPay rows t d i j := by
  induction rows with
  | nil => simp [partIncr,incPay]
  | cons x xs ih =>
    simp only [partIncr,List.map_cons,List.sum_cons,incPay,mul_add,rowIncr]
    simp only [rowsExactOn,basePay,partIncr,incPay,rowIncr] at ih
    rw [sum_add_distrib, ← ih]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl (fun j hj=>by ring)

theorem stagePay_eq (rows : List CRow) (t d np : ℕ) (sel : ℕ → Bool) (s : Finset ℕ) (v : ℕ → ℝ) :
    rowsExactOn (rows.map CRow.toRow) t d s v +
      ∑ i∈range np, (if sel i then partIncr rows t d i s v else 0) =
        ∑ j∈s, v j * stagePay rows t d np sel j := by
  rw [rowsExactOn_pay]
  unfold stagePay
  simp only [mul_add,sum_add_distrib]
  congr 1
  have he : ∀ i, (if sel i then partIncr rows t d i s v else 0) =
      ∑ j∈s, v j * (if sel i then incPay rows t d i j else 0) := by
    intro i
    split_ifs
    · exact partIncr_pay _ _ _ _ _ _
    · simp
  simp only [he,mul_sum]
  exact sum_comm

/-- Selection is copied on real stages, and false on every removed stage. -/
def PadOK (big : List ℕ) (sel pad : ℕ → ℕ → Bool) : List ℕ → ℕ → Prop
  | [],_ => True
  | q::qs,k => (∀ i, pad i k = if q∈big then false else sel i k) ∧ PadOK big sel pad qs (k+1)

def paddedSel (big qs : List ℕ) (k₀ : ℕ) (sel : ℕ → ℕ → Bool) (i k : ℕ) : Bool :=
  if qs.getD (k-k₀) 0 ∈ big then false else sel i k

theorem paddedSel_ok (big qs : List ℕ) (k₀ : ℕ) (sel : ℕ → ℕ → Bool) :
    PadOK big sel (paddedSel big qs k₀ sel) qs k₀ := by
  induction qs generalizing k₀ sel with
  | nil => trivial
  | cons q qs ih =>
    simp only [PadOK,paddedSel,Nat.sub_self,List.getD_cons_zero]
    refine ⟨fun _=>trivial,?_⟩
    -- The two masks agree at every later index.
    have hcongr : ∀ (ls : List ℕ) (k : ℕ) (f g : ℕ→ℕ→Bool),
        (∀ i j, k≤j → f i j=g i j) → PadOK big sel f ls k → PadOK big sel g ls k := by
      intro ls; induction ls with
      | nil => simp [PadOK]
      | cons x xs hi =>
        intro k f g he hf
        obtain ⟨h0,h1⟩ := hf
        exact ⟨fun i => (he i k le_rfl).symm.trans (h0 i), hi (k+1) f g (fun i j hj=>he i j (by omega)) h1⟩
    refine hcongr qs (k₀+1) (paddedSel big qs (k₀+1) sel) (paddedSel big (q::qs) k₀ sel) ?_ (ih _ _)
    intro i j hj
    unfold paddedSel
    rw [show j-k₀=(j-(k₀+1))+1 by omega,List.getD_cons_succ]

theorem PadOK.prefix (big : List ℕ) (sel pad : ℕ → ℕ → Bool) (qs rest : List ℕ) (k : ℕ)
    (h : PadOK big sel pad (qs++rest) k) : PadOK big sel pad qs k := by
  induction qs generalizing k with
  | nil => trivial
  | cons q qs ih => exact ⟨h.1,ih (k+1) h.2⟩

theorem activeCount_pad (big small : List ℕ) (hsub : ∀ q∈small,q∈big)
    (sel pad : ℕ → ℕ → Bool) (i : ℕ) :
    ∀ (qs : List ℕ) (k : ℕ), PadOK big sel pad qs k →
      activeCount big sel i qs k = activeCount small pad i qs k
  | [],_,_ => rfl
  | q::qs,k,h => by
    obtain ⟨h0,h1⟩ := h
    rw [activeCount,activeCount,activeCount_pad big small hsub sel pad i qs (k+1) h1,h0]
    by_cases hb : q∈big
    · simp [hb]
    · have hs : q∉small := fun hq=>hb (hsub q hq)
      simp [hb,hs]

end GridPad
end NDCS


