/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Alignment of the exact saturation deduction with the stage-indexed expectations.
-/
import NDCS.SatInstKeys
import NDCS.InstOneSat

namespace NDCS
namespace SatInst

open Finset Slice GridCase GridBridge GridCert CertStep GridRun GridSat

noncomputable def stagePair (Q : ℕ → Bool) (x : ℕ × ℕ × ℕ) : ℝ × Bool :=
  ((2 * (stageP x.1 : ℝ)) / ((x.1 : ℝ) * x.2.2), Q x.1)

noncomputable def stageHist (Q : ℕ → Bool) (st : List (ℕ × ℕ × ℕ)) (k : ℕ) : List (ℝ × Bool) :=
  ((st.take k).map (stagePair Q)).reverse

noncomputable def dedList (m : ℕ) (Q : ℕ → Bool) :
    List (ℕ × ℕ × ℕ) → List (ℝ × Bool) → ℝ
  | [], _ => 0
  | x :: xs, hist =>
    (if Q x.1 then 0 else pexp (cmin x.2.1 m) hist / x.2.2) +
      dedList m Q xs (stagePair Q x :: hist)

theorem qDed_eq_dedList (skip T : List ℕ) (m : ℕ) (Q : ℕ → Bool) :
    ∀ (qs : List ℕ) (k : ℕ) (hist : List (ℝ × Bool)),
      qDed skip T m Q qs k hist = dedList m Q (stagesOf skip T qs k) hist.reverse
  | [], _, _ => rfl
  | q :: qs, k, hist => by
    simp only [qDed, stagesOf]
    by_cases hs : q ∈ skip
    · rw [if_pos hs, if_pos hs]
      exact qDed_eq_dedList skip T m Q qs (k + 1) hist
    · rw [if_neg hs, if_neg hs, dedList, qDed_eq_dedList skip T m Q qs (k + 1)]
      simp only [Prod.fst, Prod.snd]
      rw [pexp_perm (List.reverse_perm hist).symm]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append]
      have ep : (binA T k q, Q q) =
          stagePair Q (q, stageT T k (stageP q), stageD T k q) := by
        simp [stagePair, binA]
      rw [ep]

theorem dedList_eq_sum (m : ℕ) (Q : ℕ → Bool) :
    ∀ (st : List (ℕ × ℕ × ℕ)) (hist : List (ℝ × Bool)),
      dedList m Q st hist = ∑ k ∈ range st.length,
        (if Q (sq st k) then 0 else
          pexp (cmin (stt st k) m) (stageHist Q st k ++ hist) / std st k)
  | [], _ => by simp [dedList]
  | x :: xs, hist => by
    rw [dedList, dedList_eq_sum m Q xs]
    rw [List.length_cons, sum_range_succ']
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro k hk
    have hh : stageHist Q (x :: xs) (k + 1) ++ hist =
        stageHist Q xs k ++ stagePair Q x :: hist := by
      simp [stageHist, List.take_succ_cons, List.reverse_cons, List.append_assoc]
    rw [hh]
    rfl

theorem stageHist_succ (Q : ℕ → Bool) (st : List (ℕ × ℕ × ℕ)) (k : ℕ)
    (hk : k < st.length) :
    stageHist Q st (k + 1) = stagePair Q (st.getD k (0,0,0)) :: stageHist Q st k := by
  unfold stageHist
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.reverse_append]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]
  congr 2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

theorem stageHist_eq_satList (skip T qs : List ℕ) (k₀ : ℕ) (q P t : ℕ → ℕ)
    (Q : ℕ → Bool) (K : ℕ) (hK : K = (stagesOf skip T qs k₀).length)
    (hq : ∀ k < K, q k = sq (stagesOf skip T qs k₀) k)
    (hP : ∀ k < K, P k = stageP (q k))
    (ht : ∀ k < K, t k = stt (stagesOf skip T qs k₀) k)
    (hPpos : ∀ k, 0 < P k) (htle : ∀ k, t k ≤ P k) :
    ∀ j ≤ K, stageHist Q (stagesOf skip T qs k₀) j =
      satList q (deltaS P t) (fun i => Q (q i)) j
  | 0, _ => rfl
  | j + 1, hj => by
    have hj' : j < K := by omega
    rw [stageHist_succ Q _ j (by omega), satList,
      stageHist_eq_satList skip T qs k₀ q P t Q K hK hq hP ht hPpos htle j (by omega)]
    congr 1
    have hmem : (stagesOf skip T qs k₀).getD j (0,0,0) ∈ stagesOf skip T qs k₀ := by
      have hj'' : j < (stagesOf skip T qs k₀).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'', Option.getD_some]
      exact List.getElem_mem _
    have hd : std (stagesOf skip T qs k₀) j = 2 * P j - t j := by
      rw [hP j hj', hq j hj', ht j hj']
      exact stagesOf_d skip T qs k₀ _ hmem
    change ((2 * (stageP (sq (stagesOf skip T qs k₀) j) : ℝ)) /
      ((sq (stagesOf skip T qs k₀) j : ℝ) * std (stagesOf skip T qs k₀) j),
      Q (sq (stagesOf skip T qs k₀) j)) = (aq q (deltaS P t) j, Q (q j))
    rw [← hq j hj', ← hP j hj', hd]
    congr 1
    unfold aq deltaS
    rw [Nat.cast_sub (by have := htle j; omega)]
    push_cast
    have hpp : (0 : ℝ) < P j := by exact_mod_cast hPpos j
    have htt : (t j : ℝ) ≤ P j := by exact_mod_cast htle j
    have hh : (2 * (P j : ℝ) - t j) ≠ 0 := by linarith
    by_cases hq0 : (q j : ℝ) = 0
    · simp [hq0]
    · field_simp [hpp.ne', hh, hq0]

end SatInst
end NDCS


