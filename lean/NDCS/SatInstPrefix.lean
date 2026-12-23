/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Dropping the extra nonnegative deductions after the finite certificate prefix.
-/
import NDCS.SatInstExcl

namespace NDCS
namespace SatInst
open GridSat GridRun GridCert

theorem qDed_nonneg (skip T : List ℕ) (m : ℕ) (Q : ℕ → Bool) :
    ∀ (qs : List ℕ) (k : ℕ) (hist : List (ℝ × Bool)), (∀ q ∈ qs, 2 ≤ q) →
      Probs hist → 0 ≤ qDed skip T m Q qs k hist
  | [], _, _, _, _ => le_rfl
  | q :: qs, k, hist, hq, hh => by
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun p hp => hq p (List.mem_cons_of_mem _ hp)
    have hq0 := hq q (List.mem_cons_self ..)
    by_cases hs : q ∈ skip
    · rw [qDed, if_pos hs]
      exact qDed_nonneg skip T m Q qs (k+1) hist hqs hh
    · rw [qDed, if_neg hs]
      apply add_nonneg
      · split_ifs
        · exact le_rfl
        · exact div_nonneg (pexp_nonneg hist hh _ (cmin_nonneg _ _)) (Nat.cast_nonneg _)
      · apply qDed_nonneg skip T m Q qs (k+1) _ hqs
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hh x h
        · simp at h; rw [h]; exact binA_bounds T k q hq0

theorem pairsOf_append (skip T : List ℕ) (Q : ℕ → Bool) :
    ∀ (qs rest : List ℕ) (k : ℕ),
      pairsOf skip T Q (qs ++ rest) k =
        pairsOf skip T Q qs k ++ pairsOf skip T Q rest (k+qs.length)
  | [], _, _ => by simp [pairsOf]
  | q :: qs, rest, k => by
    rw [List.cons_append, pairsOf, pairsOf]
    by_cases hs : q ∈ skip
    · rw [if_pos hs, if_pos hs, pairsOf_append skip T Q qs rest (k+1)]
      simp only [List.length_cons]; congr 2 <;> omega
    · rw [if_neg hs, if_neg hs, pairsOf_append skip T Q qs rest (k+1), List.cons_append]
      simp only [List.length_cons]; congr 3 <;> omega

theorem qDed_append (skip T : List ℕ) (m : ℕ) (Q : ℕ → Bool) :
    ∀ (qs rest : List ℕ) (k : ℕ) (hist : List (ℝ × Bool)),
      qDed skip T m Q (qs ++ rest) k hist =
        qDed skip T m Q qs k hist +
        qDed skip T m Q rest (k + qs.length) (hist ++ pairsOf skip T Q qs k)
  | [], _, _, _ => by simp [qDed, pairsOf]
  | q :: qs, rest, k, hist => by
    rw [List.cons_append, qDed, qDed]
    by_cases hs : q ∈ skip
    · rw [if_pos hs, if_pos hs, pairsOf, if_pos hs, qDed_append skip T m Q qs rest (k+1)]
      simp only [List.length_cons]
      congr 2 <;> omega
    · rw [if_neg hs, if_neg hs, pairsOf, if_neg hs,
        qDed_append skip T m Q qs rest (k+1)]
      rw [show k + (q :: qs).length = k+1+qs.length by simp; omega]
      rw [List.append_assoc]
      simp only [add_assoc, List.singleton_append]

theorem qDed_prefix_le (skip T : List ℕ) (m : ℕ) (Q : ℕ → Bool)
    (qs rest : List ℕ) (k : ℕ) (hq : ∀ q ∈ qs ++ rest, 2 ≤ q) :
    qDed skip T m Q qs k [] ≤ qDed skip T m Q (qs ++ rest) k [] := by
  rw [qDed_append, List.nil_append]
  exact le_add_of_nonneg_right (qDed_nonneg skip T m Q rest _ _
    (fun q h => hq q (List.mem_append_right _ h))
    (pairsOf_probs skip T Q qs k (fun q h => hq q (List.mem_append_left _ h))))

end SatInst
end NDCS


