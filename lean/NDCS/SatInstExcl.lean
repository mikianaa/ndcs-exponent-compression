/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Counting the retained pair primes in the finite certificate prefix.
-/
import NDCS.SatInstKeys

namespace NDCS
namespace SatInst
open Finset GridSat GridRun

theorem ntrue_pairsOf_le (skip T : List ℕ) (Q : Finset ℕ) :
    ∀ (qs : List ℕ) (k : ℕ), qs.Nodup →
      ntrue (pairsOf skip T (fun q => decide (q ∈ Q)) qs k) ≤ (Q ∩ qs.toFinset).card
  | [], _, _ => by simp [pairsOf, ntrue]
  | q :: qs, k, hnd => by
    obtain ⟨hn,hns⟩ := List.nodup_cons.mp hnd
    have ih := ntrue_pairsOf_le skip T Q qs (k + 1) hns
    have hsub : Q ∩ qs.toFinset ⊆ Q ∩ (q :: qs).toFinset := by
      intro a ha
      obtain ⟨h1,h2⟩ := mem_inter.mp ha
      exact mem_inter.mpr ⟨h1, by simp only [List.mem_toFinset] at h2 ⊢; exact List.mem_cons_of_mem _ h2⟩
    by_cases hs : q ∈ skip
    · rw [pairsOf, if_pos hs]
      exact ih.trans (card_le_card hsub)
    · rw [pairsOf, if_neg hs, ntrue]
      by_cases hQ : q ∈ Q
      · simp only [decide_eq_true hQ, if_true]
        have he : Q ∩ (q :: qs).toFinset = insert q (Q ∩ qs.toFinset) := by
          ext x
          simp only [mem_inter, List.mem_toFinset, List.mem_cons, mem_insert]
          constructor
          · rintro ⟨hu, rfl | hv⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hu,hv⟩
          · rintro (rfl | ⟨hu,hv⟩)
            · exact ⟨hQ, Or.inl rfl⟩
            · exact ⟨hu, Or.inr hv⟩
        rw [he, card_insert_of_notMem (by simp [hn])]
        omega
      · simp only [decide_eq_false hQ, Bool.false_eq_true, if_false, zero_add]
        exact ih.trans (card_le_card hsub)

theorem ntrue_pairsOf_cap (skip T : List ℕ) (Q : Finset ℕ) (qs : List ℕ) (k cap : ℕ)
    (hnd : qs.Nodup) (hc : Q.card ≤ cap) :
    ntrue (pairsOf skip T (fun q => decide (q ∈ Q)) qs k) ≤ cap :=
  (ntrue_pairsOf_le skip T Q qs k hnd).trans ((card_le_card inter_subset_left).trans hc)

/-- Excluding exactly the members of the actual retained pair set, in paper indices. -/
def exclOf (Q : Finset ℕ) (qs : List ℕ) (k₀ k : ℕ) : Bool :=
  decide (qs.getD (k - k₀) 0 ∈ Q)

theorem exclOf_cons_tail (Q : Finset ℕ) (q : ℕ) (qs : List ℕ) (k₀ k : ℕ) (hk : k₀ < k) :
    exclOf Q (q :: qs) k₀ k = exclOf Q qs (k₀ + 1) k := by
  unfold exclOf
  rw [show k-k₀ = (k-(k₀+1))+1 by omega, List.getD_cons_succ]

theorem excl_count_congr (skip : List ℕ) (f g : ℕ → Bool) :
    ∀ (qs : List ℕ) (k : ℕ), (∀ j ≥ k, f j = g j) →
      exclCount skip f qs k = exclCount skip g qs k
  | [], _, _ => rfl
  | q :: qs, k, h => by
    unfold exclCount
    simp only [activeCount, h k le_rfl]
    change _ + exclCount skip f qs (k + 1) = _ + exclCount skip g qs (k + 1)
    rw [excl_count_congr skip f g qs (k+1) (fun j hj => h j (by omega))]

theorem exclOK_congr (skip : List ℕ) (f g Q : ℕ → Bool) :
    ∀ (qs : List ℕ) (k : ℕ), (∀ j ≥ k, f j = g j) →
      (ExclOK skip f Q qs k ↔ ExclOK skip g Q qs k)
  | [], _, _ => Iff.rfl
  | q :: qs, k, h => by
    simp only [ExclOK, h k le_rfl]
    rw [exclOK_congr skip f g Q qs (k+1) (fun j hj => h j (by omega))]

theorem exclOf_ok (skip : List ℕ) (Q : Finset ℕ) :
    ∀ (qs : List ℕ) (k : ℕ),
      ExclOK skip (exclOf Q qs k) (fun q => decide (q ∈ Q)) qs k
  | [], _ => trivial
  | q :: qs, k => by
    simp only [ExclOK]
    constructor
    · intro _ h; simpa [exclOf] using h
    · rw [exclOK_congr skip _ (exclOf Q qs (k+1)) _ qs (k+1)
        (fun j hj => exclOf_cons_tail Q q qs k j (by omega))]
      exact exclOf_ok skip Q qs (k+1)

theorem exclOf_count (skip T : List ℕ) (Q : Finset ℕ) :
    ∀ (qs : List ℕ) (k : ℕ),
      exclCount skip (exclOf Q qs k) qs k = ntrue (pairsOf skip T (fun q => decide (q ∈ Q)) qs k)
  | [], _ => rfl
  | q :: qs, k => by
    unfold exclCount
    simp only [activeCount, pairsOf]
    change _ + exclCount skip (exclOf Q (q :: qs) k) qs (k+1) = _
    rw [excl_count_congr skip _ (exclOf Q qs (k+1)) qs (k+1)
        (fun j hj => exclOf_cons_tail Q q qs k j (by omega)), exclOf_count skip T Q qs (k+1)]
    by_cases hs : q ∈ skip <;> simp [hs, exclOf, ntrue]

end SatInst
end NDCS

