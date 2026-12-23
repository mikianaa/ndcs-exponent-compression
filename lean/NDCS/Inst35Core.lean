/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Remaining core digits and core-only classes for the 3,5 grids.
-/
import NDCS.Inst35Case
import NDCS.InstOneSlice

namespace NDCS
namespace Inst35

open Finset Assembly CaseInst GridCase GridBridge Slice InstOne

def Rthree (b : ℕ → ℤ) : Finset ℕ := (range 3).erase (digit b 3 3)
def Rfive (b : ℕ → ℤ) : Finset ℕ := ((range 5).erase (digit b 5 5)).erase (digit b 5 10)
def RfiveSmall (b : ℕ → ℤ) : Finset ℕ := (Rfive b).erase (digit b 5 15)

theorem Rthree_card (b : ℕ → ℤ) : (Rthree b).card = 2 := by
  unfold Rthree
  rw [card_erase_of_mem (mem_range.mpr (digit_lt b 3 (by decide) 3)), card_range]

theorem digit5_ne {D : Finset ℕ} {a b : ℕ → ℤ} (hP : ParityCtx D a b) (hbase : C35Base D) :
    digit b 5 5 ≠ digit b 5 10 := by
  intro h
  have hmod := (modEq_digit b 5 (by decide) 5).trans
    (h ▸ (modEq_digit b 5 (by decide) 10).symm)
  exact nd_meet_false (odd_side_nd hP) (mem5 hbase) (mem10 hbase) (by decide)
    (m := 5) (x := 1) (y := 1) (by decide) (by decide) (by decide) (by decide) hmod

theorem Rfive_card {D : Finset ℕ} {a b : ℕ → ℤ} (hP : ParityCtx D a b) (hbase : C35Base D) :
    (Rfive b).card = 3 := by
  unfold Rfive
  rw [card_erase_of_mem (by
      exact mem_erase.mpr ⟨(digit5_ne hP hbase).symm, mem_range.mpr (digit_lt b 5 (by decide) 10)⟩),
    card_erase_of_mem (mem_range.mpr (digit_lt b 5 (by decide) 5)), card_range]

theorem digit15_mem_Rfive {D : Finset ℕ} {a b : ℕ → ℤ} (hP : ParityCtx D a b)
    (hbase : C35Base D) (h15 : 15 ∈ D) : digit b 5 15 ∈ Rfive b := by
  have hnd := odd_side_nd hP
  have hi : (15 : ℕ) ∈ D.erase 2 := mem_erase.mpr ⟨by decide,h15⟩
  have hne : ∀ j ∈ D.erase 2, half j = 5 → digit b 5 15 ≠ digit b 5 j := by
    intro j hj hn he
    have h1 := modEq_digit b 5 (by decide) 15
    have h2 := modEq_digit b 5 (by decide) j
    rw [he] at h1
    exact nd_meet_false' hnd hi hj (m := 5) (x := 3) (y := 1) (by decide)
      (by rwa [mul_one]) (by decide) (by decide) (by decide) (h1.trans h2.symm)
  unfold Rfive
  exact mem_erase.mpr ⟨hne 10 (mem10 hbase) (by decide),
    mem_erase.mpr ⟨hne 5 (mem5 hbase) (by decide), mem_range.mpr (digit_lt b 5 (by decide) 15)⟩⟩

theorem RfiveSmall_card {D : Finset ℕ} {a b : ℕ → ℤ} (hP : ParityCtx D a b) (h : C35c D b) :
    (RfiveSmall b).card = 2 := by
  unfold RfiveSmall
  rw [card_erase_of_mem (digit15_mem_Rfive hP h.1 h.2.1), Rfive_card hP h.1]

theorem Rthree_sub (b : ℕ → ℤ) : Rthree b ⊆ range 3 := erase_subset _ _
theorem Rfive_sub (b : ℕ → ℤ) : Rfive b ⊆ range 5 := (erase_subset _ _).trans (erase_subset _ _)
theorem RfiveSmall_sub (b : ℕ → ℤ) : RfiveSmall b ⊆ Rfive b := erase_subset _ _

/-- At a core-only stage, the square-free part on {3,5} must be 3, 5, or 15. -/
theorem core_only35 {D : Finset ℕ} {a b : ℕ → ℤ} {q : ℕ → ℕ} {K : ℕ}
    (hP : ParityCtx D a b) (hS : Stages35 D q K)
    (l : ℕ) (hl : l ∈ D.erase 2) (hst : stg q K (half l) = none) :
    half l = 3 ∨ half l = 5 ∨ half l = 15 := by
  classical
  have hno : ¬ ∃ k < K, q k ∣ half l := by
    intro h; simp [stg,h] at hst
  have hsub : (half l).primeFactors ⊆ {3,5} := by
    intro p hp
    rcases hS.cover l hl p hp with h | h | ⟨i,hi,he⟩
    · simp [h]
    · simp [h]
    · exact False.elim (hno ⟨i,hi,he ▸ Nat.dvd_of_mem_primeFactors hp⟩)
  have h3 := hcore1_35 hP l hl 0 (by decide)
  have h5 := hcore1_35 hP l hl 1 (by decide)
  simp only [pc35, if_pos rfl, show (1:ℕ) ≠ 0 by decide, if_false] at h3 h5
  have hd : half l ∣ 15 := by
    apply Nat.factorization_le_iff_dvd (hn35 hP l hl) (by decide : (15:ℕ)≠0) |>.mp
    intro p
    by_cases hp : p ∈ (half l).primeFactors
    · have hm := hsub hp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact h3.trans ((Nat.prime_three.dvd_iff_one_le_factorization (by decide : (15:ℕ)≠0)).1 (by decide))
      · exact h5.trans ((Nat.prime_five.dvd_iff_one_le_factorization (by decide : (15:ℕ)≠0)).1 (by decide))
    · have hp' : (half l).factorization p = 0 := by
        have hnot : p ∉ (half l).factorization.support := by simpa [Nat.support_factorization] using hp
        exact Finsupp.notMem_support_iff.mp hnot
      simp [hp']
  have hle := Nat.le_of_dvd (by decide : 0 < 15) hd
  have hn := (half_pos_of hP hl).2
  interval_cases he : half l <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | norm_num at hd

theorem half_eq_five {l : ℕ} (h : half l = 5) : l = 5 ∨ l = 10 := by
  unfold half at h
  split_ifs at h <;> omega

end Inst35
end NDCS


