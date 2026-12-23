/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Core-only charge for the concrete 3,5 grid.
-/
import NDCS.Inst35Core

namespace NDCS
namespace Inst35

open Finset Assembly CaseInst GridCase GridBridge Slice InstOne

def Rof (A B : Finset ℕ) (i : ℕ) : Finset ℕ := if i = 0 then A else B
abbrev Rc35 (A B : Finset ℕ) (i : ℕ) : Type := {x : ℕ // x ∈ Rof A B i}
def cres35 (A B : Finset ℕ) (i : ℕ) (x : Rc35 A B i) : ℕ := x.val

theorem Rof_sub (A B : Finset ℕ) (hA : A ⊆ range 3) (hB : B ⊆ range 5) :
    ∀ i, Rof A B i ⊆ range (pc35 i) := by
  intro i; by_cases h : i=0 <;> simp [Rof, pc35,h,hA,hB]

theorem Rc35_nonempty (A B : Finset ℕ) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∀ i, Nonempty (Rc35 A B i) := by
  intro i
  by_cases hi : i=0
  · exact ⟨⟨hA.choose, by simpa [Rof,hi] using hA.choose_spec⟩⟩
  · exact ⟨⟨hB.choose, by simpa [Rof,hi] using hB.choose_spec⟩⟩

theorem cres35_inj (A B : Finset ℕ) (hA : A ⊆ range 3) (hB : B ⊆ range 5) :
    ∀ i < 2, ∀ x y : Rc35 A B i, cres35 A B i x % pc35 i = cres35 A B i y % pc35 i → x=y := by
  intro i hi x y h
  have hx := mem_range.mp (Rof_sub A B hA hB i x.property)
  have hy := mem_range.mp (Rof_sub A B hA hB i y.property)
  apply Subtype.ext
  simpa only [cres35, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using h

theorem coreRes3 (A B : Finset ℕ) (ω : Space Unit (Rc35 A B) 2) :
    coreRes (Rc35 A B) pc35 (cres35 A B) 2 ω 3 = ω.1.2.val := by
  simp [coreRes, resVec, pc35, cres35, Function.update]

theorem coreRes5 (A B : Finset ℕ) (ω : Space Unit (Rc35 A B) 2) :
    coreRes (Rc35 A B) pc35 (cres35 A B) 2 ω 5 = ω.2.val := by
  simp [coreRes, resVec, pc35, cres35, Function.update]

theorem coreF_digit3 (A B : Finset ℕ) (hA : A ⊆ range 3) (q e : ℕ → ℕ)
    [∀ i, NeZero (q i ^ e i)] (K : ℕ) (n : ℕ → ℕ) (b : ℕ → ℤ)
    (l : ℕ) (ω : Space Unit (Rc35 A B) 2) (h3 : n l = 3 ∨ n l = 15)
    (hF : ω ∈ (cls (Rc35 A B) pc35 (cres35 A B) 2 q e K n b l).F) :
    ω.1.2.val = digit b 3 l := by
  have h : (coreRes (Rc35 A B) pc35 (cres35 A B) 2 ω 3 : ℤ) ≡ b l
      [ZMOD ((3 ^ (n l).factorization 3 : ℕ) : ℤ)] := by
    apply (mem_filter.mp hF).2
    decide
  have hf : (n l).factorization 3 = 1 := by
    rcases h3 with h | h
    · rw [h, Nat.prime_three.factorization_self]
    · rw [h, show (15:ℕ)=3*5 by decide, Nat.factorization_mul (by decide : (3:ℕ)≠0)
        (by decide : (5:ℕ)≠0), Finsupp.add_apply, Nat.prime_three.factorization_self,
        Nat.prime_five.factorization, Finsupp.single_eq_of_ne (by decide : 3≠5), add_zero]
  rw [hf,pow_one,coreRes3] at h
  exact eq_of_modEq_lt 3 (mem_range.mp (hA (by simpa [Rof] using ω.1.2.property)))
    (digit_lt b 3 (by decide) l) (h.trans (modEq_digit b 3 (by decide) l))

theorem coreF_digit5 (A B : Finset ℕ) (hB : B ⊆ range 5) (q e : ℕ → ℕ)
    [∀ i, NeZero (q i ^ e i)] (K : ℕ) (n : ℕ → ℕ) (b : ℕ → ℤ)
    (l : ℕ) (ω : Space Unit (Rc35 A B) 2) (h5 : n l = 5 ∨ n l = 15)
    (hF : ω ∈ (cls (Rc35 A B) pc35 (cres35 A B) 2 q e K n b l).F) :
    ω.2.val = digit b 5 l := by
  have h : (coreRes (Rc35 A B) pc35 (cres35 A B) 2 ω 5 : ℤ) ≡ b l
      [ZMOD ((5 ^ (n l).factorization 5 : ℕ) : ℤ)] := by
    apply (mem_filter.mp hF).2
    decide
  have hf : (n l).factorization 5 = 1 := by
    rcases h5 with h | h
    · rw [h, Nat.prime_five.factorization_self]
    · rw [h, show (15:ℕ)=3*5 by decide, Nat.factorization_mul (by decide : (3:ℕ)≠0)
        (by decide : (5:ℕ)≠0), Finsupp.add_apply, Nat.prime_five.factorization_self,
        Nat.prime_three.factorization, Finsupp.single_eq_of_ne (by decide : 5≠3)]
  rw [hf,pow_one,coreRes5] at h
  exact eq_of_modEq_lt 5 (mem_range.mp (hB (by simpa [Rof] using ω.2.property)))
    (digit_lt b 5 (by decide) l) (h.trans (modEq_digit b 5 (by decide) l))

theorem coreCov_35a_empty {D : Finset ℕ} {a b : ℕ → ℤ} (hP : ParityCtx D a b)
    (hcase : C35a D) (q e : ℕ → ℕ) [∀ i, NeZero (q i ^ e i)] (K : ℕ)
    (hS : Stages35 D q K) (B : Finset ℕ) (hB : B ⊆ Rfive b)
    (ω : Space Unit (Rc35 (Rthree b) B) 2) :
    ¬ coreCov (D.erase 2) (cls (Rc35 (Rthree b) B) pc35 (cres35 (Rthree b) B) 2 q e K half b) ω := by
  classical
  rintro ⟨l, hl, hst, hF⟩
  rcases core_only35 hP hS l hl hst with hm | hm | hm
  · rcases half_eq_three hm with rfl | rfl
    · have h := coreF_digit3 (Rthree b) B (Rthree_sub b) q e K half b 3 ω (Or.inl hm) hF
      have hmem : ω.1.2.val ∈ Rthree b := by simpa [Rof] using ω.1.2.property
      rw [h] at hmem
      exact (mem_erase.mp hmem).1 rfl
    · exact hcase.1.1 (mem_erase.mp hl).2
  · rcases half_eq_five hm with rfl | rfl
    · have h := coreF_digit5 (Rthree b) B (hB.trans (Rfive_sub b)) q e K half b 5 ω (Or.inl hm) hF
      have hmem : ω.2.val ∈ Rfive b := hB (by simpa [Rof] using ω.2.property)
      rw [h] at hmem
      exact (mem_erase.mp (mem_erase.mp hmem).2).1 rfl
    · have h := coreF_digit5 (Rthree b) B (hB.trans (Rfive_sub b)) q e K half b 10 ω (Or.inl hm) hF
      have hmem : ω.2.val ∈ Rfive b := hB (by simpa [Rof] using ω.2.property)
      rw [h] at hmem
      exact (mem_erase.mp hmem).1 rfl
  · rcases half_eq_15 hm with rfl | rfl
    · exact hcase.2.1 (mem_erase.mp hl).2
    · exact hcase.2.2 (mem_erase.mp hl).2

theorem coreCov_35c_digit {D : Finset ℕ} {a b : ℕ → ℤ} (hP : ParityCtx D a b)
    (hcase : C35c D b) (q e : ℕ → ℕ) [∀ i, NeZero (q i ^ e i)] (K : ℕ)
    (hS : Stages35 D q K) (B : Finset ℕ) (hB : B ⊆ Rfive b)
    (ω : Space Unit (Rc35 (Rthree b) B) 2) :
    coreCov (D.erase 2) (cls (Rc35 (Rthree b) B) pc35 (cres35 (Rthree b) B) 2 q e K half b) ω →
      ω.2.val = digit b 5 15 := by
  classical
  rintro ⟨l, hl, hst, hF⟩
  rcases core_only35 hP hS l hl hst with hm | hm | hm
  · rcases half_eq_three hm with rfl | rfl
    · have h := coreF_digit3 (Rthree b) B (Rthree_sub b) q e K half b 3 ω (Or.inl hm) hF
      have hmem : ω.1.2.val ∈ Rthree b := by simpa [Rof] using ω.1.2.property
      rw [h] at hmem
      exact False.elim ((mem_erase.mp hmem).1 rfl)
    · exact False.elim (hcase.1.1 (mem_erase.mp hl).2)
  · rcases half_eq_five hm with rfl | rfl
    · have h := coreF_digit5 (Rthree b) B (hB.trans (Rfive_sub b)) q e K half b 5 ω (Or.inl hm) hF
      have hmem : ω.2.val ∈ Rfive b := hB (by simpa [Rof] using ω.2.property)
      rw [h] at hmem
      exact False.elim ((mem_erase.mp (mem_erase.mp hmem).2).1 rfl)
    · have h := coreF_digit5 (Rthree b) B (hB.trans (Rfive_sub b)) q e K half b 10 ω (Or.inl hm) hF
      have hmem : ω.2.val ∈ Rfive b := hB (by simpa [Rof] using ω.2.property)
      rw [h] at hmem
      exact False.elim ((mem_erase.mp hmem).1 rfl)
  · rcases half_eq_15 hm with rfl | rfl
    · exact coreF_digit5 (Rthree b) B (hB.trans (Rfive_sub b)) q e K half b 15 ω (Or.inr hm) hF
    · have h := coreF_digit5 (Rthree b) B (hB.trans (Rfive_sub b)) q e K half b 30 ω (Or.inr hm) hF
      rw [h]
      exact eq_of_modEq_lt 5 (digit_lt b 5 (by decide) 30) (digit_lt b 5 (by decide) 15)
        ((modEq_digit b 5 (by decide) 30).symm.trans (hcase.2.2.2.symm.trans (modEq_digit b 5 (by decide) 15)))

theorem coreMass_of_empty {ι : Type*} (Rc : ℕ → Type) [∀ i, Fintype (Rc i)]
    [∀ i, DecidableEq (Rc i)] [∀ i, Nonempty (Rc i)] {Y : ℕ → Type}
    (I : Finset ι) (cl : ι → SClass (Space Unit Rc 2) Y)
    (hc : ∀ ω, ¬ coreCov I cl ω) :
    coreMass (mCore Rc 2) I cl = 0 := by
  classical
  unfold coreMass
  exact sum_eq_zero (fun ω _ => if_neg (hc ω))

theorem coreMass_of_digit {ι : Type*} (A B : Finset ℕ) [∀ i, Nonempty (Rc35 A B i)]
    {Y : ℕ → Type} (I : Finset ι) (cl : ι → SClass (Space Unit (Rc35 A B) 2) Y)
    (d : ℕ) (hc : ∀ ω, coreCov I cl ω → ω.2.val = d) :
    coreMass (mCore (Rc35 A B) 2) I cl ≤ 1 / (B.card : ℝ) := by
  classical
  unfold coreMass
  have hsum : ∑ ω : Space Unit (Rc35 A B) 2, (if coreCov I cl ω then mCore (Rc35 A B) 2 ω else 0) ≤
      ∑ ω : Space Unit (Rc35 A B) 2, if ω.2.val = d then mCore (Rc35 A B) 2 ω else 0 := by
    apply sum_le_sum
    intro ω _
    by_cases h : coreCov I cl ω
    · simp [h,hc ω h]
    · rw [if_neg h]; split_ifs <;> first | exact mCore_nonneg _ _ _ | exact le_rfl
  refine hsum.trans ?_
  change (∑ ω : Space Unit (Rc35 A B) 1 × Rc35 A B 1,
    if ω.2.val = d then mCore (Rc35 A B) 1 ω.1 * (1/(Fintype.card (Rc35 A B 1):ℝ)) else 0) ≤ _
  rw [Fintype.sum_prod_type]
  have hcard : Fintype.card (Rc35 A B 1) = B.card := by simp [Rc35,Rof]
  rw [hcard]
  by_cases hd : d ∈ B
  · let w : Rc35 A B 1 := ⟨d, by simpa [Rof] using hd⟩
    have he : ∀ x : Space Unit (Rc35 A B) 1,
        ∑ y : Rc35 A B 1, (if y.val = d then mCore (Rc35 A B) 1 x * (1/(B.card:ℝ)) else 0) =
          mCore (Rc35 A B) 1 x * (1/(B.card:ℝ)) := by
      intro x
      rw [sum_eq_single w]
      · simp [w]
      · intro y _ hy
        have hne : y.val ≠ d := fun he => hy (Subtype.ext he)
        simp [hne]
      · simp
    simp only [he, ← sum_mul, mCore_sum, one_mul]
    exact le_rfl
  · have he : ∀ y : Rc35 A B 1, y.val ≠ d := fun y he => hd (he ▸ (by simpa [Rof] using y.property))
    simp [he]


end Inst35
end NDCS



