/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Core-only classes and charges for two different small centres.
-/
import NDCS.InstTwoCore

namespace NDCS
namespace InstTwo

open Finset Assembly CaseInst GridCase GridBridge Slice InstOne Inst35

theorem core_two_only (p r n : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hn : 1 < n) (hp1 : n.factorization p ≤ 1) (hr1 : n.factorization r ≤ 1)
    (hprimes : ∀ s ∈ n.primeFactors, s = p ∨ s = r) :
    n = p ∨ n = r ∨ n = p*r := by
  have heq : n = p ^ n.factorization p * r ^ n.factorization r := by
    apply Nat.eq_of_factorization_eq (by omega) (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hr.ne_zero))
    intro s
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hr.ne_zero),
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, hp.factorization, hr.factorization]
    by_cases hs : s = p
    · subst s
      simp [Finsupp.single_eq_of_ne hne]
    · by_cases hs' : s = r
      · subst s; simp [Finsupp.single_eq_of_ne hne.symm]
      · have hzero : n.factorization s = 0 := by
          by_contra h0
          have hmem : s ∈ n.primeFactors := by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h0
          exact (hprimes s hmem).elim hs hs'
        simp [Finsupp.single_eq_of_ne hs, Finsupp.single_eq_of_ne hs', hzero]
  have hs : n.factorization p = 0 ∨ n.factorization p = 1 := by omega
  have ht : n.factorization r = 0 ∨ n.factorization r = 1 := by omega
  rcases hs with hp0 | hp0 <;> rcases ht with hr0 | hr0 <;>
    rw [hp0,hr0] at heq <;> simp at heq <;> omega

theorem core_two_of_stage_none (p r : ℕ) (q : ℕ → ℕ) (K n : ℕ)
    (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hn : 1 < n) (hp1 : n.factorization p ≤ 1) (hr1 : n.factorization r ≤ 1)
    (hprimes : ∀ s ∈ n.primeFactors, s = p ∨ s = r ∨ ∃ i < K, q i = s)
    (hst : stg q K n = none) :
    n = p ∨ n = r ∨ n = p*r := by
  classical
  have hno : ¬ ∃ i < K, q i ∣ n := by
    intro h; simp [stg,h] at hst
  apply core_two_only p r n hp hr hne hn hp1 hr1
  intro s hs
  rcases hprimes s hs with h | h | ⟨i,hi,he⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (hno ⟨i,hi,he ▸ Nat.dvd_of_mem_primeFactors hs⟩)

theorem pcTwo_prime (p r : ℕ) (hp : p.Prime) (hr : r.Prime) :
    ∀ i < 2, (pcTwo p r i).Prime := by
  intro i hi; interval_cases i <;> simp [pcTwo,hp,hr]

theorem pcTwo_inj (p r : ℕ) (hne : p ≠ r) :
    ∀ i < 2, ∀ j < 2, pcTwo p r i = pcTwo p r j → i=j := by
  intro i hi j hj h
  interval_cases i <;> interval_cases j <;> simp [pcTwo,hne,hne.symm] at h ⊢

theorem cresTwo_inj (p r : ℕ) (A B : Finset ℕ) (hA : A ⊆ range p) (hB : B ⊆ range r) :
    ∀ i < 2, ∀ x y : Rc35 A B i, cres35 A B i x % pcTwo p r i = cres35 A B i y % pcTwo p r i → x=y := by
  intro i hi x y h
  have hsub : Rof A B i ⊆ range (pcTwo p r i) := by
    by_cases he : i=0 <;> simp [Rof,pcTwo,he,hA,hB]
  have hx := mem_range.mp (hsub x.property)
  have hy := mem_range.mp (hsub y.property)
  apply Subtype.ext
  simpa only [cres35, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using h

theorem coreRes_first (p r : ℕ) (hne : p ≠ r) (A B : Finset ℕ) (ω : Space Unit (Rc35 A B) 2) :
    coreRes (Rc35 A B) (pcTwo p r) (cres35 A B) 2 ω p = ω.1.2.val := by
  simp [coreRes, resVec, pcTwo, cres35, Function.update, hne]

theorem coreRes_second (p r : ℕ) (A B : Finset ℕ) (ω : Space Unit (Rc35 A B) 2) :
    coreRes (Rc35 A B) (pcTwo p r) (cres35 A B) 2 ω r = ω.2.val := by
  simp [coreRes, resVec, pcTwo, cres35, Function.update]

theorem factorization_mul_two (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    (p*r).factorization p = 1 ∧ (p*r).factorization r = 1 := by
  rw [Nat.factorization_mul hp.ne_zero hr.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
    hp.factorization, hr.factorization]
  simp [Finsupp.single_eq_of_ne hne,Finsupp.single_eq_of_ne hne.symm]

theorem coreF_first {ι : Type*} (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (A B : Finset ℕ) (hA : A ⊆ range p) (q e : ℕ → ℕ) [∀ i, NeZero (q i ^ e i)]
    (K : ℕ) (n : ι → ℕ) (b : ι → ℤ) (l : ι) (ω : Space Unit (Rc35 A B) 2)
    (hmod : n l = p ∨ n l = p*r)
    (hF : ω ∈ (cls (Rc35 A B) (pcTwo p r) (cres35 A B) 2 q e K n b l).F) :
    ω.1.2.val = digit b p l := by
  have h : (coreRes (Rc35 A B) (pcTwo p r) (cres35 A B) 2 ω p : ℤ) ≡ b l
      [ZMOD ((p ^ (n l).factorization p : ℕ) : ℤ)] := by
    apply (mem_filter.mp hF).2
    exact mem_image.mpr ⟨0,by decide, by simp [pcTwo]⟩
  have hf : (n l).factorization p = 1 := by
    rcases hmod with h | h
    · rw [h,hp.factorization_self]
    · rw [h]; exact (factorization_mul_two p r hp hr hne).1
  rw [hf,pow_one,coreRes_first p r hne] at h
  exact eq_of_modEq_lt p (mem_range.mp (hA (by simpa [Rof] using ω.1.2.property)))
    (digit_lt b p hp.pos l) (h.trans (modEq_digit b p hp.pos l))

theorem coreF_second {ι : Type*} (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (A B : Finset ℕ) (hB : B ⊆ range r) (q e : ℕ → ℕ) [∀ i, NeZero (q i ^ e i)]
    (K : ℕ) (n : ι → ℕ) (b : ι → ℤ) (l : ι) (ω : Space Unit (Rc35 A B) 2)
    (hmod : n l = r ∨ n l = p*r)
    (hF : ω ∈ (cls (Rc35 A B) (pcTwo p r) (cres35 A B) 2 q e K n b l).F) :
    ω.2.val = digit b r l := by
  have h : (coreRes (Rc35 A B) (pcTwo p r) (cres35 A B) 2 ω r : ℤ) ≡ b l
      [ZMOD ((r ^ (n l).factorization r : ℕ) : ℤ)] := by
    apply (mem_filter.mp hF).2
    exact mem_image.mpr ⟨1,by decide, by simp [pcTwo]⟩
  have hf : (n l).factorization r = 1 := by
    rcases hmod with h | h
    · rw [h,hr.factorization_self]
    · rw [h]; exact (factorization_mul_two p r hp hr hne).2
  rw [hf,pow_one,coreRes_second] at h
  exact eq_of_modEq_lt r (mem_range.mp (hB (by simpa [Rof] using ω.2.property)))
    (digit_lt b r hr.pos l) (h.trans (modEq_digit b r hr.pos l))

end InstTwo
end NDCS


