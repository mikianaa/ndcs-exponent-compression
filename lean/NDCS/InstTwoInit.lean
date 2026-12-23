/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Bounds on the initial charge after simultaneous two-centre normalization.
-/
import NDCS.InstTwoNorm

namespace NDCS
namespace InstTwo

open Finset Assembly CaseInst GridCase GridBridge Slice InstOne Inst35

variable {ι τ : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (tag : ι → τ)
variable (p r : ℕ) (A B : Finset ℕ)

theorem two_p_absent (hp : p.Prime) (hne : p ≠ r)
    (hcore : ∀ l ∈ I, n l = p → digit b p l ∉ A) :
    ∀ l ∈ twoI I n b p r A B, twoN n p r l = p → digit (twoB b) p l ∉ A := by
  intro l hl hn
  rcases l with l | l
  · exact hcore l (twoI_orig I n b p r A B hl).1 hn
  · rcases l with j | j
    · obtain ⟨hj,hmem⟩ := twoI_left I n b p r A B hl
      change ((j:ℤ) % (p:ℤ)).toNat ∉ A
      have hmod : (j:ℤ) % (p:ℤ) = j := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj)
      simpa [hmod] using hmem
    · exact False.elim (hne hn.symm)

theorem two_r_absent (hr : r.Prime) (hne : p ≠ r)
    (hcore : ∀ l ∈ I, n l = r → digit b r l ∉ B) :
    ∀ l ∈ twoI I n b p r A B, twoN n p r l = r → digit (twoB b) r l ∉ B := by
  intro l hl hn
  rcases l with l | l
  · exact hcore l (twoI_orig I n b p r A B hl).1 hn
  · rcases l with j | j
    · exact False.elim (hne hn)
    · obtain ⟨hj,hmem⟩ := twoI_right I n b p r A B hl
      change ((j:ℤ) % (r:ℤ)).toNat ∉ B
      have hmod : (j:ℤ) % (r:ℤ) = j := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj)
      simpa [hmod] using hmem

theorem two_pm_count (hp : p.Prime) (hr : r.Prime)
    (h : (I.filter (fun l => n l=p*r)).card ≤ 4) :
    ((twoI I n b p r A B).filter (fun l => twoN n p r l=p*r)).card ≤ 4 := by
  classical
  have hsub : ((twoI I n b p r A B).filter (fun l => twoN n p r l=p*r)) ⊆
      (I.filter (fun l => n l=p*r)).map Function.Embedding.inl := by
    intro l hl
    obtain ⟨hlI, hm⟩ := mem_filter.mp hl
    rcases l with l | l
    · exact mem_map.mpr ⟨l, mem_filter.mpr ⟨(twoI_orig I n b p r A B hlI).1,hm⟩, rfl⟩
    · rcases l with l | l
      · change p = p*r at hm
        have := Nat.mul_lt_mul_of_pos_left hr.one_lt hp.pos
        omega
      · change r = p*r at hm
        have := Nat.mul_lt_mul_of_pos_right hp.one_lt hr.pos
        omega
  exact (card_le_card hsub).trans (by rw [card_map]; exact h)

theorem twoF_unique (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (A B : Finset ℕ) (hA : A ⊆ range p) (hB : B ⊆ range r)
    (q e : ℕ → ℕ) [∀ i, NeZero (q i ^ e i)] (K : ℕ)
    (n : ι → ℕ) (b : ι → ℤ) (l : ι) (h : n l = p*r) :
    (cls (Rc35 A B) (pcTwo p r) (cres35 A B) 2 q e K n b l).F.card ≤ 1 := by
  apply card_le_one.mpr
  intro ω hω ω' hω'
  have h1 := (coreF_first p r hp hr hne A B hA q e K n b l ω (Or.inr h) hω).trans
    (coreF_first p r hp hr hne A B hA q e K n b l ω' (Or.inr h) hω').symm
  have h2 := (coreF_second p r hp hr hne A B hB q e K n b l ω (Or.inr h) hω).trans
    (coreF_second p r hp hr hne A B hB q e K n b l ω' (Or.inr h) hω').symm
  have h0 : ω.1.1 = ω'.1.1 := by
    change (ω.1.1 : Unit) = (ω'.1.1 : Unit)
    exact @Subsingleton.elim Unit inferInstance ω.1.1 ω'.1.1
  exact Prod.ext (Prod.ext h0 (Subtype.ext h1)) (Subtype.ext h2)

theorem twoF_empty_first (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (A B : Finset ℕ) (hA : A ⊆ range p)
    (q e : ℕ → ℕ) [∀ i, NeZero (q i ^ e i)] (K : ℕ)
    (n : ι → ℕ) (b : ι → ℤ) (l : ι) (h : n l = p) (hd : digit b p l ∉ A) :
    (cls (Rc35 A B) (pcTwo p r) (cres35 A B) 2 q e K n b l).F = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro ω hω
  have he := coreF_first p r hp hr hne A B hA q e K n b l ω (Or.inl h) hω
  have hm : ω.1.2.val ∈ A := by simpa [Rof] using ω.1.2.property
  exact hd (he ▸ hm)

theorem twoF_empty_second (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (A B : Finset ℕ) (hB : B ⊆ range r)
    (q e : ℕ → ℕ) [∀ i, NeZero (q i ^ e i)] (K : ℕ)
    (n : ι → ℕ) (b : ι → ℤ) (l : ι) (h : n l = r) (hd : digit b r l ∉ B) :
    (cls (Rc35 A B) (pcTwo p r) (cres35 A B) 2 q e K n b l).F = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro ω hω
  have he := coreF_second p r hp hr hne A B hB q e K n b l ω (Or.inl h) hω
  have hm : ω.2.val ∈ B := by simpa [Rof] using ω.2.property
  exact hd (he ▸ hm)

theorem coreMass_two_bound {ι : Type*} (A B : Finset ℕ) [∀ i, Nonempty (Rc35 A B i)]
    {Y : ℕ → Type} (I J : Finset ι) (cl : ι → SClass (Space Unit (Rc35 A B) 2) Y)
    (hJ : J.card ≤ 4)
    (hF : ∀ l ∈ I, (cl l).stage = none → (l ∈ J ∧ (cl l).F.card ≤ 1) ∨ (cl l).F = ∅) :
    coreMass (mCore (Rc35 A B) 2) I cl ≤ 4/((A.card:ℝ)*(B.card:ℝ)) := by
  classical
  have hA : Fintype.card (Rc35 A B 0) = A.card := by simp [Rc35,Rof]
  have hB : Fintype.card (Rc35 A B 1) = B.card := by simp [Rc35,Rof]
  let w : ℝ := 1/((A.card:ℝ)*(B.card:ℝ))
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hmu : ∀ ω : Space Unit (Rc35 A B) 2, mCore (Rc35 A B) 2 ω = w := by
    intro ω; simp only [mCore,hA,hB,one_mul,w]; ring
  refine (coreMass_le_points _ (mCore_nonneg _ _) I cl).trans ?_
  simp only [hmu, sum_const, nsmul_eq_mul]
  calc ∑ l ∈ I.filter (fun l => (cl l).stage = none), ((cl l).F.card : ℝ) * w
      ≤ ∑ l ∈ I.filter (fun l => (cl l).stage = none), if l ∈ J then w else 0 := by
        apply sum_le_sum; intro l hl
        obtain ⟨hlI,hlst⟩ := mem_filter.mp hl
        rcases hF l hlI hlst with ⟨hj,hc⟩ | he
        · rw [if_pos hj]
          have hh : ((cl l).F.card:ℝ) ≤ 1 := by exact_mod_cast hc
          simpa using mul_le_mul_of_nonneg_right hh hw
        · rw [he,card_empty,Nat.cast_zero,zero_mul]; split_ifs <;> first | exact hw | exact le_rfl
    _ ≤ ∑ l ∈ J, (fun _ : ι => w) l := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun l hl => (mem_filter.mp hl).2) (fun _ _ _ => hw)
    _ ≤ 4/((A.card:ℝ)*(B.card:ℝ)) := by
      rw [sum_const,nsmul_eq_mul]
      have hh : (J.card:ℝ) ≤ 4 := by exact_mod_cast hJ
      exact (mul_le_mul_of_nonneg_right hh hw).trans (le_of_eq (by dsimp [w]; ring))

theorem normTwo_core_mass (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (A B : Finset ℕ) [∀ i, Nonempty (Rc35 A B i)]
    (hA : A ⊆ range p) (hB : B ⊆ range r)
    (q e : ℕ → ℕ) [∀ i, NeZero (q i ^ e i)] (K : ℕ)
    (hn : ∀ l ∈ I, 1 < n l)
    (hsmall : ∀ l ∈ I, (n l).factorization p ≤ 1 ∧ (n l).factorization r ≤ 1)
    (hprimes : ∀ l ∈ I, ∀ s ∈ (n l).primeFactors, s=p ∨ s=r ∨ ∃ i<K, q i=s)
    (hp0 : ∀ l ∈ I, n l=p → digit b p l ∉ A)
    (hr0 : ∀ l ∈ I, n l=r → digit b r l ∉ B)
    (hcopy : (I.filter (fun l => n l=p*r)).card ≤ 4) :
    coreMass (mCore (Rc35 A B) 2) (twoI I n b p r A B)
      (cls (Rc35 A B) (pcTwo p r) (cres35 A B) 2 q e K (twoN n p r) (twoB b)) ≤
        4/((A.card:ℝ)*(B.card:ℝ)) := by
  classical
  let J := (twoI I n b p r A B).filter (fun l => twoN n p r l=p*r)
  refine coreMass_two_bound A B _ J _ (two_pm_count I n b p r A B hp hr hcopy) ?_
  intro l hl hst
  have hn' := two_moduli_gt I n b p r A B hp hr hn l hl
  have hsmall' := two_core_exp I n b p r A B hp hr hne hsmall l hl
  have hp' : (twoN n p r l).factorization p ≤ 1 := hsmall' 0 (by decide)
  have hr' : (twoN n p r l).factorization r ≤ 1 := hsmall' 1 (by decide)
  have hprimes' := two_prime_factors I n b p r A B q K hp hr hprimes l hl
  rcases core_two_of_stage_none p r q K (twoN n p r l) hp hr hne hn' hp' hr' hprimes' hst with h | h | h
  · exact Or.inr (twoF_empty_first p r hp hr hne A B hA q e K _ _ l h
      (two_p_absent I n b p r A B hp hne hp0 l hl h))
  · exact Or.inr (twoF_empty_second p r hp hr hne A B hB q e K _ _ l h
      (two_r_absent I n b p r A B hr hne hr0 l hl h))
  · exact Or.inl ⟨mem_filter.mpr ⟨hl,h⟩, twoF_unique p r hp hr hne A B hA hB q e K _ _ l h⟩


end InstTwo
end NDCS




