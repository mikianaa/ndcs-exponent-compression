/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 5: the envelope with absent capped parts

Paper, Section 5 ("For the parts where a cap is used, put `R = ∑ z_S` … and `M = H 2^{J'} - R`. …
If a capped part is present at this stage, add …"). The certificate's count at a stage is
`H 2^{J'} - R + ∑_{S present} z_S`, i.e. the envelope `H ∏ (1 + X_p)` of `NDCS.envelope` minus
`z_S = m_S ∏_{c ∈ S} I_c` for every capped part `S` that is **absent** at this stage.

"Absent" means: no object with core part `S` and *trivial ordinary part* (`ord = 1`) occurs at this
stage, i.e. the part `S` does not occur alone with the current outside prime. The envelope reserves
exactly `m_S ∏ I_c` slots for the pairs `(S, 1)`, so these slots can be removed.

## Main result

* `envelope_cap`: under the hypotheses of `envelope` and the absence of the parts `S ∈ Ab` with
  ordinary part `1`, the number of eligible objects **plus** `∑_{S ∈ Ab} m_S ∏_{c ∈ S} I_c` is at
  most `H ∏_{p ∈ O} (1 + X_p)` (for `0/1` indicators `I`).

The proof adds `m_S` phantom objects with core part `S ∈ Ab` (eligible ones only) and ordinary part
`1` and applies `envelope` to the enlarged family.
-/
import NDCS.GridEnvelope

namespace NDCS

namespace Inst35

open Finset

open Classical in
/-- **The envelope with absent capped parts.** See the module docstring. -/
theorem envelope_cap {α : Type*} [DecidableEq α] (P : Finset α) (core : α → Finset ℕ)
    (ord : α → ℕ) (C O : Finset ℕ) (X I : ℕ → ℕ) (mult : Finset ℕ → ℕ)
    (Ab : Finset (Finset ℕ)) (hAb : Ab ⊆ C.powerset.erase ∅) (hI : ∀ c, I c ≤ 1)
    (hcore : ∀ x ∈ P, core x ⊆ C)
    (hord : ∀ x ∈ P, ord x ≠ 0 ∧ (ord x).primeFactors ⊆ O)
    (hmult : ∀ S, S ≠ ∅ → ∀ n, (P.filter fun x => core x = S ∧ ord x = n).card ≤ mult S)
    (hempty : ∀ n, (P.filter fun x => core x = ∅ ∧ ord x = n).card ≤ 1)
    (habs : ∀ x ∈ P, core x ∈ Ab → ord x ≠ 1) :
    (P.filter (Eligible core ord X I)).card + ∑ S ∈ Ab, mult S * ∏ c ∈ S, I c ≤
      (1 + ∑ S ∈ C.powerset.erase ∅, mult S * ∏ c ∈ S, I c) * ∏ p ∈ O, (1 + X p) := by
  classical
  -- the phantoms
  set Ag := Ab.filter fun S => ∀ c ∈ S, I c = 1 with hAg
  set Ph : Finset (Σ _ : Finset ℕ, ℕ) := Ag.sigma fun S => range (mult S) with hPh
  set P' : Finset (α ⊕ (Σ _ : Finset ℕ, ℕ)) := P.disjSum Ph with hP'
  let core' : α ⊕ (Σ _ : Finset ℕ, ℕ) → Finset ℕ := Sum.elim core (fun y => y.1)
  let ord' : α ⊕ (Σ _ : Finset ℕ, ℕ) → ℕ := Sum.elim ord (fun _ => 1)
  have hAbC : ∀ S ∈ Ab, S ⊆ C ∧ S ≠ ∅ := fun S hS => by
    obtain ⟨h0, h1⟩ := mem_erase.1 (hAb hS)
    exact ⟨mem_powerset.1 h1, h0⟩
  have henv := envelope P' core' ord' C O X I mult ?_ ?_ ?_ ?_
  rotate_left
  · intro x hx
    rcases x with x | y
    · exact hcore x (by simpa [hP'] using hx)
    · have hy : y ∈ Ph := by simpa [hP'] using hx
      obtain ⟨hy1, -⟩ := mem_sigma.1 hy
      exact (hAbC _ (mem_filter.1 hy1).1).1
  · intro x hx
    rcases x with x | y
    · exact hord x (by simpa [hP'] using hx)
    · simp [ord']
  · intro S hS n
    by_cases hSn : S ∈ Ab ∧ n = 1
    · -- only phantoms
      have hsub : P'.filter (fun x => core' x = S ∧ ord' x = n) ⊆
          (({S} : Finset (Finset ℕ)).sigma fun S => range (mult S)).map
            (Function.Embedding.inr) := by
        intro x hx
        obtain ⟨hxP, hxS, hxn⟩ := mem_filter.1 hx
        rcases x with x | y
        · exact absurd (hxn.trans hSn.2) (habs x (by simpa [hP'] using hxP)
            (by simp only [core', Sum.elim_inl] at hxS; rw [hxS]; exact hSn.1))
        · have hy : y ∈ Ph := by simpa [hP'] using hxP
          obtain ⟨-, hy2⟩ := mem_sigma.1 hy
          simp only [core', Sum.elim_inr] at hxS
          refine mem_map.2 ⟨y, mem_sigma.2 ⟨by simp [hxS], hy2⟩, rfl⟩
      refine (card_le_card hsub).trans ?_
      rw [card_map, card_sigma, sum_singleton, card_range]
    · have hsub : P'.filter (fun x => core' x = S ∧ ord' x = n) ⊆
          (P.filter fun x => core x = S ∧ ord x = n).map Function.Embedding.inl := by
        intro x hx
        obtain ⟨hxP, hxS, hxn⟩ := mem_filter.1 hx
        rcases x with x | y
        · exact mem_map.2 ⟨x, mem_filter.2 ⟨by simpa [hP'] using hxP, hxS, hxn⟩, rfl⟩
        · exfalso
          have hy : y ∈ Ph := by simpa [hP'] using hxP
          obtain ⟨hy1, -⟩ := mem_sigma.1 hy
          simp only [core', ord', Sum.elim_inr] at hxS hxn
          exact hSn ⟨hxS ▸ (mem_filter.1 hy1).1, hxn.symm⟩
      refine (card_le_card hsub).trans ?_
      rw [card_map]
      exact hmult S hS n
  · intro n
    have hsub : P'.filter (fun x => core' x = ∅ ∧ ord' x = n) ⊆
        (P.filter fun x => core x = ∅ ∧ ord x = n).map Function.Embedding.inl := by
      intro x hx
      obtain ⟨hxP, hxS, hxn⟩ := mem_filter.1 hx
      rcases x with x | y
      · exact mem_map.2 ⟨x, mem_filter.2 ⟨by simpa [hP'] using hxP, hxS, hxn⟩, rfl⟩
      · exfalso
        have hy : y ∈ Ph := by simpa [hP'] using hxP
        obtain ⟨hy1, -⟩ := mem_sigma.1 hy
        simp only [core', Sum.elim_inr] at hxS
        exact (hAbC _ (mem_filter.1 hy1).1).2 hxS
    refine (card_le_card hsub).trans ?_
    rw [card_map]
    exact hempty n
  -- the eligible members of the enlarged family
  have hsplit : (P'.filter (Eligible core' ord' X I)).card =
      (P.filter (Eligible core ord X I)).card + Ph.card := by
    have h1 : P'.filter (Eligible core' ord' X I) =
        (P.filter (Eligible core ord X I)).disjSum Ph := by
      ext x
      rcases x with x | y
      · simp [hP', Eligible, core', ord']
      · simp only [hP', mem_filter, mem_disjSum, reduceCtorEq, and_false, exists_false,
          false_or, Sum.inr.injEq, exists_eq_right]
        refine ⟨fun h => h.1, fun hy => ⟨hy, ?_⟩⟩
        obtain ⟨hy1, -⟩ := mem_sigma.1 hy
        refine ⟨fun p => by simp [ord'], fun c hc => ?_⟩
        exact (mem_filter.1 hy1).2 c hc
    rw [h1, card_disjSum]
  have hPh : Ph.card = ∑ S ∈ Ab, mult S * ∏ c ∈ S, I c := by
    rw [hPh, card_sigma, hAg, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    simp only [card_range]
    split_ifs with h
    · rw [prod_eq_one h, mul_one]
    · push Not at h
      obtain ⟨c, hc, hIc⟩ := h
      have : I c = 0 := by have := hI c; omega
      rw [prod_eq_zero hc this, mul_zero]
  rw [hsplit, hPh] at henv
  exact henv

end Inst35

end NDCS
