/- Restrict a squarefree arithmetic family to four selected residues
   at prime 7 and convert surviving classes to finite words. -/
import NDCSGeneral.CRTWords

namespace NDCSGeneral
open NDCS Finset

variable {ι : Type*}

/-- Retain precisely the classes that can meet the selected core digits. -/
noncomputable def surviving (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (allowed : Fin 4 → Fin 7) : Finset ι :=
  open Classical in I.filter (fun l => ¬ 7 ∣ n l ∨ residue 7 (by decide) (b l) ∈ Set.range allowed)

def wordNeed (q : ℕ → ℕ) (n : ι → ℕ) (l : ι) (i : ℕ) : Bool :=
  decide (q i ∣ n l)

/-- Required digit on the reduced alphabet. For an excluded core residue
    the value is arbitrary, but its class is not in surviving. -/
noncomputable def wordDigit (q : ℕ → ℕ) (hq : ∀ i, 0 < q i) (b : ι → ℤ)
    (allowed : Fin 4 → Fin 7) (l : ι) (i : ℕ) : alphabet q i := by
  refine ⟨if i=0 then (Function.invFun allowed (residue 7 (by decide) (b l))).val
    else (residue (q i) (hq i) (b l)).val, ?_⟩
  split_ifs
  · exact (Function.invFun allowed (residue 7 (by decide) (b l))).isLt
  · exact (residue (q i) (hq i) (b l)).isLt

theorem wordDigit_zero (q : ℕ → ℕ) (hq : ∀ i, 0 < q i) (b : ι → ℤ)
    (allowed : Fin 4 → Fin 7) (l : ι) :
    (wordDigit q hq b allowed l 0).val =
    (Function.invFun allowed (residue 7 (by decide) (b l))).val := by
  simp [wordDigit]

theorem wordDigit_nonzero (q : ℕ → ℕ) (hq : ∀ i, 0 < q i) (b : ι → ℤ)
    (allowed : Fin 4 → Fin 7) (l : ι) (i : ℕ) (hi : i ≠ 0) :
    (wordDigit q hq b allowed l i).val = (residue (q i) (hq i) (b l)).val := by
  simp [wordDigit,hi]

/-- Interpret a reduced word as a residue in the full prime alphabet.
    The selected four core digits are embedded by allowed. -/
def wordResidue (q : ℕ → ℕ) (allowed : Fin 4 → Fin 7) (K : ℕ)
    (x : Space PUnit (alphabet q) K) (i : ℕ) : ℕ :=
  if i=0 then if h : digitAt q K x i < 4 then (allowed ⟨digitAt q K x i,h⟩).val else 0
  else digitAt q K x i

/-- Every point of the reduced product lies in a surviving class, by
    CRT and the exact digit representation. -/
theorem surviving_words_cover (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (hcov : CoversFam I n b) (hgt : ∀ l ∈ I, 1 < n l) (hsq : ∀ l ∈ I, Squarefree (n l))
    (q : ℕ → ℕ) (K : ℕ) (hK : 1 ≤ K) (hq0 : q 0=7)
    (hq : ∀ i, 0 < q i) (hprime : ∀ i<K, (q i).Prime)
    (hinj : Set.InjOn q (Set.Iio K))
    (allowed : Fin 4 → Fin 7) (hallow : Function.Injective allowed) :
    ∀ x : Space PUnit (alphabet q) K,
      ∃ l ∈ surviving I n b allowed,
        patternMatch (wordNeed q n) (wordDigit q hq b allowed) l K x=1 := by
  classical
  intro x
  obtain ⟨l,hl,hm⟩ := squarefree_cover_coordinates I n b hcov hgt hsq q K hprime
    (wordResidue q allowed K x) hinj
  have h0K : 0 < K := by omega
  have hlt : digitAt q K x 0 < 4 := by simpa using digitAt_bound q K x 0 h0K
  let z : Fin 4 := ⟨digitAt q K x 0,hlt⟩
  have hcore (hd : 7 ∣ n l) : allowed z = residue 7 (by decide) (b l) := by
    have hh := hm 0 h0K (by rw [hq0]; exact hd)
    rw [hq0] at hh
    have hr : wordResidue q allowed K x 0 = (allowed z).val := by simp [wordResidue,hlt,z]
    rw [hr] at hh
    exact residue_eq_of_modEq (by decide) (allowed z) (b l) hh
  have hel : l ∈ surviving I n b allowed := by
    unfold surviving
    apply mem_filter.mpr
    refine ⟨hl,?_⟩
    by_cases hd : 7 ∣ n l
    · exact Or.inr ⟨z,hcore hd⟩
    · exact Or.inl hd
  refine ⟨l,hel,(patternMatch_iff_digits q _ _ l K x).mpr ?_⟩
  intro i hi hn
  have hd : q i ∣ n l := of_decide_eq_true hn
  by_cases h : i=0
  · subst i
    have h' : 7 ∣ n l := by rwa [hq0] at hd
    rw [wordDigit_zero]
    have hinv : Function.invFun allowed (residue 7 (by decide) (b l)) = z := by
      rw [← hcore h']
      exact Function.leftInverse_invFun hallow z
    rw [hinv]
  · rw [wordDigit_nonzero q hq b allowed l i h]
    have hlt' : digitAt q K x i < q i := by simpa [h] using digitAt_bound q K x i hi
    have hh := hm i hi hd
    rw [show wordResidue q allowed K x i = digitAt q K x i by simp [wordResidue,h]] at hh
    have he := residue_eq_of_modEq (hq i) (⟨digitAt q K x i,hlt'⟩ : Fin (q i)) (b l) hh
    exact congrArg Fin.val he

end NDCSGeneral
