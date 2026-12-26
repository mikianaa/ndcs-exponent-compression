/- Two reduced core alphabets, with full ordinary prime digits.
   CRT coverage is inherited from the already verified squarefree bridge. -/
import NDCSGeneral.GeneralCoreWords
import NDCSGeneral.TwoCoreCount
import NDCSGeneral.SingleCoreArithmetic

namespace NDCSGeneral
open NDCS Finset
def alphabet2 (r₁ r₂ : ℕ) (q : ℕ → ℕ) (i : ℕ) : Type :=
  Fin (if i=0 then r₁ else if i=1 then r₂ else q i)

instance alphabetFintype2 (r₁ r₂ : ℕ) (q : ℕ → ℕ) (i : ℕ) : Fintype (alphabet2 r₁ r₂ q i) :=
  inferInstanceAs (Fintype (Fin (if i=0 then r₁ else if i=1 then r₂ else q i)))

instance alphabetDecidableEq2 (r₁ r₂ : ℕ) (q : ℕ → ℕ) (i : ℕ) : DecidableEq (alphabet2 r₁ r₂ q i) :=
  inferInstanceAs (DecidableEq (Fin (if i=0 then r₁ else if i=1 then r₂ else q i)))

/-- Read the natural value of a coordinate in the dependent prefix product. -/
def digitAt2 (r₁ r₂ : ℕ) (q : ℕ → ℕ) : (k : ℕ) → Space PUnit (alphabet2 r₁ r₂ q) k → ℕ → ℕ
  | 0,_,_ => 0
  | k+1,x,i => if i=k then x.2.val else digitAt2 r₁ r₂ q k x.1 i

theorem digitAt_bound2 (r₁ r₂ : ℕ) (q : ℕ → ℕ) :
    ∀ k (x : Space PUnit (alphabet2 r₁ r₂ q) k) i, i < k →
      digitAt2 r₁ r₂ q k x i < if i=0 then r₁ else if i=1 then r₂ else q i
  | 0,_,_,h => by omega
  | k+1,x,i,hi => by
    by_cases h : i=k
    · subst i
      simpa only [digitAt2,if_pos rfl] using x.2.isLt
    · simp only [digitAt2,if_neg h]
      exact digitAt_bound2 r₁ r₂ q k x.1 i (by omega)

/-- Match of a finite word is exactly the required digit equalities. -/
theorem patternMatch_iff_digits2 {ι : Type*} (r₁ r₂ : ℕ) (q : ℕ → ℕ)
    (need : ι → ℕ → Bool) (digit : ι → (i : ℕ) → alphabet2 r₁ r₂ q i) (l : ι) :
    ∀ K (x : Space PUnit (alphabet2 r₁ r₂ q) K),
      patternMatch need digit l K x=1 ↔
        ∀ i<K, need l i=true → digitAt2 r₁ r₂ q K x i = (digit l i).val
  | 0,_ => by simp [patternMatch,cyl]
  | K+1,x => by
    constructor
    · intro h i hi hneed
      obtain ⟨hpre,hcur⟩ := patternMatch_succ_of_one need digit l K x.1 x.2 h
      by_cases he : i=K
      · subst i
        have hh : x.2 = digit l K := by simpa [patternDigits,hneed] using hcur
        simp [digitAt2,hh]
      · simp only [digitAt2,if_neg he]
        exact (patternMatch_iff_digits2 r₁ r₂ q need digit l K x.1).mp hpre i (by omega) hneed
    · intro h
      have hpre := (patternMatch_iff_digits2 r₁ r₂ q need digit l K x.1).mpr
        (fun i hi hneed => by simpa only [digitAt2,if_neg (by omega : i≠K)] using h i (by omega) hneed)
      have hcur : x.2 ∈ patternDigits need digit l K := by
        cases hn : need l K
        · simp [patternDigits,hn]
        · have he := h K (by omega) hn
          have he' : x.2 = digit l K := Fin.ext (by simpa [digitAt2] using he)
          simp [patternDigits,hn,he']
      change patternMatch need digit l K x.1 * (if x.2 ∈ patternDigits need digit l K then 1 else 0) = 1
      rw [hpre,if_pos hcur,one_mul]


section
variable {ι : Type*} {r₁ r₂ c₁ c₂ : ℕ}
  [NeZero r₁] [NeZero r₂] [NeZero c₁] [NeZero c₂]

noncomputable def surviving2 (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (allowed₁ : Fin r₁ → Fin c₁) (allowed₂ : Fin r₂ → Fin c₂) : Finset ι :=
  open Classical in I.filter (fun l =>
    (¬c₁∣n l ∨ residue c₁ (Nat.pos_of_ne_zero (NeZero.ne c₁)) (b l)∈Set.range allowed₁) ∧
    (¬c₂∣n l ∨ residue c₂ (Nat.pos_of_ne_zero (NeZero.ne c₂)) (b l)∈Set.range allowed₂))

noncomputable def wordDigit2 (q : ℕ → ℕ) (hq : ∀ i, 0<q i) (b : ι → ℤ)
    (allowed₁ : Fin r₁ → Fin c₁) (allowed₂ : Fin r₂ → Fin c₂) (l : ι) (i : ℕ) : alphabet2 r₁ r₂ q i := by
  refine ⟨if i=0 then (Function.invFun allowed₁ (residue c₁ (Nat.pos_of_ne_zero (NeZero.ne c₁)) (b l))).val
    else if i=1 then (Function.invFun allowed₂ (residue c₂ (Nat.pos_of_ne_zero (NeZero.ne c₂)) (b l))).val
    else (residue (q i) (hq i) (b l)).val,?_⟩
  split_ifs
  · exact (Function.invFun allowed₁ (residue c₁ (Nat.pos_of_ne_zero (NeZero.ne c₁)) (b l))).isLt
  · exact (Function.invFun allowed₂ (residue c₂ (Nat.pos_of_ne_zero (NeZero.ne c₂)) (b l))).isLt
  · exact (residue (q i) (hq i) (b l)).isLt

theorem wordDigit2_zero (q : ℕ → ℕ) (hq : ∀ i, 0<q i) (b : ι → ℤ)
    (a₁ : Fin r₁ → Fin c₁) (a₂ : Fin r₂ → Fin c₂) (l : ι) :
    (wordDigit2 q hq b a₁ a₂ l 0).val =
      (Function.invFun a₁ (residue c₁ (Nat.pos_of_ne_zero (NeZero.ne c₁)) (b l))).val := by simp [wordDigit2]

theorem wordDigit2_one (q : ℕ → ℕ) (hq : ∀ i, 0<q i) (b : ι → ℤ)
    (a₁ : Fin r₁ → Fin c₁) (a₂ : Fin r₂ → Fin c₂) (l : ι) :
    (wordDigit2 q hq b a₁ a₂ l 1).val =
      (Function.invFun a₂ (residue c₂ (Nat.pos_of_ne_zero (NeZero.ne c₂)) (b l))).val := by simp [wordDigit2]

theorem wordDigit2_ordinary (q : ℕ → ℕ) (hq : ∀ i, 0<q i) (b : ι → ℤ)
    (a₁ : Fin r₁ → Fin c₁) (a₂ : Fin r₂ → Fin c₂) (l : ι) (i : ℕ) (hi : 2 ≤ i) :
    (wordDigit2 q hq b a₁ a₂ l i).val = (residue (q i) (hq i) (b l)).val := by
  simp [wordDigit2,show i≠0 by omega,show i≠1 by omega]

def wordResidue2 (q : ℕ → ℕ) (a₁ : Fin r₁ → Fin c₁) (a₂ : Fin r₂ → Fin c₂) (K : ℕ)
    (x : Space PUnit (alphabet2 r₁ r₂ q) K) (i : ℕ) : ℕ :=
  if i=0 then if h : digitAt2 r₁ r₂ q K x i<r₁ then (a₁ ⟨digitAt2 r₁ r₂ q K x i,h⟩).val else 0
  else if i=1 then if h : digitAt2 r₁ r₂ q K x i<r₂ then (a₂ ⟨digitAt2 r₁ r₂ q K x i,h⟩).val else 0
  else digitAt2 r₁ r₂ q K x i

theorem surviving_words_cover2 (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (hcov : CoversFam I n b) (hgt : ∀ l∈I, 1<n l) (hsq : ∀ l∈I, Squarefree (n l))
    (q : ℕ → ℕ) (K : ℕ) (hK : 2≤K) (hq0 : q 0=c₁) (hq1 : q 1=c₂)
    (hq : ∀ i, 0<q i) (hprime : ∀ i<K, (q i).Prime)
    (hinj : Set.InjOn q (Set.Iio K))
    (a₁ : Fin r₁ → Fin c₁) (a₂ : Fin r₂ → Fin c₂)
    (ha₁ : Function.Injective a₁) (ha₂ : Function.Injective a₂) :
    ∀ x : Space PUnit (alphabet2 r₁ r₂ q) K,
      ∃ l∈surviving2 I n b a₁ a₂,
        patternMatch (wordNeed q n) (wordDigit2 q hq b a₁ a₂) l K x=1 := by
  classical
  intro x
  obtain ⟨l,hl,hm⟩ := squarefree_cover_coordinates I n b hcov hgt hsq q K hprime
    (wordResidue2 q a₁ a₂ K x) hinj
  have hlt₁ : digitAt2 r₁ r₂ q K x 0<r₁ := by simpa using digitAt_bound2 r₁ r₂ q K x 0 (by omega)
  have hlt₂ : digitAt2 r₁ r₂ q K x 1<r₂ := by simpa using digitAt_bound2 r₁ r₂ q K x 1 (by omega)
  let z₁ : Fin r₁ := ⟨digitAt2 r₁ r₂ q K x 0,hlt₁⟩
  let z₂ : Fin r₂ := ⟨digitAt2 r₁ r₂ q K x 1,hlt₂⟩
  have hc₁ (hd : c₁∣n l) : a₁ z₁=residue c₁ (Nat.pos_of_ne_zero (NeZero.ne c₁)) (b l) := by
    have hh := hm 0 (by omega) (by rw [hq0]; exact hd)
    rw [hq0,show wordResidue2 q a₁ a₂ K x 0=(a₁ z₁).val by simp [wordResidue2,hlt₁,z₁]] at hh
    exact residue_eq_of_modEq (Nat.pos_of_ne_zero (NeZero.ne c₁)) (a₁ z₁) (b l) hh
  have hc₂ (hd : c₂∣n l) : a₂ z₂=residue c₂ (Nat.pos_of_ne_zero (NeZero.ne c₂)) (b l) := by
    have hh := hm 1 (by omega) (by rw [hq1]; exact hd)
    rw [hq1,show wordResidue2 q a₁ a₂ K x 1=(a₂ z₂).val by simp [wordResidue2,hlt₂,z₂]] at hh
    exact residue_eq_of_modEq (Nat.pos_of_ne_zero (NeZero.ne c₂)) (a₂ z₂) (b l) hh
  have hel : l∈surviving2 I n b a₁ a₂ := by
    apply mem_filter.mpr
    refine ⟨hl,?_,?_⟩
    · by_cases hd : c₁∣n l
      · exact Or.inr ⟨z₁,hc₁ hd⟩
      · exact Or.inl hd
    · by_cases hd : c₂∣n l
      · exact Or.inr ⟨z₂,hc₂ hd⟩
      · exact Or.inl hd
  refine ⟨l,hel,(patternMatch_iff_digits2 r₁ r₂ q _ _ l K x).mpr ?_⟩
  intro i hi hn
  have hd : q i∣n l := of_decide_eq_true hn
  by_cases h0 : i=0
  · subst i
    have h' : c₁∣n l := by rwa [hq0] at hd
    rw [wordDigit2_zero]
    have hh : Function.invFun a₁ (residue c₁ (Nat.pos_of_ne_zero (NeZero.ne c₁)) (b l))=z₁ := by
      rw [← hc₁ h']
      exact Function.leftInverse_invFun ha₁ z₁
    rw [hh]
  by_cases h1 : i=1
  · subst i
    have h' : c₂∣n l := by rwa [hq1] at hd
    rw [wordDigit2_one]
    have hh : Function.invFun a₂ (residue c₂ (Nat.pos_of_ne_zero (NeZero.ne c₂)) (b l))=z₂ := by
      rw [← hc₂ h']
      exact Function.leftInverse_invFun ha₂ z₂
    rw [hh]
  have hi2 : 2 ≤ i := by omega
  rw [wordDigit2_ordinary q hq b a₁ a₂ l i hi2]
  have hlt : digitAt2 r₁ r₂ q K x i<q i := by simpa [h0,h1] using digitAt_bound2 r₁ r₂ q K x i hi
  have hh := hm i hi hd
  rw [show wordResidue2 q a₁ a₂ K x i=digitAt2 r₁ r₂ q K x i by simp [wordResidue2,h0,h1]] at hh
  exact congrArg Fin.val (residue_eq_of_modEq (hq i) (⟨digitAt2 r₁ r₂ q K x i,hlt⟩ : Fin (q i)) (b l) hh)

end
end NDCSGeneral
