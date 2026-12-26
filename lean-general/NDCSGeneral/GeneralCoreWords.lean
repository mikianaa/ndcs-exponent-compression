/- General finite core alphabet; an arbitrary prime and number of
   allowed core digits, sharing the squarefree CRT and index lemmas. -/
import NDCSGeneral.Average7Arithmetic
namespace NDCSGeneral
open NDCS Finset
def alphabetR (r : ℕ) (q : ℕ → ℕ) (i : ℕ) : Type :=
  Fin (if i=0 then r else q i)

instance alphabetFintypeR (r : ℕ) (q : ℕ → ℕ) (i : ℕ) : Fintype (alphabetR r q i) :=
  inferInstanceAs (Fintype (Fin (if i=0 then r else q i)))

instance alphabetDecidableEqR (r : ℕ) (q : ℕ → ℕ) (i : ℕ) : DecidableEq (alphabetR r q i) :=
  inferInstanceAs (DecidableEq (Fin (if i=0 then r else q i)))

/-- Read the natural value of a coordinate in the dependent prefix product. -/
def digitAtR (r : ℕ) (q : ℕ → ℕ) : (k : ℕ) → Space PUnit (alphabetR r q) k → ℕ → ℕ
  | 0,_,_ => 0
  | k+1,x,i => if i=k then x.2.val else digitAtR r q k x.1 i

theorem digitAt_boundR (r : ℕ) (q : ℕ → ℕ) :
    ∀ k (x : Space PUnit (alphabetR r q) k) i, i < k →
      digitAtR r q k x i < if i=0 then r else q i
  | 0,_,_,h => by omega
  | k+1,x,i,hi => by
    by_cases h : i=k
    · subst i
      simpa only [digitAtR,if_pos rfl] using x.2.isLt
    · simp only [digitAtR,if_neg h]
      exact digitAt_boundR r q k x.1 i (by omega)

/-- Match of a finite word is exactly the required digit equalities. -/
theorem patternMatch_iff_digitsR {ι : Type*} (r : ℕ) (q : ℕ → ℕ)
    (need : ι → ℕ → Bool) (digit : ι → (i : ℕ) → alphabetR r q i) (l : ι) :
    ∀ K (x : Space PUnit (alphabetR r q) K),
      patternMatch need digit l K x=1 ↔
        ∀ i<K, need l i=true → digitAtR r q K x i = (digit l i).val
  | 0,_ => by simp [patternMatch,cyl]
  | K+1,x => by
    constructor
    · intro h i hi hneed
      obtain ⟨hpre,hcur⟩ := patternMatch_succ_of_one need digit l K x.1 x.2 h
      by_cases he : i=K
      · subst i
        have hh : x.2 = digit l K := by simpa [patternDigits,hneed] using hcur
        simp [digitAtR,hh]
      · simp only [digitAtR,if_neg he]
        exact (patternMatch_iff_digitsR r q need digit l K x.1).mp hpre i (by omega) hneed
    · intro h
      have hpre := (patternMatch_iff_digitsR r q need digit l K x.1).mpr
        (fun i hi hneed => by simpa only [digitAtR,if_neg (by omega : i≠K)] using h i (by omega) hneed)
      have hcur : x.2 ∈ patternDigits need digit l K := by
        cases hn : need l K
        · simp [patternDigits,hn]
        · have he := h K (by omega) hn
          have he' : x.2 = digit l K := Fin.ext (by simpa [digitAtR] using he)
          simp [patternDigits,hn,he']
      change patternMatch need digit l K x.1 * (if x.2 ∈ patternDigits need digit l K then 1 else 0) = 1
      rw [hpre,if_pos hcur,one_mul]


section restricted
variable {ι : Type*} {r c : ℕ} [NeZero r] [NeZero c]
noncomputable def survivingR (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (allowed : Fin r → Fin c) : Finset ι :=
  open Classical in I.filter (fun l => ¬ c ∣ n l ∨ residue c (Nat.pos_of_ne_zero (NeZero.ne c)) (b l) ∈ Set.range allowed)

/-- Required digit on the reduced alphabetR. For an excluded core residue
    the value is arbitrary, but its class is not in survivingR. -/
noncomputable def wordDigitR (q : ℕ → ℕ) (hq : ∀ i, 0 < q i) (b : ι → ℤ)
    (allowed : Fin r → Fin c) (l : ι) (i : ℕ) : alphabetR r q i := by
  refine ⟨if i=0 then (Function.invFun allowed (residue c (Nat.pos_of_ne_zero (NeZero.ne c)) (b l))).val
    else (residue (q i) (hq i) (b l)).val, ?_⟩
  split_ifs
  · exact (Function.invFun allowed (residue c (Nat.pos_of_ne_zero (NeZero.ne c)) (b l))).isLt
  · exact (residue (q i) (hq i) (b l)).isLt

theorem wordDigit_zeroR (q : ℕ → ℕ) (hq : ∀ i, 0 < q i) (b : ι → ℤ)
    (allowed : Fin r → Fin c) (l : ι) :
    (wordDigitR q hq b allowed l 0).val =
    (Function.invFun allowed (residue c (Nat.pos_of_ne_zero (NeZero.ne c)) (b l))).val := by
  simp [wordDigitR]

theorem wordDigit_nonzeroR (q : ℕ → ℕ) (hq : ∀ i, 0 < q i) (b : ι → ℤ)
    (allowed : Fin r → Fin c) (l : ι) (i : ℕ) (hi : i ≠ 0) :
    (wordDigitR q hq b allowed l i).val = (residue (q i) (hq i) (b l)).val := by
  simp [wordDigitR,hi]

/-- Interpret a reduced word as a residue in the full prime alphabetR.
    The selected four core digits are embedded by allowed. -/
def wordResidueR (q : ℕ → ℕ) (allowed : Fin r → Fin c) (K : ℕ)
    (x : Space PUnit (alphabetR r q) K) (i : ℕ) : ℕ :=
  if i=0 then if h : digitAtR r q K x i < r then (allowed ⟨digitAtR r q K x i,h⟩).val else 0
  else digitAtR r q K x i

/-- Every point of the reduced product lies in a survivingR class, by
    CRT and the exact digit representation. -/
theorem surviving_words_coverR (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (hcov : CoversFam I n b) (hgt : ∀ l ∈ I, 1 < n l) (hsq : ∀ l ∈ I, Squarefree (n l))
    (q : ℕ → ℕ) (K : ℕ) (hK : 1 ≤ K) (hq0 : q 0=c)
    (hq : ∀ i, 0 < q i) (hprime : ∀ i<K, (q i).Prime)
    (hinj : Set.InjOn q (Set.Iio K))
    (allowed : Fin r → Fin c) (hallow : Function.Injective allowed) :
    ∀ x : Space PUnit (alphabetR r q) K,
      ∃ l ∈ survivingR I n b allowed,
        patternMatch (wordNeed q n) (wordDigitR q hq b allowed) l K x=1 := by
  classical
  intro x
  obtain ⟨l,hl,hm⟩ := squarefree_cover_coordinates I n b hcov hgt hsq q K hprime
    (wordResidueR q allowed K x) hinj
  have h0K : 0 < K := by omega
  have hlt : digitAtR r q K x 0 < r := by simpa using digitAt_boundR r q K x 0 h0K
  let z : Fin r := ⟨digitAtR r q K x 0,hlt⟩
  have hcore (hd : c ∣ n l) : allowed z = residue c (Nat.pos_of_ne_zero (NeZero.ne c)) (b l) := by
    have hh := hm 0 h0K (by rw [hq0]; exact hd)
    rw [hq0] at hh
    have hr : wordResidueR q allowed K x 0 = (allowed z).val := by simp [wordResidueR,hlt,z]
    rw [hr] at hh
    exact residue_eq_of_modEq (Nat.pos_of_ne_zero (NeZero.ne c)) (allowed z) (b l) hh
  have hel : l ∈ survivingR I n b allowed := by
    unfold survivingR
    apply mem_filter.mpr
    refine ⟨hl,?_⟩
    by_cases hd : c ∣ n l
    · exact Or.inr ⟨z,hcore hd⟩
    · exact Or.inl hd
  refine ⟨l,hel,(patternMatch_iff_digitsR r q _ _ l K x).mpr ?_⟩
  intro i hi hn
  have hd : q i ∣ n l := of_decide_eq_true hn
  by_cases h : i=0
  · subst i
    have h' : c ∣ n l := by rwa [hq0] at hd
    rw [wordDigit_zeroR]
    have hinv : Function.invFun allowed (residue c (Nat.pos_of_ne_zero (NeZero.ne c)) (b l)) = z := by
      rw [← hcore h']
      exact Function.leftInverse_invFun hallow z
    rw [hinv]
  · rw [wordDigit_nonzeroR q hq b allowed l i h]
    have hlt' : digitAtR r q K x i < q i := by simpa [h] using digitAt_boundR r q K x i hi
    have hh := hm i hi hd
    rw [show wordResidueR q allowed K x i = digitAtR r q K x i by simp [wordResidueR,h]] at hh
    have he := residue_eq_of_modEq (hq i) (⟨digitAtR r q K x i,hlt'⟩ : Fin (q i)) (b l) hh
    exact congrArg Fin.val he


end restricted
theorem squarefree_other_core_prime {n c : ℕ} (hgt : 1 < n) (hsq : Squarefree n)
    (hne : n ≠ c) : ∃ p ∈ n.primeFactors, p ≠ c := by
  classical
  by_contra h
  push Not at h
  have hn : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have hnon : n.primeFactors.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    exact (not_or.mpr ⟨hn,h1⟩) (Nat.primeFactors_eq_empty.mp he)
  obtain ⟨p,hp⟩ := hnon
  have h7 : p=c := h p hp
  have he : n.primeFactors = {c} := by
    ext x
    constructor
    · intro hx
      exact mem_singleton.mpr (h x hx)
    · intro hx
      rw [mem_singleton] at hx
      rw [← h7] at hx
      rwa [hx]
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rw [he,prod_singleton] at hprod
  exact hne hprod.symm

/-- For a squarefree modulus >1 different from 7, some ordinary coordinate
    is required. Therefore its last required coordinate is not the core. -/
theorem lastIndex_ordinaryR (q : ℕ → ℕ) (K n c : ℕ) (hq0 : q 0=c)
    (hgt : 1 < n) (hsq : Squarefree n) (hne : n≠c)
    (hall : ∀ p ∈ n.primeFactors, ∃ i<K, q i=p) :
    1 ≤ lastIndex q K n ∧ lastIndex q K n < K ∧ q (lastIndex q K n) ∣ n := by
  obtain ⟨p,hp,hp7⟩ := squarefree_other_core_prime hgt hsq hne
  obtain ⟨i,hi,hqi⟩ := hall p hp
  have hi0 : i≠0 := by
    intro h
    subst i
    rw [hq0] at hqi
    exact hp7 hqi.symm
  have hd : q i ∣ n := by rw [hqi]; exact (Nat.mem_primeFactors.mp hp).2.1
  have hmem : i ∈ primeIndices q K n := mem_filter.mpr ⟨mem_range.mpr hi,hd⟩
  have hlast := lastIndex_mem q K n ⟨i,hmem⟩
  have hbound := mem_filter.mp hlast
  have hl := le_lastIndex q K n i hi hd
  exact ⟨by omega,mem_range.mp hbound.1,hbound.2⟩


end NDCSGeneral
