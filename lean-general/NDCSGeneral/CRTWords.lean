/- Finite prime-indexed digit words and a squarefree CRT bridge.
   Upstream cover_tuple handles integer congruences; this file transports
   them to the concrete pattern model. -/
import NDCSGeneral.PatternBox
import NDCS.CRTBridge
import Mathlib.Data.Nat.Squarefree

namespace NDCSGeneral
open NDCS Finset

/-- The first coordinate is restricted to four allowed digits; every
    ordinary coordinate retains all digits of its prime modulus. -/
def alphabet (q : ℕ → ℕ) (i : ℕ) : Type :=
  Fin (if i=0 then 4 else q i)

instance alphabetFintype (q : ℕ → ℕ) (i : ℕ) : Fintype (alphabet q i) :=
  inferInstanceAs (Fintype (Fin (if i=0 then 4 else q i)))

instance alphabetDecidableEq (q : ℕ → ℕ) (i : ℕ) : DecidableEq (alphabet q i) :=
  inferInstanceAs (DecidableEq (Fin (if i=0 then 4 else q i)))

/-- Read the natural value of a coordinate in the dependent prefix product. -/
def digitAt (q : ℕ → ℕ) : (k : ℕ) → Space PUnit (alphabet q) k → ℕ → ℕ
  | 0,_,_ => 0
  | k+1,x,i => if i=k then x.2.val else digitAt q k x.1 i

theorem digitAt_bound (q : ℕ → ℕ) :
    ∀ k (x : Space PUnit (alphabet q) k) i, i < k →
      digitAt q k x i < if i=0 then 4 else q i
  | 0,_,_,h => by omega
  | k+1,x,i,hi => by
    by_cases h : i=k
    · subst i
      simpa only [digitAt,if_pos rfl] using x.2.isLt
    · simp only [digitAt,if_neg h]
      exact digitAt_bound q k x.1 i (by omega)

/-- Match of a finite word is exactly the required digit equalities. -/
theorem patternMatch_iff_digits {ι : Type*} (q : ℕ → ℕ)
    (need : ι → ℕ → Bool) (digit : ι → (i : ℕ) → alphabet q i) (l : ι) :
    ∀ K (x : Space PUnit (alphabet q) K),
      patternMatch need digit l K x=1 ↔
        ∀ i<K, need l i=true → digitAt q K x i = (digit l i).val
  | 0,_ => by simp [patternMatch,cyl]
  | K+1,x => by
    constructor
    · intro h i hi hneed
      obtain ⟨hpre,hcur⟩ := patternMatch_succ_of_one need digit l K x.1 x.2 h
      by_cases he : i=K
      · subst i
        have hh : x.2 = digit l K := by simpa [patternDigits,hneed] using hcur
        simp [digitAt,hh]
      · simp only [digitAt,if_neg he]
        exact (patternMatch_iff_digits q need digit l K x.1).mp hpre i (by omega) hneed
    · intro h
      have hpre := (patternMatch_iff_digits q need digit l K x.1).mpr
        (fun i hi hneed => by simpa only [digitAt,if_neg (by omega : i≠K)] using h i (by omega) hneed)
      have hcur : x.2 ∈ patternDigits need digit l K := by
        cases hn : need l K
        · simp [patternDigits,hn]
        · have he := h K (by omega) hn
          have he' : x.2 = digit l K := Fin.ext (by simpa [digitAt] using he)
          simp [patternDigits,hn,he']
      change patternMatch need digit l K x.1 * (if x.2 ∈ patternDigits need digit l K then 1 else 0) = 1
      rw [hpre,if_pos hcur,one_mul]

/-- Canonical residue as a finite digit. -/
def residue (p : ℕ) (hp : 0 < p) (b : ℤ) : Fin p :=
  ⟨(b % (p:ℤ)).toNat, by
    have hp' : (0:ℤ) < p := by exact_mod_cast hp
    have h0 := Int.emod_nonneg b hp'.ne'
    have hlt := Int.emod_lt_of_pos b hp'
    omega⟩

theorem residue_modEq (p : ℕ) (hp : 0 < p) (b : ℤ) :
    ((residue p hp b).val:ℤ) ≡ b [ZMOD (p:ℤ)] := by
  have hp' : (0:ℤ) < p := by exact_mod_cast hp
  unfold residue
  simp only
  rw [Int.toNat_of_nonneg (Int.emod_nonneg b hp'.ne')]
  exact Int.mod_modEq _ _

theorem residue_eq_of_modEq {p : ℕ} (hp : 0 < p) (z : Fin p) (b : ℤ)
    (h : (z.val:ℤ) ≡ b [ZMOD (p:ℤ)]) : z = residue p hp b := by
  apply Fin.ext
  have h' := h.trans (residue_modEq p hp b).symm
  change ((z.val:ℤ) % (p:ℤ)) = (((residue p hp b).val:ℤ) % (p:ℤ)) at h'
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast z.isLt),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (residue p hp b).isLt)] at h'
  exact_mod_cast h'

/-- Squarefree exponents are at most one. -/
theorem squarefree_vp_le_one {n p : ℕ} (hn : n ≠ 0) (hs : Squarefree n) (hp : p.Prime) :
    n.factorization p ≤ 1 := by
  by_contra h
  have he : 2 ≤ n.factorization p := by omega
  exact not_sq_dvd_of_squarefree hp hs ((hp.pow_dvd_iff_le_factorization hn).2 he)

/-- The integer covering property gives a class matching the required
    residues in every listed prime coordinate. -/
theorem squarefree_cover_coordinates {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (hcov : CoversFam I n b) (hgt : ∀ l ∈ I, 1 < n l) (hsq : ∀ l ∈ I, Squarefree (n l))
    (q : ℕ → ℕ) (K : ℕ) (hq : ∀ i<K, (q i).Prime)
    (r : ℕ → ℕ) (hqi : Set.InjOn q (Set.Iio K)) :
    ∃ l ∈ I, ∀ i<K, q i ∣ n l → (r i:ℤ) ≡ b l [ZMOD (q i:ℤ)] := by
  classical
  let ps := (range K).image q
  have hps : ∀ p ∈ ps, p.Prime := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact hq i (mem_range.mp hi)
  let inv := Function.invFunOn q (Set.Iio K)
  have hinv : ∀ i<K, inv (q i)=i := fun i hi => hqi.leftInvOn_invFunOn hi
  obtain ⟨l,hl,hmatch⟩ := cover_tuple I n b hcov ps hps (fun _ => 1)
    (fun l hl p hp => squarefree_vp_le_one (by have := hgt l hl; omega) (hsq l hl) (hps p hp))
    (fun p => r (inv p))
  refine ⟨l,hl,fun i hi hd => ?_⟩
  have hn : n l ≠ 0 := by have := hgt l hl; omega
  have hp := hq i hi
  have hv : 1 ≤ (n l).factorization (q i) := (hp.pow_dvd_iff_le_factorization hn).1 (by simpa using hd)
  have hv' : (n l).factorization (q i)=1 :=
    le_antisymm (squarefree_vp_le_one hn (hsq l hl) hp) hv
  have hh := hmatch (q i) (mem_image_of_mem _ (mem_range.mpr hi))
  rw [hinv i hi,hv',pow_one] at hh
  exact hh

end NDCSGeneral
