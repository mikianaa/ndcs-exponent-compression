import NDCSGeneral.TwoCoreKeys
namespace NDCSGeneral
open NDCS Finset

theorem bare_modulus_of_key (q : ℕ → ℕ) (K k n : ℕ)
    (hk : k+2<K) (hn : n≠0) (hsq : Squarefree n)
    (hq : ∀ i<K,(q i).Prime) (hinj : Set.InjOn q (Set.Iio K))
    (hall : ∀ p∈n.primeFactors,∃ i<K,q i=p)
    (hlast : lastIndex q K n=k+2) (hd : q (k+2)∣n)
    (hkey : ordinaryKey2 q k n=∅) :
    n=(if q 0∣n then q 0 else 1)*(if q 1∣n then q 1 else 1)*q (k+2) := by
  classical
  let A : Finset ℕ := if q 0∣n then {q 0} else ∅
  let B : Finset ℕ := if q 1∣n then {q 1} else ∅
  have hu : n.primeFactors=A∪B∪{q (k+2)} := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,he⟩ := hall p hp
      have hiDiv : q i∣n := he ▸ (Nat.mem_primeFactors.mp hp).2.1
      have hiLe := le_lastIndex q K n i hi hiDiv
      rw [hlast] at hiLe
      by_cases h0 : i=0
      · subst i
        simp [A,hiDiv,←he]
      by_cases h1 : i=1
      · subst i
        simp [B,hiDiv,←he]
      by_cases h2 : i=k+2
      · subst i
        simp [←he]
      have hh : i-2∈ordinaryKey2 q k n := by
        simp [ordinaryKey2,show i-2<k by omega,show i-2+2=i by omega,hiDiv]
      rw [hkey] at hh
      exact (notMem_empty _ hh).elim
    · intro hp
      simp only [mem_union,mem_singleton] at hp
      rcases hp with (h|h)|h
      · by_cases hd0 : q 0∣n
        · have he : p=q 0 := by simpa [A,hd0] using h
          rw [he]
          exact Nat.mem_primeFactors.mpr ⟨hq 0 (by omega),hd0,hn⟩
        · simp [A,hd0] at h
      · by_cases hd1 : q 1∣n
        · have he : p=q 1 := by simpa [B,hd1] using h
          rw [he]
          exact Nat.mem_primeFactors.mpr ⟨hq 1 (by omega),hd1,hn⟩
        · simp [B,hd1] at h
      · rw [h]
        exact Nat.mem_primeFactors.mpr ⟨hq _ hk,hd,hn⟩
  have h01 : q 0≠q 1 := fun h=>by have := hinj (show 0<K by omega) (show 1<K by omega) h; omega
  have h02 : q 0≠q (k+2) := fun h=>by have := hinj (show 0<K by omega) hk h; omega
  have h12 : q 1≠q (k+2) := fun h=>by have := hinj (show 1<K by omega) hk h; omega
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rw [hu] at hprod
  by_cases hd0 : q 0∣n <;> by_cases hd1 : q 1∣n <;>
    simp [A,B,hd0,hd1,prod_union,disjoint_singleton_left,disjoint_singleton_right,h01,h02,h12] at hprod ⊢
  all_goals simpa [Nat.mul_assoc] using hprod.symm
end NDCSGeneral
