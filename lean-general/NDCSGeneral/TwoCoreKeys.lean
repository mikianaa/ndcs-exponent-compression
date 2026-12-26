/- The two-core stage key determines a squarefree modulus.
   Core-only surviving words are precisely moduli on the core pair. -/
import NDCSGeneral.TwoCoreWords

namespace NDCSGeneral
open NDCS Finset
variable {ι : Type*}
def ordinaryKey2 (q : ℕ → ℕ) (k n : ℕ) : Finset ℕ :=
  (range k).filter (fun i => q (i+2) ∣ n)

theorem word_ordinarySupport_eq2 (q : ℕ → ℕ) (n : ι → ℕ) (k : ℕ) (l : ι) :
    ordinarySupport2 (wordNeed q n) k l = ordinaryKey2 q k (n l) := by
  ext i
  simp [ordinarySupport2,ordinaryKey2,wordNeed]

/-- Two moduli with the same stage, previous ordinary key and centre
    membership have the same complete prime-index support. -/
theorem stage_key_indices_eq2 (q : ℕ → ℕ) (K k m n : ℕ)
    (hm : lastIndex q K m = k+2) (hn : lastIndex q K n = k+2)
    (hmdiv : q (k+2) ∣ m) (hndiv : q (k+2) ∣ n)
    (hc : q 0 ∣ m ↔ q 0 ∣ n) (hc' : q 1 ∣ m ↔ q 1 ∣ n) (hkey : ordinaryKey2 q k m = ordinaryKey2 q k n) :
    primeIndices q K m = primeIndices q K n := by
  ext i
  simp only [primeIndices,mem_filter,mem_range]
  by_cases hi : i<K
  · simp only [hi,true_and]
    by_cases hi0 : i=0
    · simpa [hi0] using hc
    · by_cases hi1 : i=1
      · simpa [hi1] using hc'
      · by_cases hik : i=k+2
        · simp [hik,hmdiv,hndiv]
        · by_cases his : i≤k+1
          · have hi' : i-2<k := by omega
            have he : i-2 ∈ ordinaryKey2 q k m ↔ i-2 ∈ ordinaryKey2 q k n := by rw [hkey]
            simpa [ordinaryKey2,hi',show i-2+2=i by omega] using he
          · have hlm : ¬ q i ∣ m := by
              intro hd
              have h := le_lastIndex q K m i hi hd
              rw [hm] at h
              omega
            have hln : ¬ q i ∣ n := by
              intro hd
              have h := le_lastIndex q K n i hi hd
              rw [hn] at h
              omega
            simp [hlm,hln]
  · simp [hi]

/-- In the squarefree setting the stage key determines the modulus. -/
theorem stage_key_modulus_eq2 (q : ℕ → ℕ) (K k m n : ℕ)
    (hm0 : m≠0) (hn0 : n≠0) (hms : Squarefree m) (hns : Squarefree n)
    (hq : ∀ i<K, (q i).Prime)
    (hallm : ∀ p ∈ m.primeFactors, ∃ i<K, q i=p)
    (halln : ∀ p ∈ n.primeFactors, ∃ i<K, q i=p)
    (hm : lastIndex q K m = k+2) (hn : lastIndex q K n = k+2)
    (hmdiv : q (k+2) ∣ m) (hndiv : q (k+2) ∣ n)
    (hc : q 0 ∣ m ↔ q 0 ∣ n) (hc' : q 1 ∣ m ↔ q 1 ∣ n) (hkey : ordinaryKey2 q k m = ordinaryKey2 q k n) :
    m = n := by
  apply squarefree_eq_of_support hms hns
  rw [← primeIndices_support q K m hm0 hq hallm,← primeIndices_support q K n hn0 hq halln,
    stage_key_indices_eq2 q K k m n hm hn hmdiv hndiv hc hc' hkey]


theorem core_pair_of_last_one (q : ℕ → ℕ) (K n c₁ c₂ : ℕ)
    (hK : 2 ≤ K) (hq0 : q 0=c₁) (hq1 : q 1=c₂) (hc : c₁≠c₂)
    (hP : ∀ i<K, (q i).Prime) (hgt : 1<n) (hsq : Squarefree n)
    (hall : ∀ p∈n.primeFactors, ∃ i<K, q i=p)
    (hne : n≠c₂) (hlast : lastIndex q K n=1) (hd : q 1∣n) :
    n=c₁*c₂ := by
  classical
  have hsub : n.primeFactors ⊆ {c₁,c₂} := by
    intro p hp
    obtain ⟨i,hi,hr⟩ := hall p hp
    have hdiv : q i∣n := by rw [hr]; exact (Nat.mem_primeFactors.mp hp).2.1
    have hl := le_lastIndex q K n i hi hdiv
    rw [hlast] at hl
    have hh : i=0 ∨ i=1 := by omega
    rcases hh with rfl | rfl
    · simp [← hr,hq0]
    · simp [← hr,hq1]
  have hp2 : c₂.Prime := hq1 ▸ hP 1 (by omega)
  have hc2 : c₂∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp2,hq1 ▸ hd,by omega⟩
  have hc1 : c₁∈n.primeFactors := by
    by_contra hh
    have he : n.primeFactors={c₂} := by
      ext p
      constructor
      · intro hp
        rcases mem_insert.mp (hsub hp) with h | h
        · exact (hh (h ▸ hp)).elim
        · exact h
      · intro hp
        rw [mem_singleton.mp hp]
        exact hc2
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    rw [he,prod_singleton] at hprod
    exact hne hprod.symm
  have he : n.primeFactors={c₁,c₂} := by
    apply Subset.antisymm hsub
    intro p hp
    rcases mem_insert.mp hp with h | h
    · rw [h]; exact hc1
    · rw [mem_singleton.mp h]; exact hc2
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rw [he,prod_insert (by simp [hc]),prod_singleton] at hprod
  exact hprod.symm

end NDCSGeneral
