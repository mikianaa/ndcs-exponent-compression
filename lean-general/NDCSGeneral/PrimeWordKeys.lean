/- Arithmetic prime supports are exactly the coordinate keys of the
   squarefree words. The last ordinary coordinate and its earlier
   support plus the core bit determine the modulus uniquely. -/
import NDCSGeneral.RestrictedCRTWords

namespace NDCSGeneral
open NDCS Finset
variable {ι : Type*}

def primeIndices (q : ℕ → ℕ) (K n : ℕ) : Finset ℕ :=
  (range K).filter (fun i => q i ∣ n)

def lastIndex (q : ℕ → ℕ) (K n : ℕ) : ℕ := (primeIndices q K n).sup id

theorem primeIndices_support (q : ℕ → ℕ) (K n : ℕ) (hn : n ≠ 0)
    (hq : ∀ i<K, (q i).Prime)
    (hall : ∀ p ∈ n.primeFactors, ∃ i<K, q i=p) :
    (primeIndices q K n).image q = n.primeFactors := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨hiK,hd⟩ := mem_filter.mp hi
    exact Nat.mem_primeFactors.mpr ⟨hq i (mem_range.mp hiK),hd,hn⟩
  · intro hp
    obtain ⟨i,hi,rfl⟩ := hall p hp
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,(Nat.mem_primeFactors.mp hp).2.1⟩,rfl⟩

theorem lastIndex_mem (q : ℕ → ℕ) (K n : ℕ) (h : (primeIndices q K n).Nonempty) :
    lastIndex q K n ∈ primeIndices q K n := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup (primeIndices q K n) h id
  simpa [lastIndex,he] using hi

theorem le_lastIndex (q : ℕ → ℕ) (K n i : ℕ) (hi : i < K) (hd : q i ∣ n) :
    i ≤ lastIndex q K n :=
  le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr hi,hd⟩)

theorem squarefree_other_prime {n : ℕ} (hgt : 1 < n) (hsq : Squarefree n)
    (hne : n ≠ 7) : ∃ p ∈ n.primeFactors, p ≠ 7 := by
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
  have h7 : p=7 := h p hp
  have he : n.primeFactors = {7} := by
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
theorem lastIndex_ordinary (q : ℕ → ℕ) (K n : ℕ) (hq0 : q 0=7)
    (hgt : 1 < n) (hsq : Squarefree n) (hne : n≠7)
    (hall : ∀ p ∈ n.primeFactors, ∃ i<K, q i=p) :
    1 ≤ lastIndex q K n ∧ lastIndex q K n < K ∧ q (lastIndex q K n) ∣ n := by
  obtain ⟨p,hp,hp7⟩ := squarefree_other_prime hgt hsq hne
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

/-- Key of the ordinary coordinates strictly preceding k+1. -/
def ordinaryKey (q : ℕ → ℕ) (k n : ℕ) : Finset ℕ :=
  (range k).filter (fun i => q (i+1) ∣ n)

theorem word_ordinarySupport_eq (q : ℕ → ℕ) (n : ι → ℕ) (k : ℕ) (l : ι) :
    ordinarySupport (wordNeed q n) k l = ordinaryKey q k (n l) := by
  ext i
  simp [ordinarySupport,ordinaryKey,wordNeed]

/-- Two moduli with the same stage, previous ordinary key and centre
    membership have the same complete prime-index support. -/
theorem stage_key_indices_eq (q : ℕ → ℕ) (K k m n : ℕ)
    (hm : lastIndex q K m = k+1) (hn : lastIndex q K n = k+1)
    (hmdiv : q (k+1) ∣ m) (hndiv : q (k+1) ∣ n)
    (hc : q 0 ∣ m ↔ q 0 ∣ n) (hkey : ordinaryKey q k m = ordinaryKey q k n) :
    primeIndices q K m = primeIndices q K n := by
  ext i
  simp only [primeIndices,mem_filter,mem_range]
  by_cases hi : i<K
  · simp only [hi,true_and]
    by_cases hi0 : i=0
    · simpa [hi0] using hc
    · by_cases hik : i=k+1
      · simp [hik,hmdiv,hndiv]
      · by_cases his : i≤k
        · have hi' : i-1<k := by omega
          have he : i-1 ∈ ordinaryKey q k m ↔ i-1 ∈ ordinaryKey q k n := by rw [hkey]
          simpa [ordinaryKey,hi',show i-1+1=i by omega] using he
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
theorem stage_key_modulus_eq (q : ℕ → ℕ) (K k m n : ℕ)
    (hm0 : m≠0) (hn0 : n≠0) (hms : Squarefree m) (hns : Squarefree n)
    (hq : ∀ i<K, (q i).Prime)
    (hallm : ∀ p ∈ m.primeFactors, ∃ i<K, q i=p)
    (halln : ∀ p ∈ n.primeFactors, ∃ i<K, q i=p)
    (hm : lastIndex q K m = k+1) (hn : lastIndex q K n = k+1)
    (hmdiv : q (k+1) ∣ m) (hndiv : q (k+1) ∣ n)
    (hc : q 0 ∣ m ↔ q 0 ∣ n) (hkey : ordinaryKey q k m = ordinaryKey q k n) :
    m = n := by
  apply squarefree_eq_of_support hms hns
  rw [← primeIndices_support q K m hm0 hq hallm,← primeIndices_support q K n hn0 hq halln,
    stage_key_indices_eq q K k m n hm hn hmdiv hndiv hc hkey]

end NDCSGeneral
