/- The explicit numerical stage list determines a genuine prime
   coordinate schedule including every needed ordinary prime. -/
import NDCSGeneral.Average7Arithmetic
import NDCSGeneral.Average7Schedule

namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid
open Average7Prefix
set_option maxHeartbeats 500000
set_option maxRecDepth 100000
set_option Elab.async false
attribute [local irreducible] primes5000 stages

def stagePrime (s : Stage) : ℕ := (s.1+s.2)/2

theorem staticT_le_prime (k q : ℕ) (hq : 2 ≤ q) : staticT k q ≤ q := by
  unfold staticT
  split_ifs <;> first | exact min_le_right _ _ | omega

theorem ordinaryStages_primes :
    ∀ (ps : List ℕ) (k : ℕ), (∀ p ∈ ps, 2 ≤ p) →
      (ordinaryStages ps k).map stagePrime = ps.filter (· != 7)
  | [],_,_ => rfl
  | p::ps,k,hp => by
    have hp0 := hp p List.mem_cons_self
    have hps : ∀ q ∈ ps, 2 ≤ q := fun q h => hp q (List.mem_cons_of_mem _ h)
    by_cases h : p=7
    · simp [ordinaryStages,h,ordinaryStages_primes ps (k+1) hps]
    · have hh := staticT_le_prime k p hp0
      have he : stagePrime (staticT k p,2*p-staticT k p)=p := by unfold stagePrime; simp; omega
      simp [ordinaryStages,h,he,ordinaryStages_primes ps (k+1) hps]

theorem ordinaryStages_half :
    ∀ (ps : List ℕ) (k : ℕ), (∀ p ∈ ps, 2 ≤ p) →
      ∀ s ∈ ordinaryStages ps k, s.1 ≤ stagePrime s ∧ s.1+s.2=2*stagePrime s ∧ 2 ≤ stagePrime s
  | [],_,_,s,h => by simp [ordinaryStages] at h
  | p::ps,k,hp,s,h => by
    have hp0 := hp p List.mem_cons_self
    have hps : ∀ q ∈ ps, 2 ≤ q := fun q h => hp q (List.mem_cons_of_mem _ h)
    simp only [ordinaryStages] at h
    split_ifs at h
    · exact ordinaryStages_half ps (k+1) hps s h
    · rcases List.mem_cons.mp h with rfl | h
      · have hh := staticT_le_prime k p hp0
        have he : stagePrime (staticT k p,2*p-staticT k p)=p := by unfold stagePrime; simp; omega
        simp only [he]
        omega
      · exact ordinaryStages_half ps (k+1) hps s h

def prefixPrimes : List ℕ := (primes5000.drop 2).filter (· != 7)

theorem prefixPrimes_eq : stages.map stagePrime = prefixPrimes := by
  rw [← stages_eq]
  apply ordinaryStages_primes
  intro p hp
  exact (mem_primes5000.mp (List.mem_of_mem_drop hp)).1.two_le

theorem prefixPrimes_nodup : prefixPrimes.Nodup :=
  List.Nodup.filter _ (primes5000_sorted.nodup.drop)

theorem prefixPrimes_mem {p : ℕ} (hp : p ∈ prefixPrimes) :
    p.Prime ∧ p < 48612 ∧ p ≠ 7 := by
  have hh := List.mem_filter.mp hp
  exact ⟨(mem_primes5000.mp (List.mem_of_mem_drop hh.1)).1,
    (mem_primes5000.mp (List.mem_of_mem_drop hh.1)).2,by simpa using hh.2⟩

end NDCSGeneral
