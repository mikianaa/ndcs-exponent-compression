/- Actual schedule for core primes 5 and 7, with numerical certificates
   for the unrestricted two-centre and double-five-opposite-double-seven cases. -/
import NDCSGeneral.TwoCoreArithmetic
import NDCSGeneral.Centres57
import NDCSGeneral.DoubleFiveOppositeDoubleSeven
import NDCSGeneral.Centre7No5

namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid CertStep Average7Prefix Centre7No5
set_option maxRecDepth 100000
set_option maxHeartbeats 200000
attribute [local irreducible] stages stagesNo5

def coordPrime57 (qs : List ℕ) (i : ℕ) : ℕ :=
  if i=0 then 5 else coordPrimeNo5 qs (i-1)

noncomputable def coordDelta57 (qs : List ℕ) (i : ℕ) : ℝ :=
  if i=0 then 0 else coordDeltaNo5 qs (i-1)

theorem coordPrimeNo5_ne_five (qs : List ℕ) (hs : qs.Pairwise (· < ·))
    (hq : ∀ q∈qs, 48611<q) {i : ℕ} (hi : i<(primeScheduleNo5 qs).length+1) :
    coordPrimeNo5 qs i≠5 := by
  intro h
  have h1 : 1<(primeSchedule qs).length+1 := by
    rw [primeSchedule_cons,List.length_cons]
    omega
  unfold coordPrimeNo5 at h
  rw [← coordPrimeOne qs] at h
  have he := coordPrime_inj qs hs hq (skipIndex_lt qs hi) h1 h
  split_ifs at he <;> omega

theorem coordPrime57_inj (qs : List ℕ) (hs : qs.Pairwise (· < ·))
    (hq : ∀ q∈qs, 48611<q) : Set.InjOn (coordPrime57 qs) (Set.Iio ((primeScheduleNo5 qs).length+2)) := by
  intro i hi j hj he
  change i<(primeScheduleNo5 qs).length+2 at hi
  change j<(primeScheduleNo5 qs).length+2 at hj
  unfold coordPrime57 at he
  by_cases hi0 : i=0 <;> by_cases hj0 : j=0
  · omega
  · rw [if_pos hi0,if_neg hj0] at he
    exact (coordPrimeNo5_ne_five qs hs hq (by omega : j-1<(primeScheduleNo5 qs).length+1) he.symm).elim
  · rw [if_neg hi0,if_pos hj0] at he
    exact (coordPrimeNo5_ne_five qs hs hq (by omega : i-1<(primeScheduleNo5 qs).length+1) he).elim
  · rw [if_neg hi0,if_neg hj0] at he
    have h := coordPrime_inj qs hs hq
      (skipIndex_lt qs (by omega : i-1<(primeScheduleNo5 qs).length+1))
      (skipIndex_lt qs (by omega : j-1<(primeScheduleNo5 qs).length+1)) he
    have hh := skipIndex_inj h
    omega

theorem coordPrime57_prime (qs : List ℕ) (hq : ∀ q∈qs, q.Prime) {i : ℕ}
    (hi : i<(primeScheduleNo5 qs).length+2) : (coordPrime57 qs i).Prime := by
  unfold coordPrime57
  split_ifs with h
  · exact Nat.prime_five
  · exact coordPrime_prime qs hq (skipIndex_lt qs (by omega : i-1<(primeScheduleNo5 qs).length+1))

theorem coordPrime57_ge_two (qs : List ℕ) (hq : ∀ q∈qs, q.Prime) (i : ℕ) :
    2≤coordPrime57 qs i := by
  unfold coordPrime57 coordPrimeNo5
  split_ifs
  · decide
  · exact coordPrime_ge_two qs hq _
  · exact coordPrime_ge_two qs hq _

theorem coordDelta57_range (qs : List ℕ) (hq : ∀ q∈qs, q.Prime) (i : ℕ) :
    0≤coordDelta57 qs i ∧ coordDelta57 qs i≤1/2 := by
  unfold coordDelta57 coordDeltaNo5
  split_ifs
  · norm_num
  · exact coordDelta_range qs hq _
  · exact coordDelta_range qs hq _

theorem coord57_param (qs : List ℕ) (hq : ∀ q∈qs, q.Prime)
    (k : ℕ) (hk : k<(primeScheduleNo5 qs).length) :
    (coordPrime57 qs (k+2):ℝ)*coordDelta57 qs (k+2)=( (primeScheduleNo5 qs).getD k (0,2)).1/2 ∧
      1/((coordPrime57 qs (k+2):ℝ)*(1-coordDelta57 qs (k+2)))=2/((primeScheduleNo5 qs).getD k (0,2)).2 := by
  unfold coordPrime57 coordDelta57
  simp only [show k+2≠0 by omega,if_false,show k+2-1=k+1 by omega]
  exact coord_schedule_paramNo5 qs hq k hk

theorem two_core_57_scheduled_noncover {ι : Type*}
    (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (r₁ r₂ w₁ w₂ w₃ : ℕ) (hr₁ : 2≤r₁) (hr₂ : 2≤r₂) (hrc₁ : r₁≤5) (hrc₂ : r₂≤7)
    (hgt : ∀ l∈I, 1<n l) (hsq : ∀ l∈I, Squarefree (n l))
    (hcop : ∀ l∈I, ¬2∣n l ∧ ¬3∣n l)
    (hsing₁ : (I.filter (fun l => n l=5)).card≤5-r₁)
    (hsing₂ : (I.filter (fun l => n l=7)).card≤7-r₂)
    (hpair : (I.filter (fun l => n l=35)).card≤4)
    (hcount : ∀ z, (I.filter (fun l => n l=z)).card≤
      typeWeight w₁ w₂ w₃ (decide (5∣z),decide (7∣z)))
    (hnum : ∀ (M hi : ℕ), 48≤M → 48611≤hi → ∀ qs : List ℕ, qs.Pairwise (· < ·) →
      (∀ q∈qs, q∈primesBetween 48611 hi) →
      4/((r₁:ℝ)*r₂)+exactRun (twoCoreRows r₁ r₂ w₁ w₂ w₃) M
        (stagesNo5++qs.map fun q => (q,q)) delta0/((r₁:ℝ)*r₂)<1) :
    ¬ CoversFam I n b := by
  classical
  let hi := max 48611 (I.sup n)
  let qs := (primesBetween 48611 hi).sort (· ≤ ·)
  have hhi : 48611≤hi := le_max_left _ _
  have hmem : ∀ q∈qs, q∈primesBetween 48611 hi := fun q h => (Finset.mem_sort _).mp h
  have hlarge : ∀ q∈qs, 48611<q := fun q h => (mem_Ioc.mp (mem_filter.mp (hmem q h)).1).1
  have hprime : ∀ q∈qs, q.Prime := fun q h => (mem_filter.mp (hmem q h)).2
  have hsorted := sorted_primesBetween 48611 hi
  have hall : ∀ d∈I, ∀ p∈(n d).primeFactors, ∃ i<(primeScheduleNo5 qs).length+2, coordPrime57 qs i=p := by
    intro d hd p hp
    obtain ⟨hpP,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases h5 : p=5
    · exact ⟨0,by omega,by simp [coordPrime57,h5]⟩
    have hc := hcop d hd
    have hp5 : 5<p := by
      have h2 := hpP.two_le
      by_contra! hh
      have hp_cases : p=2 ∨ p=3 ∨ p=4 := by omega
      rcases hp_cases with h | h | h
      · exact hc.1 (h ▸ hpd)
      · exact hc.2 (h ▸ hpd)
      · rw [h] at hpP; norm_num at hpP
    have hl : 48612≤p → p∈qs := by
      intro hlarge'
      apply (Finset.mem_sort _).mpr
      apply mem_filter.mpr
      refine ⟨mem_Ioc.mpr ⟨by omega,?_⟩,hpP⟩
      have hpd' := Nat.le_of_dvd (by have := hgt d hd; omega) hpd
      exact hpd'.trans ((Finset.le_sup (f:=n) hd).trans (le_max_right _ _))
    obtain ⟨i,hi',he⟩ := coordPrimeNo5_contains qs hpP hp5 hl
    refine ⟨i+1,by omega,?_⟩
    simp [coordPrime57,he]
  have hden : ∀ s∈primeScheduleNo5 qs, 2≤s.2 := by
    intro s hs
    unfold primeScheduleNo5 at hs
    rcases List.mem_append.mp hs with h | h
    · exact denominatorsNo5 s h
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact (hprime q hq).two_le
  have hL : 48≤(primeScheduleNo5 qs).length+1 := by
    have hp : stages.length=4997 := by decide +kernel
    rw [stages_cons,List.length_cons] at hp
    have hp' : stagesNo5.length=4996 := by omega
    simp [primeScheduleNo5,hp']; omega
  have hn := hnum _ hi hL hhi qs hsorted hmem
  exact two_core_arithmetic_noncover I n b r₁ r₂ 5 7 w₁ w₂ w₃ 4 hr₁ hr₂ hrc₁ hrc₂ (by decide)
    (coordPrime57 qs) (coordDelta57 qs) (primeScheduleNo5 qs)
    (by simp [coordPrime57]) (by simpa [coordPrime57,coordPrimeNo5] using coordPrime_zero qs)
    (coordPrime57_ge_two qs hprime) (coordDelta57_range qs hprime)
    (by simp [coordDelta57]) (by simpa [coordDelta57,coordDeltaNo5] using coordDelta_zero qs)
    (fun _ h => coordPrime57_prime qs hprime h) (coordPrime57_inj qs hsorted hlarge)
    (coord57_param qs hprime) hden hgt hsq hall hsing₁ hsing₂ hpair hcount hn

theorem centres57_exactRun_rows (M : ℕ) :
    ∀ (ss : List Stage) (v : ℕ → ℝ),
    exactRun (twoCoreRows 3 5 2 2 4) M ss v=exactRun Centres57.gridRows M ss v
  | [],_ => rfl
  | (t,d)::ss,v => by
    simp only [exactRun,centres57_exactRun_rows M ss]
    simp only [twoCoreRows,Centres57.gridRows,rowsExactOn,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]
    norm_num
    ring

theorem centres57_scheduled_noncover {ι : Type*}
    (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (hgt : ∀ l∈I, 1<n l) (hsq : ∀ l∈I, Squarefree (n l))
    (hcop : ∀ l∈I, ¬2∣n l ∧ ¬3∣n l)
    (hsing₁ : (I.filter (fun l => n l=5)).card≤2)
    (hsing₂ : (I.filter (fun l => n l=7)).card≤2)
    (hpair : (I.filter (fun l => n l=35)).card≤4)
    (hcount : ∀ z, (I.filter (fun l => n l=z)).card≤typeWeight 2 2 4 (decide (5∣z),decide (7∣z))) :
    ¬ CoversFam I n b := by
  refine two_core_57_scheduled_noncover I n b 3 5 2 2 4 (by decide) (by decide) (by decide) (by decide)
    hgt hsq hcop hsing₁ hsing₂ hpair hcount ?_
  intro M hi hM hhi qs hqs hmem
  rw [centres57_exactRun_rows]
  norm_num
  exact Centres57.gridNumerical M hi hM hhi qs hqs hmem

theorem double5_double7_scheduled_noncover {ι : Type*}
    (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (hgt : ∀ l∈I, 1<n l) (hsq : ∀ l∈I, Squarefree (n l))
    (hcop : ∀ l∈I, ¬2∣n l ∧ ¬3∣n l)
    (hsing₁ : (I.filter (fun l => n l=5)).card≤1)
    (hsing₂ : (I.filter (fun l => n l=7)).card≤3)
    (hpair : (I.filter (fun l => n l=35)).card≤4)
    (hcount : ∀ z, (I.filter (fun l => n l=z)).card≤typeWeight 1 3 4 (decide (5∣z),decide (7∣z))) :
    ¬ CoversFam I n b := by
  refine two_core_57_scheduled_noncover I n b 4 4 1 3 4 (by decide) (by decide) (by decide) (by decide)
    hgt hsq hcop hsing₁ hsing₂ hpair hcount ?_
  intro M hi hM hhi qs hqs hmem
  have h := DoubleFiveOppositeDoubleSeven.gridNumerical M hi hM hhi qs hqs hmem
  norm_num [twoCoreRows,DoubleFiveOppositeDoubleSeven.gridRows] at h ⊢
  exact h

end NDCSGeneral
