/- Full numeric and generic arithmetic single-core theorem with 5 omitted. -/
import NDCSGeneral.Centre7No5Prefix
import NDCSGeneral.Centre7Arithmetic

namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid Average7Prefix Centre7No5
set_option maxRecDepth 100000
set_option maxHeartbeats 200000
attribute [local irreducible] stages stagesNo5

theorem centre7_no5_numerical (M hi : ℕ) (hM : 48≤M) (hhi : 48611≤hi)
    (qs : List ℕ) (hs : qs.Pairwise (· < ·)) (hmem : ∀ q∈qs, q∈primesBetween 48611 hi) :
    exactRun (singleCoreRows 3 5) M (stagesNo5++qs.map fun q => (q,q)) delta0/3 < 1 := by
  let v := lawAfter stagesNo5 delta0
  have hnon : ∀ j, 0≤delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hzero : ∀ j, 0<j → delta0 j=0 := by intro j hj; simp [delta0,ne_of_gt hj]
  have hv : ∀ j, 0≤v j := lawAfter_nonneg _ _ denominatorsNo5 hnon
  have hv0 : ∀ j, stagesNo5.length<j → v j=0 := by
    intro j hj
    exact lawAfter_support _ _ 0 hzero j (by simpa using hj)
  have hq : ∀ q∈qs, 2≤q := fun q h => ((mem_filter.mp (hmem q h)).2).two_le
  have hm : moment 2 stagesNo5.length v≤1600 := by
    unfold v
    rw [actual_moment_product]
    exact moment2No5
  have hn : 0≤moment 2 stagesNo5.length v := sum_nonneg (fun j _ => mul_nonneg (hv j) (by positivity))
  have htail := exact_tail_le (singleCoreRows 3 5) M qs stagesNo5.length v hq hv hv0
  have hL := Ltail_le_Ptail qs 48611 hi hhi hs hmem
  have hpn := Ptail_nonneg 48611 hi
  have hrow : rowSquareMass (singleCoreRows 3 5)=27 := by decide
  rw [hrow] at htail
  have htail' : exactRun (singleCoreRows 3 5) M (qs.map fun q => (q,q)) v≤
      27*1600*Ptail 48611 hi := by
    change _ ≤ (27:ℝ)*moment 2 stagesNo5.length v*Ltail qs at htail
    exact htail.trans ((mul_le_mul_of_nonneg_left hL (mul_nonneg (by norm_num) hn)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hpn))
  have hpre := fullPrefixNo5 M hM
  change exactRun (singleCoreRows 3 5) M stagesNo5 delta0/3 < _ at hpre
  have hfine := fine_tail_any hi
  rw [exactRun_append]
  change (_+exactRun (singleCoreRows 3 5) M (qs.map fun q => (q,q)) v)/3<_
  linarith

def primeScheduleNo5 (qs : List ℕ) : List Stage := stagesNo5++qs.map (fun q => (q,q))
def coordPrimeNo5 (qs : List ℕ) (i : ℕ) : ℕ := coordPrime qs (if i=0 then 0 else i+1)
noncomputable def coordDeltaNo5 (qs : List ℕ) (i : ℕ) : ℝ := coordDelta qs (if i=0 then 0 else i+1)

theorem primeSchedule_cons (qs : List ℕ) : primeSchedule qs = (2,8)::primeScheduleNo5 qs := by
  unfold primeSchedule primeScheduleNo5
  rw [stages_cons,List.cons_append]

theorem coordPrimeOne (qs : List ℕ) : coordPrime qs 1=5 := by
  unfold coordPrime primeList
  rw [primeSchedule_cons,List.map_cons,List.getD_cons_succ,List.getD_cons_zero]
  decide

theorem skipIndex_inj : Function.Injective (fun i : ℕ => if i=0 then 0 else i+1) := by
  intro i j h
  change (if i=0 then 0 else i+1)=(if j=0 then 0 else j+1) at h
  split_ifs at h <;> omega

theorem skipIndex_lt (qs : List ℕ) {i : ℕ} (hi : i<(primeScheduleNo5 qs).length+1) :
    (if i=0 then 0 else i+1)<(primeSchedule qs).length+1 := by
  rw [primeSchedule_cons,List.length_cons]
  by_cases h : i=0 <;> simp [h] <;> omega

theorem coordPrimeNo5_contains (qs : List ℕ) {p : ℕ}
    (hp : p.Prime) (h5 : 5<p) (hh : 48612≤p → p∈qs) :
    ∃ i<(primeScheduleNo5 qs).length+1, coordPrimeNo5 qs i=p := by
  obtain ⟨i,hi,he⟩ := coordPrime_contains qs hp h5.le hh
  by_cases h0 : i=0
  · subst i
    exact ⟨0,by omega,by simpa [coordPrimeNo5] using he⟩
  have h1 : i≠1 := by
    intro h
    subst i
    rw [coordPrimeOne] at he
    omega
  have hi2 : 2 ≤ i := by omega
  refine ⟨i-1,?_ ,?_⟩
  · rw [primeSchedule_cons,List.length_cons] at hi
    omega
  · unfold coordPrimeNo5
    rw [if_neg (by omega : i-1≠0),show i-1+1=i by omega]
    exact he

theorem coord_schedule_paramNo5 (qs : List ℕ) (hq : ∀ q∈qs, q.Prime)
    (k : ℕ) (hk : k<(primeScheduleNo5 qs).length) :
    (coordPrimeNo5 qs (k+1):ℝ)*coordDeltaNo5 qs (k+1) = ((primeScheduleNo5 qs).getD k (0,2)).1/2 ∧
    1/((coordPrimeNo5 qs (k+1):ℝ)*(1-coordDeltaNo5 qs (k+1))) =
      2/((primeScheduleNo5 qs).getD k (0,2)).2 := by
  have h := coord_schedule_param qs hq (k+1) (by rw [primeSchedule_cons,List.length_cons]; omega)
  unfold coordPrimeNo5 coordDeltaNo5
  simp only [Nat.succ_ne_zero,if_false]
  rw [primeSchedule_cons,List.getD_cons_succ] at h
  exact h

theorem centre7_no5_scheduled_noncover {ι : Type*}
    (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (hgt : ∀ l∈I, 1<n l) (hsq : ∀ l∈I, Squarefree (n l))
    (hcop : ∀ l∈I, ¬2∣n l ∧ ¬3∣n l ∧ ¬5∣n l)
    (hsing : (I.filter (fun l => n l=7)).card≤4)
    (hcount : ∀ z, (I.filter (fun l => n l=z)).card ≤ (if 7∣z then 4 else 1)) :
    ¬ CoversFam I n b := by
  classical
  let hi := max 48611 (I.sup n)
  let qs := (primesBetween 48611 hi).sort (· ≤ ·)
  have hhi : 48611≤hi := le_max_left _ _
  have hmem : ∀ q∈qs, q∈primesBetween 48611 hi := fun q h => (Finset.mem_sort _).mp h
  have hlarge : ∀ q∈qs, 48611<q := fun q h => (mem_Ioc.mp (mem_filter.mp (hmem q h)).1).1
  have hprime : ∀ q∈qs, q.Prime := fun q h => (mem_filter.mp (hmem q h)).2
  have hsorted := sorted_primesBetween 48611 hi
  have hall : ∀ d∈I, ∀ p∈(n d).primeFactors, ∃ i<(primeScheduleNo5 qs).length+1, coordPrimeNo5 qs i=p := by
    intro d hd p hp
    obtain ⟨hpP,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    have hc := hcop d hd
    have hp5 : 5<p := by
      have h2 := hpP.two_le
      by_contra! hh
      have hp_cases : p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
      rcases hp_cases with h | h | h | h
      · exact hc.1 (h ▸ hpd)
      · exact hc.2.1 (h ▸ hpd)
      · rw [h] at hpP; norm_num at hpP
      · exact hc.2.2 (h ▸ hpd)
    apply coordPrimeNo5_contains qs hpP hp5
    intro hlarge'
    apply (Finset.mem_sort _).mpr
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by omega,?_⟩,hpP⟩
    have hpd' := Nat.le_of_dvd (by have := hgt d hd; omega) hpd
    exact hpd'.trans ((Finset.le_sup (f:=n) hd).trans (le_max_right _ _))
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
  have hnum := centre7_no5_numerical ((primeScheduleNo5 qs).length+1) hi hL hhi qs hsorted hmem
  refine single_core_arithmetic_noncover I n b 3 7 4 (by decide) (by decide)
    (coordPrimeNo5 qs) (coordDeltaNo5 qs) (primeScheduleNo5 qs) ?_ ?_ ?_ ?_ ?_ ?_
    (coord_schedule_paramNo5 qs hprime) hden hgt hsq hall hsing hcount hnum
  · simpa [coordPrimeNo5] using coordPrime_zero qs
  · intro i
    exact coordPrime_ge_two qs hprime _
  · intro i
    exact coordDelta_range qs hprime _
  · simpa [coordDeltaNo5] using coordDelta_zero qs
  · intro i hi
    exact coordPrime_prime qs hprime (skipIndex_lt qs hi)
  · intro i hi j hj h
    apply skipIndex_inj
    exact coordPrime_inj qs hsorted hlarge (skipIndex_lt qs hi) (skipIndex_lt qs hj) h

end NDCSGeneral
