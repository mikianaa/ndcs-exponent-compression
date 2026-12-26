import NDCSGeneral.Centre5ThreeArithmetic
import NDCSGeneral.Centre5FourNumerical
namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid CertStep Average7Prefix Centre7No5
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
attribute [local irreducible] stages stagesNo5 Centre5ThreePrefix.gStages Centre5FourPrefix.gStages
theorem centre5_four_scheduled_noncover {ι : Type*}
    (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) 
    (hgt : ∀ l∈I, 1<n l) (hsq : ∀ l∈I, Squarefree (n l))
    (hcop : ∀ l∈I, ¬2∣n l ∧ ¬3∣n l)
    (hcount : ∀ z, (I.filter (fun l => n l=z)).card ≤ (if 5∣z then 4 else 1))
    (hsing : (I.filter (fun l => n l=5)).card≤2)
    (hbare : ∀ l∈I, ∀ e∈I, ∀ p q : ℕ, p.Prime → q.Prime → p≠q →
      n l=5*p → n e=5*q → ¬ b l≡b e [ZMOD 5]) :
    ¬ CoversFam I n b := by
  classical
  let p := 5
  have hp : p.Prime := Nat.prime_five
  let hi := max 131072 (I.sup n)
  let qs' := (primesBetween 131072 hi).sort (· ≤ ·)
  let qs := ExtendedTail.ePrimes++qs'
  have hhi : 131072≤hi := le_max_left _ _
  have heQs : qs = (primesBetween 48611 hi).sort (· ≤ ·) := by
    have hs1 := ExtendedTail.ePrimes_sorted
    have hs2 := sorted_primesBetween 131072 hi
    have hall : qs.Pairwise (· < ·) := by
      apply List.pairwise_append.mpr
      refine ⟨hs1,hs2,?_⟩
      intro x hx y hy
      have hx' := (mem_Ioc.mp (mem_filter.mp ((ExtendedTail.mem_ePrimes x).mp hx)).1).2
      have hy' := (mem_Ioc.mp (mem_filter.mp ((Finset.mem_sort _).mp hy)).1).1
      omega
    apply List.Perm.eq_of_pairwise' hall (sorted_primesBetween 48611 hi)
    apply List.perm_ext_iff_of_nodup hall.nodup (sorted_primesBetween 48611 hi).nodup |>.mpr
    intro x
    simp only [qs,List.mem_append,ExtendedTail.mem_ePrimes,qs',Finset.mem_sort]
    rw [primesBetween_split 48611 131072 hi (by decide) hhi,mem_union]

  have hmem : ∀ q∈qs, q∈primesBetween 48611 hi := fun q h => (Finset.mem_sort _).mp (heQs ▸ h)
  have hlarge : ∀ q∈qs, 48611<q := fun q h => (mem_Ioc.mp (mem_filter.mp (hmem q h)).1).1
  have hprime : ∀ q∈qs, q.Prime := fun q h => (mem_filter.mp (hmem q h)).2
  have hsorted : qs.Pairwise (· < ·) := heQs.symm ▸ sorted_primesBetween 48611 hi
  have hall : ∀ d∈I, ∀ q∈(n d).primeFactors, ∃ i<(ordinarySchedule1 p qs).length+1, coordPrimeG1 p qs i=q := by
    intro d hd q hq
    obtain ⟨hqP,hqd,_⟩ := Nat.mem_primeFactors.mp hq
    have hc := hcop d hd
    have hq5 : 5≤q := by
      have h2 := hqP.two_le
      by_contra! hh
      have hp_cases : q=2 ∨ q=3 ∨ q=4 := by omega
      rcases hp_cases with h | h | h
      · exact hc.1 (h ▸ hqd)
      · exact hc.2 (h ▸ hqd)
      · rw [h] at hqP; norm_num at hqP
    apply coordPrimeG_contains1 p qs hqP hq5
    intro hlarge'
    rw [heQs]
    apply (Finset.mem_sort _).mpr
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by omega,?_⟩,hqP⟩
    have hqd' := Nat.le_of_dvd (by have := hgt d hd; omega) hqd
    exact hqd'.trans ((Finset.le_sup (f:=n) hd).trans (le_max_right _ _))
  have hden : ∀ s∈ordinarySchedule1 p qs, 2≤s.2 := by
    intro s hs
    have hh := fullSchedule_half qs (fun q h => (hprime q h).two_le) s (List.mem_filter.mp hs).1
    omega
  have he := ordinary5_eq qs hsorted hlarge
  have hrel : Centre5ThreePrefix.gStages=Centre5FourPrefix.gStages := by
    rw [Centre5ThreePrefix.stage_relation,Centre5FourPrefix.stage_relation]
  rw [hrel] at he
  have he' : ordinarySchedule1 5 qs=Centre5FourPrefix.gStages++(ExtendedTail.eStages++qs'.map fun q => (q,q)) := by
    rw [he,ExtendedTail.eStages_eq]
    simp [qs,List.map_append]
  have hP : Centre5FourPrefix.gStages.length≤(ordinarySchedule1 p qs).length := by
    change Centre5FourPrefix.gStages.length≤(ordinarySchedule1 5 qs).length
    rw [he,List.length_append]; omega
  refine bare_core_arithmetic_noncover I n b 3 p 4 Centre5FourPrefix.gStages.length (by decide) (by decide)
    (coordPrimeG1 p qs) (coordDeltaG1 p qs) (ordinarySchedule1 p qs)
    (coordPrimeG_zero1 p qs) (coordPrimeG_ge_two1 p hp qs hprime)
    (coordDeltaG_range1 p hp qs hprime) (coordDeltaG_zero1 p qs)
    (fun _ h => coordPrimeG_prime1 p hp qs hprime h) (coordPrimeG_inj1 p qs hsorted hlarge)
    (coordG_param1 p hp qs hprime) hden hgt hsq hall hsing hcount hP ?_ ?_
  · intro l hl e he i hi j hj hij hli hej
    have hneq : coordPrimeG1 p qs (i+1)≠coordPrimeG1 p qs (j+1) := by
      intro h
      have hh := coordPrimeG_inj1 p qs hsorted hlarge (show i+1<(ordinarySchedule1 p qs).length+1 by omega) (show j+1<(ordinarySchedule1 p qs).length+1 by omega) h
      omega
    exact hbare l hl e he _ _ (coordPrimeG_prime1 p hp qs hprime (by omega : i+1<(ordinarySchedule1 p qs).length+1))
      (coordPrimeG_prime1 p hp qs hprime (by omega : j+1<(ordinarySchedule1 p qs).length+1)) hneq hli hej
  · intro T hT hmem'
    change (∑ k∈range (ordinarySchedule1 5 qs).length,
        rowsExactOn (shiftedCoreRows 3 (4+1) (if k<Centre5FourPrefix.gStages.length ∧ k∉T then 4 else 0))
          ((ordinarySchedule1 5 qs).getD k (0,2)).1 ((ordinarySchedule1 5 qs).getD k (0,2)).2
          (range ((ordinarySchedule1 5 qs).length+1)) (lawAfter ((ordinarySchedule1 5 qs).take k) delta0)/3)<1
    rw [he']
    exact Centre5FourPrefix.full_numerical T hT hmem' hi hhi qs' (sorted_primesBetween 131072 hi)
      (fun q h => (Finset.mem_sort _).mp h)

end NDCSGeneral
