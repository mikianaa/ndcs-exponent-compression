import NDCSGeneral.Centre5ThreeNumerical
import NDCSGeneral.Centre5BareGeometry

namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid CertStep Average7Prefix Centre7No5
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
attribute [local irreducible] stages stagesNo5 Centre5ThreePrefix.gStages

theorem ordinary5_eq (qs : List ℕ) (hs : qs.Pairwise (· < ·)) (hq : ∀ q∈qs,48611<q) :
    ordinarySchedule1 5 qs=Centre5ThreePrefix.gStages++qs.map fun q => (q,q) := by
  have hn := fullSchedule_nodup qs hs hq
  unfold fullSchedule at hn
  simp only [List.map_cons,List.nodup_cons] at hn
  have hnofive : ∀ s∈(2,12)::primeScheduleNo5 qs, stagePrime s != 5 := by
    intro s h
    apply bne_iff_ne.mpr
    intro he
    apply hn.1
    change stagePrime (2,8) ∈ (stagePrime (2,12))::(primeScheduleNo5 qs).map stagePrime
    rw [show stagePrime (2,8)=5 by decide,← he]
    exact List.mem_map.mpr ⟨s,h,rfl⟩
  unfold ordinarySchedule1 fullSchedule
  rw [List.filter_cons_of_neg (by decide),List.filter_eq_self.mpr hnofive]
  rw [Centre5ThreePrefix.stage_relation]
  simp [primeScheduleNo5]

theorem centre5_three_scheduled_noncover {ι : Type*}
    (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) 
    (hgt : ∀ l∈I, 1<n l) (hsq : ∀ l∈I, Squarefree (n l))
    (hcop : ∀ l∈I, ¬2∣n l ∧ ¬3∣n l)
    (hcount : ∀ z, (I.filter (fun l => n l=z)).card ≤ (if 5∣z then 3 else 1))
    (hbare : ∀ l∈I, ∀ e∈I, ∀ p q : ℕ, p.Prime → q.Prime → p≠q →
      n l=5*p → n e=5*q → ¬ b l≡b e [ZMOD 5]) :
    ¬ CoversFam I n b := by
  classical
  let p := 5
  have hp : p.Prime := Nat.prime_five
  let hi := max 48611 (I.sup n)
  let qs := (primesBetween 48611 hi).sort (· ≤ ·)
  have hhi : 48611≤hi := le_max_left _ _
  have hmem : ∀ q∈qs, q∈primesBetween 48611 hi := fun q h => (Finset.mem_sort _).mp h
  have hlarge : ∀ q∈qs, 48611<q := fun q h => (mem_Ioc.mp (mem_filter.mp (hmem q h)).1).1
  have hprime : ∀ q∈qs, q.Prime := fun q h => (mem_filter.mp (hmem q h)).2
  have hsorted := sorted_primesBetween 48611 hi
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
  have hP : Centre5ThreePrefix.gStages.length≤(ordinarySchedule1 p qs).length := by
    change Centre5ThreePrefix.gStages.length≤(ordinarySchedule1 5 qs).length
    rw [he,List.length_append]; omega
  have hsing : (I.filter (fun l => n l=p)).card≤p-2 := by
    have h := hcount 5
    simpa [p] using h
  refine bare_core_arithmetic_noncover I n b 2 p 3 Centre5ThreePrefix.gStages.length (by decide) (by decide)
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
        rowsExactOn (shiftedCoreRows 2 (3+1) (if k<Centre5ThreePrefix.gStages.length ∧ k∉T then 3 else 0))
          ((ordinarySchedule1 5 qs).getD k (0,2)).1 ((ordinarySchedule1 5 qs).getD k (0,2)).2
          (range ((ordinarySchedule1 5 qs).length+1)) (lawAfter ((ordinarySchedule1 5 qs).take k) delta0)/2)<1
    rw [he]
    exact Centre5ThreePrefix.full_numerical T hT hmem' hi hhi qs hsorted hmem

end NDCSGeneral
