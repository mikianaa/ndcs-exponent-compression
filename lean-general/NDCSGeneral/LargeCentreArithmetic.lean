/- Alternative one-star argument for large centres. At least 7 digits
   survive at 11, and at least 9 survive at primes >=13. The actual
   ordinary schedule is a subsequence of the verified scalar grid. -/
import NDCSGeneral.GeneralSingleCoreSchedule
import NDCSGeneral.LargeCentre11
import NDCSGeneral.LargeCentreGe13

namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid CertStep Average7Prefix Centre7No5
set_option maxRecDepth 100000
set_option maxHeartbeats 200000
attribute [local irreducible] stages stagesNo5

theorem ordinary11_sublist (qs : List ℕ) :
    (ordinarySchedule1 11 qs).Sublist (LargeCentre11.gStages++qs.map fun q => (q,q)) := by
  unfold ordinarySchedule1 fullSchedule primeScheduleNo5
  have hs : stagesNo5=(8,14)::LargeCentre11.gStages.tail.tail := by
    have h := LargeCentre11.stage_relation
    rw [stages_cons] at h
    exact (List.cons.inj h).2
  rw [hs,LargeCentre11.gStage_cons,List.cons_append,List.cons_append]
  rw [List.filter_cons_of_pos (by decide),List.filter_cons_of_pos (by decide),List.filter_cons_of_neg (by decide)]
  exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ List.filter_sublist)

theorem ordinary_large_sublist (p : ℕ) (qs : List ℕ) :
    (ordinarySchedule1 p qs).Sublist (LargeCentreGe13.gStages++qs.map fun q => (q,q)) := by
  unfold ordinarySchedule1 fullSchedule primeScheduleNo5
  rw [LargeCentreGe13.stage_relation,List.cons_append,List.cons_append]
  exact List.filter_sublist

theorem largeCentre_numerical (p r : ℕ) (hcase : (p=11 ∧ r=7) ∨ (13≤p ∧ r=9))
    (hi : ℕ) (hhi : 48611≤hi) (qs : List ℕ) (hs : qs.Pairwise (· < ·))
    (hmem : ∀ q∈qs, q∈primesBetween 48611 hi) :
    exactRun (singleCoreRows r 5) ((ordinarySchedule1 p qs).length+1)
      (ordinarySchedule1 p qs) delta0/(r:ℝ)<1 := by
  have hq : ∀ q∈qs, 2≤q := fun q h => ((mem_filter.mp (hmem q h)).2).two_le
  rcases hcase with h | h
  · rcases h with ⟨rfl,rfl⟩
    let ys := LargeCentre11.gStages++qs.map (fun q => (q,q))
    have hL : 48≤ys.length+1 := by
      have h : 48≤LargeCentre11.gStages.length := by decide +kernel
      simp [ys]; omega
    have hden : ∀ s∈ys, 2≤s.2 := by
      intro s hs
      rcases List.mem_append.mp hs with h | h
      · exact LargeCentre11.gDenom s h
      · obtain ⟨q,hq',rfl⟩ := List.mem_map.mp h; exact hq q hq'
    have h := exactRun_full_sublist (singleCoreRows 7 5) (ordinary11_sublist qs) hden
    have hn := LargeCentre11.gridNumerical (ys.length+1) hi hL hhi qs hs hmem
    have hh : exactRun (singleCoreRows 7 5) (ys.length+1) ys delta0/(7:ℝ)<1 := by
      exact hn
    exact (div_le_div_of_nonneg_right h (by norm_num)).trans_lt hh
  · rcases h with ⟨hp,rfl⟩
    let ys := LargeCentreGe13.gStages++qs.map (fun q => (q,q))
    have hL : 48≤ys.length+1 := by
      have h : 48≤LargeCentreGe13.gStages.length := by decide +kernel
      simp [ys]; omega
    have hden : ∀ s∈ys, 2≤s.2 := by
      intro s hs
      rcases List.mem_append.mp hs with h | h
      · exact LargeCentreGe13.gDenom s h
      · obtain ⟨q,hq',rfl⟩ := List.mem_map.mp h; exact hq q hq'
    have h := exactRun_full_sublist (singleCoreRows 9 5) (ordinary_large_sublist p qs) hden
    have hn := LargeCentreGe13.gridNumerical (ys.length+1) hi hL hhi qs hs hmem
    have hh : exactRun (singleCoreRows 9 5) (ys.length+1) ys delta0/(9:ℝ)<1 := by
      exact hn
    exact (div_le_div_of_nonneg_right h (by norm_num)).trans_lt hh

theorem large_centre_scheduled_noncover {ι : Type*}
    (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (p : ℕ) (hp : p.Prime) (hp11 : 11≤p)
    (hgt : ∀ l∈I, 1<n l) (hsq : ∀ l∈I, Squarefree (n l))
    (hcop : ∀ l∈I, ¬2∣n l ∧ ¬3∣n l)
    (hcount : ∀ z, (I.filter (fun l => n l=z)).card ≤ (if p∣z then 4 else 1)) :
    ¬ CoversFam I n b := by
  classical
  let r := if p=11 then 7 else 9
  have hcase : (p=11 ∧ r=7) ∨ (13≤p ∧ r=9) := by
    by_cases h : p=11
    · exact Or.inl ⟨h,by simp [r,h]⟩
    · have h13 : 13≤p := by
        by_contra! hh
        have he : p=12 := by omega
        rw [he] at hp
        norm_num at hp
      exact Or.inr ⟨h13,by simp [r,h]⟩
  have hr : 2≤r := by rcases hcase with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
  have hrc : r≤p-4 := by rcases hcase with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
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
  have hnum := largeCentre_numerical p r hcase hi hhi qs hsorted hmem
  have hsing : (I.filter (fun l => n l=p)).card≤p-r := by
    have h := hcount p
    simp only [dvd_refl,if_true] at h
    omega
  exact single_core_arithmetic_noncover I n b r p 4 hr (by omega)
    (coordPrimeG1 p qs) (coordDeltaG1 p qs) (ordinarySchedule1 p qs)
    (coordPrimeG_zero1 p qs) (coordPrimeG_ge_two1 p hp qs hprime)
    (coordDeltaG_range1 p hp qs hprime) (coordDeltaG_zero1 p qs)
    (fun _ h => coordPrimeG_prime1 p hp qs hprime h) (coordPrimeG_inj1 p qs hsorted hlarge)
    (coordG_param1 p hp qs hprime) hden hgt hsq hall hsing hcount hnum

end NDCSGeneral
