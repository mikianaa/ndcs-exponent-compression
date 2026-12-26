import NDCSGeneral.RectangleTailLaw
import NDCSGeneral.RectangleCapsNo15
import NDCSGeneral.RectangleCapsTwo15
import NDCSGeneral.Centre5ThreeArithmetic
import NDCSGeneral.GeneralTwoCoreSchedule
namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid
attribute [local irreducible] Centre5FourPrefix.gStages Centre7No5.stagesNo5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem fullSchedule_ge5 (qs : List ℕ) (hlarge : ∀ q∈qs,48611<q) {p : ℕ}
    (hp : p∈(fullSchedule qs).map stagePrime) : 5≤p := by
  have h := (fullSchedule_perm qs).mem_iff.mp hp
  rw [primeList_eq,List.mem_cons,List.mem_append] at h
  rcases h with h|h|h
  · omega
  · have hcheck : ∀ p∈prefixPrimes,5≤p := by decide +kernel
    exact hcheck p h
  · have := hlarge p h
    omega

theorem ordinary35_eq (qs : List ℕ) (hs : qs.Pairwise (·<·)) (hq : ∀ q∈qs,48611<q) :
    ordinarySchedule 3 5 qs=Centre5FourPrefix.gStages++qs.map fun q=>(q,q) := by
  have hn := fullSchedule_nodup qs hs hq
  have hnofive : ∀ s∈(2,12)::primeScheduleNo5 qs, stagePrime s != 5 := by
    intro s h
    apply bne_iff_ne.mpr
    intro he
    unfold fullSchedule at hn
    simp only [List.map_cons,List.nodup_cons] at hn
    apply hn.1
    change stagePrime (2,8) ∈ (stagePrime (2,12))::(primeScheduleNo5 qs).map stagePrime
    rw [show stagePrime (2,8)=5 by decide,←he]
    exact List.mem_map.mpr ⟨s,h,rfl⟩
  have hnothree : ∀ s∈(2,12)::primeScheduleNo5 qs, stagePrime s != 3 := by
    intro s hs
    apply bne_iff_ne.mpr
    have hh := fullSchedule_ge5 qs hq (List.mem_map.mpr ⟨s,List.mem_cons_of_mem _ hs,rfl⟩)
    omega
  unfold ordinarySchedule fullSchedule
  rw [List.filter_cons_of_neg (by decide),List.filter_eq_self.mpr]
  · rw [Centre5FourPrefix.stage_relation]
    simp [primeScheduleNo5]
  · intro s hs
    simp only [hnothree s hs,hnofive s hs,Bool.true_and]

theorem rectangle_routed_noncover
    (two : Bool) (hnum : RectangleNumerical two) (D : Finset ℕ) (a b : ℕ→ℤ)
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d) (hW : WeakLocal D a)
    (h2 : 2∈D) (h3 : 3∈D) (h5 : 5∈D) (h10 : 10∈D) (hb : ParityKeys D a b)
    (hcase : if two then 15∈D ∧ 30∈D ∧ b 15≡b 30 [ZMOD 5] else 15∉D ∧ 30∉D) :
    ¬ Covers D a := by
  classical
  intro hcov
  let I := D.erase 2
  have h4 : ∀ d∈D, ¬4∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  have hpar : CoversFam I half b := by
    intro t
    obtain ⟨d,hd,hx⟩ := hcov (a 2+1+2*t)
    have hne : d≠2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := (Int.modEq_iff_dvd).1 hx
      omega
    exact ⟨d,mem_erase.mpr ⟨hne,hd⟩,(hb d (mem_erase.mpr ⟨hne,hd⟩) t).2 hx⟩
  have hhalf (d : ℕ) (hd : d∈I) : ¬2∣half d ∧ 1<half d := by
    obtain ⟨hne,hdD⟩ := mem_erase.mp hd
    exact half_odd_gt d (hgt d hdD) hne (h4 d hdD)
  let hi := max 33554432 (I.sup half)
  let qs := (primesBetween 48611 hi).sort (·≤·)
  let ss := ordinarySchedule 3 5 qs
  let q := coordPrimeG 3 5 qs
  let δ := coordDeltaG 3 5 qs
  let P := Centre5FourPrefix.gStages.length
  have hhi : 33554432≤hi := le_max_left _ _
  have hmem : ∀ q∈qs,q∈primesBetween 48611 hi := fun q h=>(Finset.mem_sort _).mp h
  have hlarge : ∀ q∈qs,48611<q := fun q h=>(mem_Ioc.mp (mem_filter.mp (hmem q h)).1).1
  have hp : ∀ q∈qs,q.Prime := fun q h=>(mem_filter.mp (hmem q h)).2
  have hsorted := sorted_primesBetween 48611 hi
  have hinj := coordPrimeG_inj 3 5 (by decide) qs hsorted hlarge
  have he : ss=Centre5FourPrefix.gStages++qs.map fun q=>(q,q) := ordinary35_eq qs hsorted hlarge
  have hP : P≤ss.length := by rw [he,List.length_append]; omega
  have hall : ∀ d∈I, ∀ p∈(half d).primeFactors, ∃ i<ss.length+2,q i=p := by
    intro d hd p hm
    obtain ⟨hpP,hpd,_⟩ := Nat.mem_primeFactors.mp hm
    by_cases h3p : p=3
    · exact ⟨0,by omega,(coordPrimeG_zero 3 5 qs).trans h3p.symm⟩
    have hq5 : 5≤p := by
      have h2 := hpP.two_le
      by_contra! hh
      rcases (show p=2 ∨ p=3 ∨ p=4 by omega) with rfl|rfl|rfl
      · exact (hhalf d hd).1 hpd
      · exact h3p rfl
      · norm_num at hpP
    apply coordPrimeG_contains 3 5 qs hpP hq5
    intro hlarge'
    apply (Finset.mem_sort _).mpr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(Nat.le_of_dvd (by have := (hhalf d hd).2; omega) hpd).trans ((Finset.le_sup (f:=half) hd).trans (le_max_right _ _))⟩,hpP⟩
  have hden : ∀ s∈ss,2≤s.2 := by
    intro s hs
    have hh := fullSchedule_half qs (fun q h=>(hp q h).two_le) s (List.mem_filter.mp hs).1
    omega
  have hsing1 : (I.filter fun d=>half d=3).card≤1 := by simpa using doubled_five_multiplicity D a hgt hsq hW h2 h10 3
  have hsing2 : (I.filter fun d=>half d=5).card≤2 := by simpa using doubled_five_multiplicity D a hgt hsq hW h2 h10 5
  have hpair : (I.filter fun d=>half d=15).card≤(if two then 2 else 0) := by
    cases two
    · simp only [Bool.false_eq_true,if_false] at hcase ⊢
      rw [show (I.filter fun d=>half d=15)=∅ by
        apply eq_empty_iff_forall_notMem.mpr
        intro d hd
        obtain ⟨hdi,hm⟩ := mem_filter.mp hd
        rcases half_fifteen_cases hm with rfl|rfl
        · exact hcase.1 (mem_erase.mp hdi).2
        · exact hcase.2 (mem_erase.mp hdi).2]
      simp
    · simpa using doubled_five_multiplicity D a hgt hsq hW h2 h10 15
  have hcount : ∀ z, z≠3 → (I.filter fun d=>half d=z).card ≤ typeWeight (rectW₁ two) 2 2 (decide (3∣z),decide (5∣z)) := by
    intro z hz
    have hh := doubled_five_multiplicity D a hgt hsq hW h2 h10 z
    cases two
    · by_cases h3z : 3∣z <;> by_cases h5z : 5∣z <;> simpa [typeWeight,rectW₁,h3z,h5z] using hh
    · simp only [if_true] at hcase
      by_cases h3z : 3∣z <;> by_cases h5z : 5∣z
      · simpa [typeWeight,rectW₁,h3z,h5z] using hh
      · have he' : (I.filter fun d=>half d=z)=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro d hd
          obtain ⟨hdi,hm⟩ := mem_filter.mp hd
          exact two15_three_only_absent hgt hW hb h3 hcase.1 hcase.2.1 hcase.2.2 hdi (hm.symm ▸ hz) (hm.symm ▸ h3z) (hm.symm ▸ h5z)
        simp [he']
      · simpa [typeWeight,rectW₁,h3z,h5z] using hh
      · simpa [typeWeight,rectW₁,h3z,h5z] using hh
  have hq : ∀ k<P,(q (k+2)).Prime ∧ 7≤q (k+2) := by
    intro k hk
    have hk' : k+2<ss.length+2 := by omega
    have hqp := coordPrimeG_prime 3 5 (by decide) (by decide) qs hp hk'
    have hqn3 : q (k+2)≠3 := by
      intro hh
      have h := hinj hk' (show 0<ss.length+2 by omega) (hh.trans (coordPrimeG_zero 3 5 qs).symm)
      omega
    have hqn5 : q (k+2)≠5 := by
      intro hh
      have h := hinj hk' (show 1<ss.length+2 by omega) (hh.trans (coordPrimeG_one 3 5 qs).symm)
      omega
    have hg : 5≤q (k+2) := by
      change 5≤coordPrimeG 3 5 qs (k+2)
      rw [coordPrimeG_next 3 5 qs k (by omega : k<ss.length)]
      apply fullSchedule_ge5 qs hlarge
      have hm : ss.getD k (0,10)∈ss := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : k<ss.length)]
        exact List.getElem_mem _
      exact List.mem_map.mpr ⟨_,(List.mem_filter.mp hm).1,rfl⟩
    exact ⟨hqp,by
      rcases prime_ge5_cases hqp hg with h|h|h
      · exact (hqn5 h).elim
      · exact h ▸ (by decide : 7≤7)
      · exact (by omega : 7≤coordPrimeG 3 5 qs (k+2))⟩
  have hqi : Set.InjOn (fun k=>q (k+2)) (Set.Iio P) := by
    intro i hI j hJ hh
    have hi' : i<P := hI
    have hj' : j<P := hJ
    have h := hinj (show i+2<ss.length+2 by omega) (show j+2<ss.length+2 by omega) hh
    omega
  apply rectangle_arithmetic_noncover I half b two (if two then 2 else 0) P q δ ss
    (coordPrimeG_zero 3 5 qs) (coordPrimeG_one 3 5 qs) (coordPrimeG_ge_two 3 5 (by decide) (by decide) qs hp)
    (coordDeltaG_range 3 5 (by decide) (by decide) qs hp) (coordDeltaG_zero 3 5 qs) (coordDeltaG_one 3 5 qs)
    (fun _ h=>coordPrimeG_prime 3 5 (by decide) (by decide) qs hp h) hinj
    (coordG_param 3 5 (by decide) (by decide) qs hp) hden (fun d hd=>(hhalf d hd).2)
    (fun d hd=>(hsq d (mem_erase.mp hd).2).squarefree_of_dvd (half_dvd d)) hall hsing1 hsing2 hpair hcount hP _ _ hpar
  · intro a₁ a₂ ha₁ ha₂ hav1 hav2
    cases two
    · exact no15_caps hgt hW hb q P hq hqi a₁ a₂ ha₁ ha₂
    · exact two15_caps hgt hW hb h3 h5 h10 hcase.1 hcase.2.1 hcase.2.2 q P hq hqi a₁ a₂ ha₁ ha₂ hav1 hav2
  · intro T₁ T₂ T₃ hcap hT₁ hT₂ hT₃
    rw [he]
    have hh := hnum hi hhi T₁ T₂ T₃ hcap hT₁ hT₂ hT₃
    cases two <;> simpa [P,qs] using hh
end NDCSGeneral
