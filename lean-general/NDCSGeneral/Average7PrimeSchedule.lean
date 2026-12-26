import NDCSGeneral.Average7PrimeCore
namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid Average7Prefix
set_option maxHeartbeats 200000
set_option maxRecDepth 100000
set_option Elab.async false
attribute [local irreducible] primes5000 stages prefixPrimes
theorem drop_two_contains_of_sorted (ps : List ℕ) (hsort : ps.Pairwise (· < ·))
    (h2 : 2∈ps) (h3 : 3∈ps) {p : ℕ} (hp : p∈ps) (h5 : 5≤p) :
    p ∈ ps.drop 2 := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j,hj,he2⟩ := List.mem_iff_getElem.mp h2
  obtain ⟨k,hk,he3⟩ := List.mem_iff_getElem.mp h3
  have hs := List.pairwise_iff_getElem.mp hsort
  have hjk : j < k := by
    by_contra! hn
    rcases lt_or_eq_of_le hn with h | h
    · have hh := hs k j hk hj h
      rw [he2,he3] at hh
      omega
    · subst k
      omega
  have hki : k < i := by
    by_contra! hn
    rcases lt_or_eq_of_le hn with h | h
    · have hh := hs i k hi hk h
      rw [he,he3] at hh
      omega
    · subst k
      omega
  apply List.mem_iff_getElem.mpr
  refine ⟨i-2, by rw [List.length_drop]; omega, ?_⟩
  rw [List.getElem_drop]
  have hh : 2+(i-2)=i := by omega
  simpa only [hh] using he

theorem prefixPrimes_contains {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h7 : p ≠ 7) (hb : p < 48612) :
    p ∈ prefixPrimes := by
  unfold prefixPrimes
  apply List.mem_filter.mpr
  exact ⟨drop_two_contains_of_sorted primes5000 primes5000_sorted
    (mem_primes5000.mpr ⟨Nat.prime_two,by decide⟩)
    (mem_primes5000.mpr ⟨Nat.prime_three,by decide⟩)
    (mem_primes5000.mpr ⟨hp,hb⟩) h5, by simpa using h7⟩

theorem prefixStage_half (s : Stage) (hs : s ∈ stages) :
    s.1 ≤ stagePrime s ∧ s.1+s.2=2*stagePrime s ∧ 2 ≤ stagePrime s := by
  rw [← stages_eq] at hs
  exact ordinaryStages_half _ 3
    (fun p hp => (mem_primes5000.mp (List.mem_of_mem_drop hp)).1.two_le) s hs

def primeSchedule (qs : List ℕ) : List Stage := stages ++ qs.map (fun q => (q,q))

def primeList (qs : List ℕ) : List ℕ := 7 :: (primeSchedule qs).map stagePrime

def coordPrime (qs : List ℕ) (i : ℕ) : ℕ := (primeList qs).getD i 5

noncomputable def coordDelta (qs : List ℕ) (i : ℕ) : ℝ :=
  if i=0 then 0 else ((primeSchedule qs).getD (i-1) (0,10)).1/(2*(coordPrime qs i:ℝ))

theorem primeList_eq (qs : List ℕ) : primeList qs = 7 :: (prefixPrimes ++ qs) := by
  unfold primeList primeSchedule
  rw [List.map_append,prefixPrimes_eq,List.map_map]
  congr 2
  have h : (stagePrime ∘ fun q : ℕ => (q,q)) = id := by
    funext q
    change (q+q)/2=q
    omega
  rw [h,List.map_id]

theorem primeList_nodup (qs : List ℕ) (hs : qs.Pairwise (· < ·))
    (hq : ∀ q ∈ qs, 48611 < q) :
    (primeList qs).Nodup := by
  rw [primeList_eq,List.nodup_cons,List.nodup_append]
  refine ⟨?_,prefixPrimes_nodup,hs.nodup,?_⟩
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact (prefixPrimes_mem h).2.2 rfl
    · have := hq _ h
      omega
  · intro p hp q hq' he
    subst q
    have := (prefixPrimes_mem hp).2.1
    have := hq _ hq'
    omega

theorem primeList_length (qs : List ℕ) : (primeList qs).length = (primeSchedule qs).length+1 := by
  simp [primeList]

theorem coordPrime_mem (qs : List ℕ) {i : ℕ} (hi : i<(primeSchedule qs).length+1) :
    coordPrime qs i ∈ primeList qs := by
  unfold coordPrime
  have h : i < (primeList qs).length := by rwa [primeList_length]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem coordPrime_inj (qs : List ℕ) (hs : qs.Pairwise (· < ·)) (hq : ∀ q ∈ qs, 48611<q) :
    Set.InjOn (coordPrime qs) (Set.Iio ((primeSchedule qs).length+1)) := by
  intro i hi j hj h
  have hi' : i<(primeList qs).length := by rw [primeList_length]; exact hi
  have hj' : j<(primeList qs).length := by rw [primeList_length]; exact hj
  unfold coordPrime at h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] at h
  exact (primeList_nodup qs hs hq).getElem_inj_iff.mp h

theorem coordPrime_zero (qs : List ℕ) : coordPrime qs 0=7 := by
  rw [coordPrime,primeList,List.getD_cons_zero]

theorem getD_map_stagePrime (ss : List Stage) (k : ℕ) (hk : k<ss.length) :
    (ss.map stagePrime).getD k 5 = stagePrime (ss.getD k (0,10)) := by
  have hm : k < (ss.map stagePrime).length := by simpa using hk
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hm,List.getElem?_eq_getElem hk,List.getElem_map]
  rfl

theorem coordPrime_next (qs : List ℕ) (k : ℕ) (hk : k<(primeSchedule qs).length) :
    coordPrime qs (k+1)=stagePrime ((primeSchedule qs).getD k (0,10)) := by
  unfold coordPrime primeList
  rw [List.getD_cons_succ]
  exact getD_map_stagePrime _ k hk

theorem schedule_half (qs : List ℕ) (hq : ∀ q ∈ qs, 2 ≤ q) (s : Stage)
    (hs : s∈primeSchedule qs) :
    s.1 ≤ stagePrime s ∧ s.1+s.2=2*stagePrime s ∧ 2≤stagePrime s := by
  unfold primeSchedule at hs
  rcases List.mem_append.mp hs with h | h
  · exact prefixStage_half s h
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    have he : stagePrime (p,p)=p := by unfold stagePrime; simp; omega
    simp [he,hq p hp,two_mul]


theorem coordPrime_prime (qs : List ℕ) (hq : ∀ q ∈ qs, q.Prime) {i : ℕ}
    (hi : i < (primeSchedule qs).length+1) : (coordPrime qs i).Prime := by
  have hm := coordPrime_mem qs hi
  rw [primeList_eq,List.mem_cons,List.mem_append] at hm
  rcases hm with h | h | h
  · rw [h]; decide
  · exact (prefixPrimes_mem h).1
  · exact hq _ h

theorem coordPrime_ge_two (qs : List ℕ) (hq : ∀ q ∈ qs, q.Prime) (i : ℕ) :
    2≤coordPrime qs i := by
  by_cases hi : i < (primeSchedule qs).length+1
  · exact (coordPrime_prime qs hq hi).two_le
  · unfold coordPrime
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [primeList_length]; omega)]
    decide

theorem coordDelta_zero (qs : List ℕ) : coordDelta qs 0=0 := by simp [coordDelta]

theorem coordDelta_range (qs : List ℕ) (hq : ∀ q ∈ qs, q.Prime) (i : ℕ) :
    0≤coordDelta qs i ∧ coordDelta qs i≤1/2 := by
  cases i with
  | zero => rw [coordDelta_zero]; norm_num
  | succ k =>
    have hq2 := coordPrime_ge_two qs hq (k+1)
    have hqpos : (0:ℝ)<coordPrime qs (k+1) := by exact_mod_cast (by omega : 0<coordPrime qs (k+1))
    simp only [coordDelta,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    by_cases hk : k < (primeSchedule qs).length
    · have hmem : (primeSchedule qs).getD k (0,10) ∈ primeSchedule qs := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
        exact List.getElem_mem hk
      have hh := (schedule_half qs (fun q h => (hq q h).two_le) _ hmem).1
      rw [← coordPrime_next qs k hk] at hh
      constructor
      · positivity
      · apply (div_le_iff₀ (by positivity : (0:ℝ)<2*coordPrime qs (k+1))).2
        have hh' : (((primeSchedule qs).getD k (0,10)).1:ℝ) ≤ coordPrime qs (k+1) := by exact_mod_cast hh
        linarith
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : (primeSchedule qs).length≤k)]
      simp

theorem coord_schedule_param (qs : List ℕ) (hq : ∀ q ∈ qs, q.Prime)
    (k : ℕ) (hk : k < (primeSchedule qs).length) :
    (coordPrime qs (k+1):ℝ)*coordDelta qs (k+1) = ((primeSchedule qs).getD k (0,2)).1/2 ∧
    1/((coordPrime qs (k+1):ℝ)*(1-coordDelta qs (k+1))) = 2/((primeSchedule qs).getD k (0,2)).2 := by
  let s := (primeSchedule qs).getD k (0,10)
  have he : (primeSchedule qs).getD k (0,2)=s := by
    dsimp [s]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
    rfl
  have hmem : s ∈ primeSchedule qs := by
    dsimp [s]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk
  have hh := schedule_half qs (fun q h => (hq q h).two_le) s hmem
  have hqeq : coordPrime qs (k+1)=stagePrime s := coordPrime_next qs k hk
  have hqpos : (0:ℝ)<coordPrime qs (k+1) := by have := coordPrime_ge_two qs hq (k+1); exact_mod_cast (by omega : 0<coordPrime qs (k+1))
  have hs : (s.1:ℝ)+(s.2:ℝ)=2*coordPrime qs (k+1) := by
    rw [hqeq]
    exact_mod_cast hh.2.1
  have hspos : (0:ℝ)<s.2 := by
    have h := hh.1
    have h' := hh.2.1
    have h'' := hh.2.2
    exact_mod_cast (by omega : 0<s.2)
  simp only [coordDelta,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,he]
  change (coordPrime qs (k+1):ℝ)*((s.1:ℝ)/(2*coordPrime qs (k+1)))=(s.1:ℝ)/2 ∧ _
  constructor
  · field_simp
  · have h : (coordPrime qs (k+1):ℝ)*(1-(s.1:ℝ)/(2*coordPrime qs (k+1)))=(s.2:ℝ)/2 := by
      field_simp
      nlinarith
    rw [h]
    field_simp

/-- Each prime in the coordinate list has an actual valid index. -/
theorem coordPrime_exists (qs : List ℕ) {p : ℕ} (hp : p ∈ primeList qs) :
    ∃ i < (primeSchedule qs).length+1, coordPrime qs i = p := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
  refine ⟨i,by rwa [← primeList_length],?_⟩
  unfold coordPrime
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact he

theorem coordPrime_contains (qs : List ℕ) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hle : 48612 ≤ p → p ∈ qs) :
    ∃ i < (primeSchedule qs).length+1, coordPrime qs i=p := by
  apply coordPrime_exists
  rw [primeList_eq,List.mem_cons,List.mem_append]
  by_cases h7 : p=7
  · exact Or.inl h7
  · by_cases h : p < 48612
    · exact Or.inr (Or.inl (prefixPrimes_contains hp h5 h7 h))
    · exact Or.inr (Or.inr (hle (by omega)))

theorem sorted_primesBetween (lo hi : ℕ) :
    ((primesBetween lo hi).sort (· ≤ ·)).Pairwise (· < ·) := by
  let ps := (primesBetween lo hi).sort (· ≤ ·)
  have hle : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : ps.Nodup := Finset.sort_nodup _ _
  apply List.pairwise_iff_getElem.mpr
  intro i j hi' hj' hij
  have h := List.pairwise_iff_getElem.mp hle i j hi' hj' hij
  have hne : ps[i] ≠ ps[j] := by
    intro h
    have := hnd.getElem_inj_iff.mp h
    omega
  exact lt_of_le_of_ne h hne

/-- Real finite schedules exist for any two slices whose residual moduli
    are squarefree, exceed one and have no 2 or 3 factors. No numerical
    parameter or coverage claim is assumed. -/
theorem average7_scheduled_bounds_noncover
    (D : Finset ℕ) (b : ℕ → ℤ) (v w : ℤ)
    (bres : Bool → ℕ → ℤ)
    (hthree : ∀ side : Bool, (residualIndices D b (if side then w else v) 7).card ≤ 3)
    (hfour : ∀ (side : Bool) m, (residualIndices D b (if side then w else v) m).card ≤ 4)
    (hsix : ∀ m, (residualIndices D b v m).card + (residualIndices D b w m).card ≤ 6)
    (hD : ∀ d∈D, 1<d)
    (hsqD : ∀ d∈D, Squarefree d)
    (hgt : ∀ (side : Bool) d, d ∈ slice D b (if side then w else v) → 1 < red 3 (half d))
    (hcop : ∀ (side : Bool) d, d ∈ slice D b (if side then w else v) →
      ¬ 2∣red 3 (half d) ∧ ¬ 3∣red 3 (half d))
    (hfree : ∀ (side : Bool) m, ¬ 7∣m → (residualIndices D b (if side then w else v) m).card ≤ 1) :
    ¬ (∀ side : Bool, CoversFam (slice D b (if side then w else v)) (fun d => red 3 (half d)) (bres side)) := by
  classical
  let hi := max 48611 (D.sup id)
  let qs := (primesBetween 48611 hi).sort (· ≤ ·)
  have hhi : 48611 ≤ hi := le_max_left _ _
  have hmem : ∀ q∈qs, q∈primesBetween 48611 hi := fun q h => (Finset.mem_sort _).mp h
  have hlarge : ∀ q∈qs, 48611<q := fun q h => (mem_Ioc.mp (mem_filter.mp (hmem q h)).1).1
  have hprime : ∀ q∈qs, q.Prime := fun q h => (mem_filter.mp (hmem q h)).2
  have hsorted := sorted_primesBetween 48611 hi
  have hdmem (side : Bool) (d : ℕ) (hd : d∈slice D b (if side then w else v)) : d∈D := by
    simp only [slice,mem_filter,mem_erase] at hd
    exact hd.1.2
  have hall : ∀ (side : Bool) d, d∈slice D b (if side then w else v) → ∀ p∈(red 3 (half d)).primeFactors,
      ∃ i < (primeSchedule qs).length+1, coordPrime qs i=p := by
    intro side d hd p hp
    obtain ⟨hpP,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    have hc := hcop side d hd
    have hp5 : 5≤p := by
      have h2 := hpP.two_le
      by_contra! hh
      have hp_cases : p=2 ∨ p=3 ∨ p=4 := by omega
      rcases hp_cases with h | h | h
      · exact hc.1 (h ▸ hpd)
      · exact hc.2 (h ▸ hpd)
      · rw [h] at hpP
        norm_num at hpP
    apply coordPrime_contains qs hpP hp5
    intro hlarge'
    apply (Finset.mem_sort _).mpr
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by omega,?_⟩,hpP⟩
    have hd' := hdmem side d hd
    have hdiv := hpd.trans ((red_dvd 3 _).trans (half_dvd d))
    have hpd' := Nat.le_of_dvd (by have := hD d hd'; omega) hdiv
    exact hpd'.trans ((Finset.le_sup (f:=id) hd').trans (le_max_right _ _))
  exact average7_arithmetic_bounds_noncover D b v w bres qs hi hhi hsorted hmem
    (coordPrime qs) (coordDelta qs) (coordPrime_zero qs)
    (coordPrime_ge_two qs hprime) (coordDelta_range qs hprime) (coordDelta_zero qs)
    hthree hfour hsix (fun _ h => coordPrime_prime qs hprime h)
    (coordPrime_inj qs hsorted hlarge) (coord_schedule_param qs hprime)
    hgt (fun side d h => residual_squarefree (hsqD d (hdmem side d h))) hall hfree

theorem average7_scheduled_noncover
    (D : Finset ℕ) (b : ℕ → ℤ) (v w : ℤ) (hvw : ¬ v ≡ w [ZMOD 3])
    (bres : Bool → ℕ → ℤ)
    (hternv : (ternaryIndices D b v 7).Nonempty)
    (hternw : (ternaryIndices D b w 7).Nonempty)
    (hD : ∀ d∈D, 1<d)
    (hsqD : ∀ d∈D, Squarefree d)
    (hgt : ∀ (side : Bool) d, d ∈ slice D b (if side then w else v) → 1 < red 3 (half d))
    (hcop : ∀ (side : Bool) d, d ∈ slice D b (if side then w else v) →
      ¬ 2∣red 3 (half d) ∧ ¬ 3∣red 3 (half d))
    (hfree : ∀ (side : Bool) m, ¬ 7∣m → (residualIndices D b (if side then w else v) m).card ≤ 1) :
    ¬ (∀ side : Bool, CoversFam (slice D b (if side then w else v)) (fun d => red 3 (half d)) (bres side)) := by
  have hthree (side : Bool) : (residualIndices D b (if side then w else v) 7).card ≤ 3 := by
    have h := singleton_three_each D b v w 7 hvw hternv hternw
    cases side
    · exact h.1
    · exact h.2
  exact average7_scheduled_bounds_noncover D b v w bres hthree
    (fun side m => residual_count_le_four D b (if side then w else v) m)
    (fun m => residual_two_slices_le_six D b v w m hvw) hD hsqD hgt hcop hfree

end NDCSGeneral
