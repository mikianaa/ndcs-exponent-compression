/- The new single-core numerical certificates transported to actual
   arithmetic covers, with no explicitly supplied prime schedule. -/
import NDCSGeneral.Centre7Numerical
import NDCSGeneral.SingleCoreArithmetic
import NDCSGeneral.Double3Centre7

namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 200000
attribute [local irreducible] stages

theorem centre7_scheduled_noncover {ι : Type*}
    (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (r : ℕ) (hr : r=5 ∨ r=6)
    (hgt : ∀ l∈I, 1<n l) (hsq : ∀ l∈I, Squarefree (n l))
    (hcop : ∀ l∈I, ¬2∣n l ∧ ¬3∣n l)
    (hsing : (I.filter (fun l => n l=7)).card≤7-r)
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
  have hall : ∀ d∈I, ∀ p∈(n d).primeFactors, ∃ i<(primeSchedule qs).length+1, coordPrime qs i=p := by
    intro d hd p hp
    obtain ⟨hpP,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    have hc := hcop d hd
    have hp5 : 5≤p := by
      have h2 := hpP.two_le
      by_contra! hh
      have hp_cases : p=2 ∨ p=3 ∨ p=4 := by omega
      rcases hp_cases with h | h | h
      · exact hc.1 (h ▸ hpd)
      · exact hc.2 (h ▸ hpd)
      · rw [h] at hpP; norm_num at hpP
    apply coordPrime_contains qs hpP hp5
    intro hlarge'
    apply (Finset.mem_sort _).mpr
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by omega,?_⟩,hpP⟩
    have hpd' := Nat.le_of_dvd (by have := hgt d hd; omega) hpd
    exact hpd'.trans ((Finset.le_sup (f:=n) hd).trans (le_max_right _ _))
  have hden : ∀ s∈primeSchedule qs, 2≤s.2 := by
    intro s hs
    unfold primeSchedule at hs
    rcases List.mem_append.mp hs with h | h
    · exact denominators s h
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact (hprime q hq).two_le
  have hL : 48≤(primeSchedule qs).length+1 := by
    have hp : stages.length=4997 := by decide +kernel
    simp [primeSchedule,hp]; omega
  have hnum : exactRun (singleCoreRows r 5) ((primeSchedule qs).length+1)
      (primeSchedule qs) delta0/(r:ℝ)<1 := by
    rcases hr with h | h
    · rw [h]
      exact centre7_five_numerical _ hi hL hhi qs hsorted hmem
    · rw [h]
      exact centre7_six_numerical _ hi hL hhi qs hsorted hmem
  exact single_core_arithmetic_noncover I n b r 7 4 (by omega) (by omega)
    (coordPrime qs) (coordDelta qs) (primeSchedule qs)
    (coordPrime_zero qs) (coordPrime_ge_two qs hprime) (coordDelta_range qs hprime)
    (coordDelta_zero qs) (fun _ h => coordPrime_prime qs hprime h)
    (coordPrime_inj qs hsorted hlarge) (coord_schedule_param qs hprime)
    hden hgt hsq hall hsing hcount hnum

/-- Distinct available ternary slices containing 7 in B force the even
    source 42 to be present, because only 21 and 42 are ternary sources
    of residual modulus 7. -/
theorem two_ternary_sevens_force_42 (D : Finset ℕ) (b : ℕ → ℤ) (v w : ℤ)
    (hvw : ¬v ≡ w [ZMOD 3])
    (hv : (ternaryIndices D b v 7).Nonempty) (hw : (ternaryIndices D b w 7).Nonempty) :
    42∈D := by
  obtain ⟨d,hd⟩ := hv
  obtain ⟨e,he⟩ := hw
  have hne : d≠e := by
    rintro rfl
    exact (disjoint_left.mp (ternary_indices_disjoint hvw) hd he)
  have hd' := ternary_sources_two hd
  have he' := ternary_sources_two he
  have hD (x : ℕ) (u : ℤ) (hx : x∈ternaryIndices D b u 7) : x∈D := by
    have hs := (mem_filter.mp (mem_filter.mp hx).1).1
    simp only [slice,mem_filter,mem_erase] at hs
    exact hs.1.2
  change d∈({21,42}:Finset ℕ) at hd'
  change e∈({21,42}:Finset ℕ) at he'
  simp only [mem_insert,mem_singleton] at hd' he'
  rcases hd' with hd' | hd' <;> rcases he' with he' | he'
  · exact (hne (hd'.trans he'.symm)).elim
  · rw [← he']; exact hD e w he
  · rw [← hd']; exact hD d v hd
  · rw [← hd']; exact hD d v hd

theorem noA_singleton7_nonternary_one (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ)
    (hA : ∀ d∈slice D b v, red 3 (half d)=7 → ¬ InA D d) :
    ((residualIndices D b v 7).filter (fun d => ¬3∣half d)).card≤1 := by
  apply card_le_one.mpr
  intro d hd e he
  obtain ⟨hdres,hd3⟩ := mem_filter.mp hd
  obtain ⟨heres,he3⟩ := mem_filter.mp he
  obtain ⟨hdsl,hdm⟩ := mem_filter.mp hdres
  obtain ⟨hesl,hem⟩ := mem_filter.mp heres
  have hb (l : ℕ) (hl : l∈slice D b v) (h3 : ¬3∣half l) (hm : red 3 (half l)=7) : InBase D l := by
    rcases slice_lists D b v l hl with h | h | h | h
    · exact h
    · exact (hA l hl hm h).elim
    · exact (h3 h.1).elim
    · exact (h3 h.1).elim
  by_contra hne
  exact weak_list_injective D b v (fun _ _ _ _ hn hh => half_two_copies hn hh)
    d hdsl e hesl hne (Or.inl ⟨hb d hdsl hd3 hdm,hb e hesl he3 hem⟩) (hdm.trans hem.symm)

/-- No singleton 7 in A, but singleton 7 in B/C in both available slices:
    five core digits survive in a chosen slice and all extras contain 7.
    The sharper G(5,4) certificate rules it out. -/
theorem same7_noA_singleton_weak_case_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v w : ℤ)
    (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (hvw : ¬v ≡ w [ZMOD 3])
    (havail : ∀ d∈D.erase 2, half d=3 → ¬ b d ≡ v [ZMOD 3])
    (hA : ∀ d∈slice D b v, red 3 (half d)=7 → ¬InA D d)
    (hv : ∃ d∈slice D b v, (InB D b v d ∨ InC D b v d) ∧ red 3 (half d)=7)
    (hw : ∃ d∈slice D b w, (InB D b w d ∨ InC D b w d) ∧ red 3 (half d)=7) :
    ¬ Covers D a := by
  classical
  intro hcov
  have h4 : ∀ d∈D, ¬4∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  have h9 : ∀ d∈D, ¬9∣d := fun d hd => not_sq_dvd_of_squarefree Nat.prime_three (hsq d hd)
  have hpar : CoversFam (D.erase 2) half b := by
    intro t
    obtain ⟨d,hd,hx⟩ := hcov (a 2+1+2*t)
    have hne : d≠2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := (Int.modEq_iff_dvd).1 hx
      omega
    exact ⟨d,mem_erase.mpr ⟨hne,hd⟩,(hb d (mem_erase.mpr ⟨hne,hd⟩) t).2 hx⟩
  obtain ⟨br,_,_,hc⟩ := fibre_geometry (D.erase 2) half b hpar 3 Nat.prime_three v
  have hcov' : CoversFam (slice D b v) (fun d => red 3 (half d)) br := by simpa [slice] using hc
  have ht (u : ℤ) (h : ∃ d∈slice D b u, (InB D b u d ∨ InC D b u d) ∧ red 3 (half d)=7) :
      (ternaryIndices D b u 7).Nonempty := by
    obtain ⟨d,hd,he,hm⟩ := h
    refine ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hm⟩,?_⟩⟩
    rcases he with h | h <;> exact h.1
  have htv := ht v hv
  have htw := ht w hw
  have h42 := two_ternary_sevens_force_42 D b v w hvw htv htw
  have h42E : 42∈D.erase 2 := mem_erase.mpr ⟨by decide,h42⟩
  have hne1 := slice_one_lt D b v h4 hgt havail
  have hcop := slice_coprime_six D b v h4 h9 hgt
  have hdmem (d : ℕ) (hd : d∈slice D b v) : d∈D.erase 2 := by
    simp only [slice,mem_filter] at hd
    exact hd.1
  have hthroughA : ∀ d∈slice D b v, InA D d → 7∣red 3 (half d) := by
    intro d hd ha
    have hr : rankAboveFive (half 42)≤3 := by
      have hh : half 42=21 := by decide
      rw [hh]
      unfold rankAboveFive
      rw [show (21:ℕ)=3*7 by decide, Nat.primeFactors_mul (by decide : (3:ℕ)≠0) (by decide : (7:ℕ)≠0), Nat.prime_three.primeFactors,Nat.prime_seven.primeFactors]
      decide
    have hg := weak_cross_doubled hgt hW h2 h4 h42E (hdmem d hd)
      (by decide) ha.2.1 (by decide) ha.1 ((min_le_left _ _).trans hr)
    have hh : red 3 (half 42)=7 := by decide
    rw [hh] at hg
    rcases Nat.coprime_or_dvd_of_prime Nat.prime_seven (red 3 (half d)) with h | h
    · rw [Nat.Coprime] at h; omega
    · exact h
  obtain ⟨hSA,hSBC⟩ := weak_slice_support_geometry hgt hW h2 h4 hb v hne1
  obtain ⟨e,he,heBC,he7⟩ := hv
  have hBCc : {7} ∈ ((slice D b v).filter (fun d => InB D b v d ∨ InC D b v d)).image
      (fun d => (red 3 (half d)).primeFactors) := by
    refine mem_image.mpr ⟨e,mem_filter.mpr ⟨he,heBC⟩,?_⟩
    rw [he7,Nat.prime_seven.primeFactors]
  have hstar : ∀ d∈slice D b v, (InA D d ∨ InB D b v d ∨ InC D b v d) →
      7∈(red 3 (half d)).primeFactors := by
    intro d hd hx
    rcases hx with h | h
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_seven,hthroughA d hd h,by have := hne1 d hd; omega⟩
    · exact singleton_star hSBC hBCc (mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,h⟩,rfl⟩)
  have hfree : ∀ m, ¬7∣m → (residualIndices D b v m).card≤1 := by
    intro m hm
    exact centre_free_count_one D b v m 7 (fun hp => hm (Nat.mem_primeFactors.mp hp).2.1)
      (fun _ _ _ _ hne hh => half_two_copies hne hh) hstar
  have hsing : (residualIndices D b v 7).card≤2 := by
    have hn := noA_singleton7_nonternary_one D b v hA
    have hter := (ternary_indices_single_each D b v w 7 hvw htv htw).1
    have hsum := card_filter_add_card_filter_not (s:=residualIndices D b v 7) (fun d => 3∣half d)
    change ((residualIndices D b v 7).filter (fun d => 3∣half d)).card=1 at hter
    omega
  have hcount (z : ℕ) : (residualIndices D b v z).card ≤ (if 7∣z then 4 else 1) := by
    split_ifs with h
    · exact residual_count_le_four D b v z
    · exact hfree z h
  exact centre7_scheduled_noncover (slice D b v) (fun d => red 3 (half d)) br 5 (Or.inl rfl)
    hne1 (fun d hd => residual_squarefree (hsq d (mem_erase.mp (hdmem d hd)).2))
    hcop hsing hcount hcov'

end NDCSGeneral
