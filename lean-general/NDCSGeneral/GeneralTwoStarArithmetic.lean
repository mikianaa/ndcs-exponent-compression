/- All five two-star core size choices with actual arithmetic schedules. -/
import NDCSGeneral.GeneralTwoStarNumeric
import NDCSGeneral.TwoStarCounts

namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid
set_option maxHeartbeats 200000

theorem general_two_star_scheduled_noncover {ι : Type*}
    (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (p r : ℕ)
    (hp : p.Prime) (hr : r.Prime) (h5 : 5≤p) (hlt : p<r)
    (hgt : ∀ l∈I, 1<n l) (hsq : ∀ l∈I, Squarefree (n l))
    (hcop : ∀ l∈I, ¬2∣n l ∧ ¬3∣n l)
    (hsing₁ : (I.filter (fun l => n l=p)).card≤2)
    (hsing₂ : (I.filter (fun l => n l=r)).card≤2)
    (hpair : (I.filter (fun l => n l=p*r)).card≤4)
    (hcount : ∀ z, (I.filter (fun l => n l=z)).card≤
      typeWeight 2 2 4 (decide (p∣z),decide (r∣z))) :
    ¬ CoversFam I n b := by
  classical
  obtain ⟨r₁,r₂,hsizes,hr₁,hr₂,hrc₁,hrc₂⟩ := twoStarSizes_available p r hp hr h5 hlt
  let hi := max 48611 (I.sup n)
  let qs := (primesBetween 48611 hi).sort (· ≤ ·)
  have hhi : 48611≤hi := le_max_left _ _
  have hmem : ∀ q∈qs, q∈primesBetween 48611 hi := fun q h => (Finset.mem_sort _).mp h
  have hlarge : ∀ q∈qs, 48611<q := fun q h => (mem_Ioc.mp (mem_filter.mp (hmem q h)).1).1
  have hprime : ∀ q∈qs, q.Prime := fun q h => (mem_filter.mp (hmem q h)).2
  have hsorted := sorted_primesBetween 48611 hi
  have hall : ∀ d∈I, ∀ q∈(n d).primeFactors, ∃ i<(ordinarySchedule p r qs).length+2, coordPrimeG p r qs i=q := by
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
    apply coordPrimeG_contains p r qs hqP hq5
    intro hlarge'
    apply (Finset.mem_sort _).mpr
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by omega,?_⟩,hqP⟩
    have hqd' := Nat.le_of_dvd (by have := hgt d hd; omega) hqd
    exact hqd'.trans ((Finset.le_sup (f:=n) hd).trans (le_max_right _ _))
  have hden : ∀ s∈ordinarySchedule p r qs, 2≤s.2 := by
    intro s hs
    have hh := fullSchedule_half qs (fun q h => (hprime q h).two_le) s (List.mem_filter.mp hs).1
    omega
  have hnum := generalTwoStar_numerical p r r₁ r₂ hsizes hi hhi qs hsorted hmem
  exact two_core_arithmetic_noncover I n b r₁ r₂ p r 2 2 4 4 hr₁ hr₂ (by omega) (by omega) (by omega)
    (coordPrimeG p r qs) (coordDeltaG p r qs) (ordinarySchedule p r qs)
    (coordPrimeG_zero p r qs) (coordPrimeG_one p r qs)
    (coordPrimeG_ge_two p r hp hr qs hprime) (coordDeltaG_range p r hp hr qs hprime)
    (coordDeltaG_zero p r qs) (coordDeltaG_one p r qs)
    (fun _ h => coordPrimeG_prime p r hp hr qs hprime h)
    (coordPrimeG_inj p r (by omega) qs hsorted hlarge)
    (coordG_param p r hp hr qs hprime) hden hgt hsq hall
    (hsing₁.trans (by omega)) (hsing₂.trans (by omega)) hpair hcount hnum

/-- A and B/C centred at different primes (both >=5); every C word meets
    both centres. Hence the symmetric two-star numerical bound applies. -/
theorem general_two_stars_weak_case_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ) (p r : ℕ)
    (hp : p.Prime) (hr : r.Prime) (h5p : 5≤p) (h5r : 5≤r) (hne : p≠r)
    (hgt : ∀ d∈D, 1<d) (hsq : ∀ d∈D, Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (havail : ∀ d∈D.erase 2, half d=3 → ¬b d≡v [ZMOD 3])
    (hA : ∃ d∈slice D b v, InA D d ∧ red 3 (half d)=r)
    (hB : ∃ d∈slice D b v, InB D b v d ∧ red 3 (half d)=p) :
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
  have hne1 := slice_one_lt D b v h4 hgt havail
  have hcop := slice_coprime_six D b v h4 h9 hgt
  have hdmem (d : ℕ) (hd : d∈slice D b v) : d∈D.erase 2 := by
    simp only [slice,mem_filter] at hd
    exact hd.1
  obtain ⟨e,he,heA,her⟩ := hA
  obtain ⟨f,hf,hfB,hfp⟩ := hB
  obtain ⟨hSA,hSBC⟩ := weak_slice_support_geometry hgt hW h2 h4 hb v hne1
  have hAc : {r} ∈ ((slice D b v).filter (InA D)).image (fun d => (red 3 (half d)).primeFactors) :=
    mem_image.mpr ⟨e,mem_filter.mpr ⟨he,heA⟩,by rw [her,hr.primeFactors]⟩
  have hBCc : {p} ∈ ((slice D b v).filter (fun d => InB D b v d ∨ InC D b v d)).image
      (fun d => (red 3 (half d)).primeFactors) :=
    mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,Or.inl hfB⟩,by rw [hfp,hp.primeFactors]⟩
  have hthroughA : ∀ d∈slice D b v, InA D d → r∣red 3 (half d) := by
    intro d hd ha
    exact (Nat.mem_primeFactors.mp (singleton_star hSA hAc (mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,ha⟩,rfl⟩))).2.1
  have hthroughBC : ∀ d∈slice D b v, (InB D b v d ∨ InC D b v d) → p∣red 3 (half d) := by
    intro d hd ha
    exact (Nat.mem_primeFactors.mp (singleton_star hSBC hBCc (mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,ha⟩,rfl⟩))).2.1
  have hehalf : half e=r := by simpa [red,heA.1] using her
  have hshort : rankAboveFive (half e)≤3 := by
    rw [hehalf]
    unfold rankAboveFive
    rw [hr.primeFactors]
    exact (Finset.card_le_card (filter_subset _ _)).trans (by simp)
  have hthroughC : ∀ d∈slice D b v, InC D b v d → p∣red 3 (half d) ∧ r∣red 3 (half d) := by
    intro d hd hdC
    refine ⟨hthroughBC d hd (Or.inr hdC),?_⟩
    have hg := weak_cross_doubled hgt hW h2 h4 (hdmem d hd) (hdmem e he)
      hdC.2.1 heA.2.1 hdC.1 heA.1 ((min_le_right _ _).trans hshort)
    rw [her,Nat.gcd_comm] at hg
    rcases Nat.coprime_or_dvd_of_prime hr (red 3 (half d)) with h | h
    · rw [Nat.Coprime] at h; omega
    · exact h
  have hcount := two_stars_count D b v p r hthroughA (fun d hd h => hthroughBC d hd (Or.inl h)) hthroughC
  have hpr : ¬p∣r := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
  have hrp : ¬r∣p := fun h => hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
  have hsp : (residualIndices D b v p).card≤2 := by simpa [typeWeight,hrp] using hcount p
  have hsr : (residualIndices D b v r).card≤2 := by simpa [typeWeight,hpr] using hcount r
  have hsq' : ∀ d∈slice D b v, Squarefree (red 3 (half d)) := fun d hd =>
    residual_squarefree (hsq d (mem_erase.mp (hdmem d hd)).2)
  rcases lt_or_gt_of_ne hne with hlt | hgt'
  · exact general_two_star_scheduled_noncover (slice D b v) (fun d => red 3 (half d)) br p r hp hr h5p hlt
      hne1 hsq' hcop hsp hsr (residual_count_le_four D b v (p*r)) hcount hcov'
  · have hcount' (m : ℕ) : (residualIndices D b v m).card≤typeWeight 2 2 4 (decide (r∣m),decide (p∣m)) := by
      have h := hcount m
      by_cases h₁ : p∣m <;> by_cases h₂ : r∣m <;> simpa [typeWeight,h₁,h₂] using h
    exact general_two_star_scheduled_noncover (slice D b v) (fun d => red 3 (half d)) br r p hr hp h5r hgt'
      hne1 hsq' hcop hsr hsp (residual_count_le_four D b v (r*p)) hcount' hcov'

end NDCSGeneral
