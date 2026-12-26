import NDCSGeneral.MixedGeometry
namespace NDCSGeneral
open NDCS Finset

/-- Outside primes of the C-list's bare pairs with 7, excluding 5. -/
noncomputable def bareSeven (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) : Finset ℕ :=
  open Classical in
  ((slice D b v).filter fun d=>InC D b v d ∧ 7∣red 3 (half d) ∧
    (red 7 (red 3 (half d))).Prime ∧ 7<red 7 (red 3 (half d))).image
    (fun d=>red 7 (red 3 (half d)))

theorem bareSeven_mem {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ} {q : ℕ}
    (hq : q∈bareSeven D b v) :
    q.Prime ∧ 7<q ∧ ∃ d∈slice D b v,InC D b v d ∧ red 3 (half d)=7*q := by
  classical
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
  obtain ⟨hd,hC,h7,hp,hgt⟩ := mem_filter.mp hd
  refine ⟨hp,hgt,d,hd,hC,?_⟩
  change red 3 (half d)=7*(if 7∣red 3 (half d) then red 3 (half d)/7 else red 3 (half d))
  rw [if_pos h7,Nat.mul_div_cancel' h7]

theorem mixed_seven_exception_contains_pair_primes
    {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ} {isA : Bool}
    (hcross : MixedCross D b v isA)
    {e : ℕ} (he : e∈slice D b v)
    (hK : if isA then InB D b v e else InA D e)
    (h7 : ¬7∣red 3 (half e)) :
    ∀ q∈bareSeven D b v,q∣red 3 (half e) := by
  intro q hq
  obtain ⟨hp,hq7,d,hd,hC,hm⟩ := bareSeven_mem hq
  have hshort : (red 3 (half d)).primeFactors.card≤3 := by
    rw [hm,Nat.primeFactors_mul (by decide : (7:ℕ)≠0) hp.ne_zero,Nat.prime_seven.primeFactors,hp.primeFactors]
    exact (card_union_le _ _).trans (by simp)
  have hg := hcross d hd hC hshort e he hK
  rw [hm] at hg
  by_contra hn
  have hc7 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).2 h7
  have hcq := (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  have hc : Nat.Coprime (7*q) (red 3 (half e)) := Nat.Coprime.mul_left hc7 hcq
  rw [Nat.Coprime] at hc
  omega

/-- In the many-pair case, any chosen four distinct outside primes divide
    the residual modulus of every exceptional K-support. -/
theorem mixed_seven_four_pair_primes
    {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ} {isA : Bool}
    (hcross : MixedCross D b v isA) (hcard : 4≤(bareSeven D b v).card) :
    ∃ Q : Finset ℕ, Q⊆bareSeven D b v ∧ Q.card=4 ∧
      (∀ q∈Q,q.Prime ∧ 7<q) ∧
      ∀ e∈slice D b v,(if isA then InB D b v e else InA D e) →
        ¬7∣red 3 (half e) → ∀ q∈Q,q∣red 3 (half e) := by
  obtain ⟨Q,hQ,hQc⟩ := exists_subset_card_eq hcard
  refine ⟨Q,hQ,hQc,?_,?_⟩
  · intro q hq
    have h := bareSeven_mem (hQ hq)
    exact ⟨h.1,h.2.1⟩
  · intro e he hK h7 q hq
    exact mixed_seven_exception_contains_pair_primes hcross he hK h7 q (hQ hq)

end NDCSGeneral
