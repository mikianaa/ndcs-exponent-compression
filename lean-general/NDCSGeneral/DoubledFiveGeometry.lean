import NDCSGeneral.DoubledFiveDispatch
import NDCSGeneral.Weak35Centre7
namespace NDCSGeneral
open NDCS Finset

theorem half_sources_two (D : Finset ℕ) (m : ℕ) :
    ((D.erase 2).filter (fun d=>half d=m))⊆({m,2*m}:Finset ℕ) := by
  intro d hd
  have hh := (mem_filter.mp hd).2
  have hf := half_form d
  rw [hh] at hf
  rw [mem_insert,mem_singleton]
  split_ifs at hf <;> omega

theorem doubled_five_multiplicity
    (D : Finset ℕ) (a : ℕ → ℤ)
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d) (hW : WeakLocal D a)
    (h2 : 2∈D) (h10 : 10∈D) (m : ℕ) :
    ((D.erase 2).filter (fun d=>half d=m)).card ≤ (if 5∣m then 2 else 1) := by
  classical
  by_cases hm : 5∣m
  · rw [if_pos hm]
    exact (card_le_card (half_sources_two D m)).trans ((card_insert_le _ _).trans (by simp))
  · rw [if_neg hm]
    have hsub : ((D.erase 2).filter (fun d=>half d=m))⊆({m}:Finset ℕ) := by
      intro d hd
      obtain ⟨hd,he⟩ := mem_filter.mp hd
      have h4 : ∀ d∈D,¬4∣d := fun d hd=>not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
      have hno : ¬2∣d := by
        intro heven
        exact hm (he ▸ weak_even_contains_five hgt hW h2 h4 h10 hd heven)
      exact mem_singleton.mpr (by simpa [half,hno] using he)
    exact (card_le_card hsub).trans (by simp)

theorem bare_rectangle_disjoint {D : Finset ℕ} {a b : ℕ → ℤ}
    (hgt : ∀ d∈D,1<d) (hW : WeakLocal D a) (hb : ParityKeys D a b)
    {d e p q s t : ℕ} (hd : d∈D.erase 2) (he : e∈D.erase 2)
    (hp : p.Prime) (hq : q.Prime) (hp7 : 7≤p) (hq7 : 7≤q) (hpq : p≠q)
    (hs : s∣15) (ht : t∣15) (hspos : 0<s) (htpos : 0<t)
    (hds : half d=s*p) (het : half e=t*q) (hg : 1<Nat.gcd s t) :
    ¬ b d≡b e [ZMOD (Nat.gcd s t:ℤ)] := by
  have hcp : Nat.Coprime p t := (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h=>by
    have hh := h.trans ht
    rw [show (15:ℕ)=3*5 by decide] at hh
    rcases hp.dvd_mul.mp hh with h|h
    · have := Nat.le_of_dvd (by decide : 0<3) h; omega
    · have := Nat.le_of_dvd (by decide : 0<5) h; omega)
  have hcq : Nat.Coprime q s := (Nat.Prime.coprime_iff_not_dvd hq).2 (fun h=>by
    have hh := h.trans hs
    rw [show (15:ℕ)=3*5 by decide] at hh
    rcases hq.dvd_mul.mp hh with h|h
    · have := Nat.le_of_dvd (by decide : 0<3) h; omega
    · have := Nat.le_of_dvd (by decide : 0<5) h; omega)
  have hpq' : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hgcd : Nat.gcd (s*p) (t*q)=Nat.gcd s t := by
    rw [(hcq.mul_right hpq'.symm).gcd_mul_right_cancel_right t,Nat.gcd_comm (s*p) t,
      hcp.gcd_mul_right_cancel_right s,Nat.gcd_comm]
  have hhalf : Nat.gcd (half d) (half e)=Nat.gcd s t := by rw [hds,het,hgcd]
  have hdiv : Nat.gcd (half d) (half e)∣15 := by rw [hhalf]; exact (Nat.gcd_dvd_left _ _).trans hs
  have hne : d≠e := by
    intro h
    subst e
    have hdp : p∣t*q := by rw [←het,hds]; exact dvd_mul_left _ _
    rcases hp.dvd_mul.mp hdp with h|h
    · exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcp h
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hshort : rankAboveFive (half d)≤3 := by
    rw [hds]
    unfold rankAboveFive
    have hsub : s.primeFactors⊆({3,5}:Finset ℕ) := by
      have h := Nat.primeFactors_mono hs (by decide : (15:ℕ)≠0)
      have heq : (15:ℕ).primeFactors=({3,5}:Finset ℕ) := by
        rw [show (15:ℕ)=3*5 by decide,Nat.primeFactors_mul (by decide : (3:ℕ)≠0) (by decide : (5:ℕ)≠0),Nat.prime_three.primeFactors,Nat.prime_five.primeFactors]
        rfl
      rwa [heq] at h
    rw [Nat.primeFactors_mul (by omega : s≠0) hp.ne_zero,hp.primeFactors]
    exact (card_le_card (filter_subset _ _)).trans ((card_union_le _ _).trans
      (by have hh := card_le_card hsub; simp at hh ⊢; omega))
  intro hmod
  obtain ⟨x,hx⟩ := (classes_meet_iff (b d) (b e) (half d) (half e)).2 (by rw [hhalf]; exact hmod)
  exact odd_projected_separated hgt hW hb hd he hne (by rw [hhalf]; exact hg) hdiv
    ((min_le_left _ _).trans hshort) x hx

end NDCSGeneral
