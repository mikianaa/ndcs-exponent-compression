/- Distinct surviving bare 5q types require distinct core residues. -/
import NDCSGeneral.BareCoreArithmetic
import NDCSGeneral.LargeCentreRouting
namespace NDCSGeneral
open NDCS Finset

theorem half_dvd_three_red (d : ℕ) : half d∣3*red 3 (half d) := by
  unfold red
  split_ifs with h
  · rw [Nat.mul_div_cancel' h]
  · exact dvd_mul_left _ _

theorem bare5_geometry (D : Finset ℕ) (a b br : ℕ → ℤ) (v : ℤ)
    (hgt : ∀ d∈D, 1<d) (hW : WeakLocal D a)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (hbr : ∀ d∈slice D b v, ∀ t : ℤ, InClass (br d) (red 3 (half d)) t ↔ InClass (b d) (half d) (v+3*t))
    {d e p q : ℕ} (hd : d∈slice D b v) (he : e∈slice D b v)
    (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hdm : red 3 (half d)=5*p) (hem : red 3 (half e)=5*q) :
    ¬ br d≡br e [ZMOD 5] := by
  intro hmod
  have hdE := (mem_filter.mp hd).1
  have heE := (mem_filter.mp he).1
  have hne : d≠e := by
    intro h
    subst e
    omega
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hg : Nat.gcd (5*p) (5*q)=5 := by
    rw [Nat.gcd_mul_left,hcop.gcd_eq_one,mul_one]
  have h5d : 5∣half d := (show 5∣red 3 (half d) by rw [hdm]; exact dvd_mul_right _ _).trans (red_dvd 3 _)
  have h5e : 5∣half e := (show 5∣red 3 (half e) by rw [hem]; exact dvd_mul_right _ _).trans (red_dvd 3 _)
  have hg5 : 5∣Nat.gcd (half d) (half e) := Nat.dvd_gcd h5d h5e
  have hg15 : Nat.gcd (half d) (half e)∣15 := by
    have h := Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (half_dvd_three_red d)) ((Nat.gcd_dvd_right _ _).trans (half_dvd_three_red e))
    rw [hdm,hem,Nat.gcd_mul_left,hg] at h
    exact h
  have hgpos : 1<Nat.gcd (half d) (half e) := by
    have hg0 : 0<Nat.gcd (half d) (half e) := by
      by_contra! hh
      have hz : Nat.gcd (half d) (half e)=0 := by omega
      rw [hz] at hg15
      norm_num at hg15
    have h := Nat.le_of_dvd hg0 hg5
    omega
  have hr : rankAboveFive (half d)≤3 := by
    have hsub : (half d).primeFactors⊆(3*(5*p)).primeFactors := by
      apply Nat.primeFactors_mono (by rw [← hdm]; exact half_dvd_three_red d)
      have := hp.pos; positivity
    unfold rankAboveFive
    apply (card_le_card (filter_subset _ _)).trans
    apply (card_le_card hsub).trans
    rw [Nat.primeFactors_mul (by decide : (3:ℕ)≠0) (by have := hp.pos; positivity : 5*p≠0),
      Nat.primeFactors_mul (by decide : (5:ℕ)≠0) hp.ne_zero,Nat.prime_three.primeFactors,Nat.prime_five.primeFactors,hp.primeFactors]
    exact (card_union_le _ _).trans (by have h := card_union_le ({5}:Finset ℕ) {p}; simp at h ⊢; omega)
  obtain ⟨t,ht⟩ := (classes_meet_iff (br d) (br e) (red 3 (half d)) (red 3 (half e))).2
    (by rw [hdm,hem,hg]; exact hmod)
  exact odd_projected_separated hgt hW hb hdE heE hne hgpos hg15
    ((min_le_left _ _).trans hr) (v+3*t) ⟨(hbr d hd t).1 ht.1,(hbr e he t).1 ht.2⟩

end NDCSGeneral
