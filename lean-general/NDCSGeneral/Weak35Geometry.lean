/- Geometry of the doubly restricted 3/5 slice under the weak local
   condition. This does not rely on full ND. -/
import NDCSGeneral.Centre7Arithmetic

namespace NDCSGeneral
open NDCS Finset

def proj35R (d : ℕ) : ℕ := red 5 (red 3 (half d))

theorem proj35R_dvd (d : ℕ) : proj35R d∣d :=
  (red_dvd 5 _).trans ((red_dvd 3 _).trans (half_dvd d))

theorem red_prime_not_dvd {n p : ℕ} (hp : p.Prime) (hs : Squarefree n) :
    ¬ p∣red p n := by
  by_cases h : p∣n
  · obtain ⟨k,hk⟩ := h
    have hr : red p n=k := by simp [red,hk,Nat.mul_div_cancel_left k hp.pos]
    intro h
    rw [hr] at h
    obtain ⟨j,hj⟩ := h
    exact not_sq_dvd_of_squarefree hp hs ⟨j,by rw [hk,hj]; ring⟩
  · simpa [red,h] using h

theorem red_other_prime_dvd_iff {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p≠q) :
    q∣red p n ↔ q∣n := by
  constructor
  · intro h
    exact h.trans (red_dvd p n)
  · intro h
    by_cases hn : p∣n
    · obtain ⟨k,hk⟩ := hn
      have hr : red p n=k := by simp [red,hk,Nat.mul_div_cancel_left k hp.pos]
      rw [hr]
      rw [hk] at h
      rcases hq.dvd_mul.mp h with h | h
      · exact (hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm).elim
      · exact h
    · simpa [red,hn] using h

theorem proj35R_shape {d : ℕ} (hs : Squarefree d) :
    ¬2∣half d → ¬2∣proj35R d ∧ ¬3∣proj35R d ∧ ¬5∣proj35R d := by
  intro h2
  have hh := hs.squarefree_of_dvd (half_dvd d)
  have hh' := hh.squarefree_of_dvd (red_dvd 3 (half d))
  exact ⟨fun h => h2 (h.trans ((red_dvd 5 _).trans (red_dvd 3 _))),
    fun h => (red_prime_not_dvd Nat.prime_three hh) (h.trans (red_dvd 5 _)),
    red_prime_not_dvd Nat.prime_five hh'⟩

theorem half_proj35R_form (d : ℕ) :
    half d = (if 3∣half d then 3 else 1)*(if 5∣half d then 5 else 1)*proj35R d := by
  have h5 : 5∣red 3 (half d) ↔ 5∣half d :=
    red_other_prime_dvd_iff Nat.prime_three Nat.prime_five (by decide)
  have h1 : half d=(if 3∣half d then 3 else 1)*red 3 (half d) := by
    unfold red
    split_ifs with h
    · exact (Nat.mul_div_cancel' h).symm
    · simp
  have h2 : red 3 (half d)=(if 5∣red 3 (half d) then 5 else 1)*proj35R d := by
    unfold proj35R
    -- use the same natural quotient identity for the outer removal
    change red 3 (half d) = (if 5∣red 3 (half d) then 5 else 1)*
      (if 5∣red 3 (half d) then red 3 (half d)/5 else red 3 (half d))
    split_ifs with h
    · exact (Nat.mul_div_cancel' h).symm
    · simp
  simp only [h5] at h2
  calc half d = (if 3∣half d then 3 else 1)*red 3 (half d) := h1
    _ = _ := by rw [h2,mul_assoc]

theorem weak_even_contains_five {D : Finset ℕ} {a : ℕ → ℤ}
    (hgt : ∀ d∈D, 1<d) (hW : WeakLocal D a) (h2 : 2∈D)
    (h4 : ∀ d∈D, ¬4∣d) (h10 : 10∈D)
    {d : ℕ} (hd : d∈D.erase 2) (he : 2∣d) : 5∣half d := by
  by_cases h : d=10
  · subst d; decide
  have h10E : 10∈D.erase 2 := mem_erase.mpr ⟨by decide,h10⟩
  have hr : rankAboveFive (half 10)=0 := by
    rw [show half 10=5 by decide]
    unfold rankAboveFive
    rw [Nat.prime_five.primeFactors]
    norm_num [Finset.filter_singleton]
  have hg := short_even_sources_gcd_half hgt hW h2 h4 h10E hd (Ne.symm h) (by decide) he
    (by rw [hr]; simp)
  rw [show half 10=5 by decide] at hg
  rcases Nat.coprime_or_dvd_of_prime Nat.prime_five (half d) with h | h
  · rw [Nat.Coprime] at h; omega
  · exact h

theorem weak35_no_five_without_three {D : Finset ℕ} {a b : ℕ → ℤ}
    (hgt : ∀ d∈D, 1<d) (hW : WeakLocal D a)
    (hb : ∀ d∈D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    {d e : ℕ} (hd : d∈D.erase 2) (he : e∈D.erase 2) (hd15 : half d=15)
    (he5 : 5∣half e) (he3 : ¬3∣half e) (hmatch : b d ≡ b e [ZMOD 5]) : False := by
  have hne : d≠e := fun h => he3 (h ▸ hd15 ▸ (by decide : 3∣15))
  have hcop : Nat.Coprime 3 (half e) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 he3
  have hg : Nat.gcd (half d) (half e)=5 := by
    rw [hd15,show (15:ℕ)=3*5 by decide,Nat.Coprime.gcd_mul_left_cancel 5 hcop,Nat.gcd_eq_left he5]
  have hr : rankAboveFive (half d)=0 := by
    rw [hd15]
    unfold rankAboveFive
    rw [show (15:ℕ)=3*5 by decide,Nat.primeFactors_mul (by decide : (3:ℕ)≠0) (by decide : (5:ℕ)≠0),
      Nat.prime_three.primeFactors,Nat.prime_five.primeFactors]
    decide
  obtain ⟨t,ht⟩ := (classes_meet_iff (b d) (b e) (half d) (half e)).2 (by rw [hg]; exact_mod_cast hmatch)
  exact odd_projected_separated hgt hW hb hd he hne (by rw [hg]; decide) (by rw [hg]; decide)
    (by rw [hr]; simp) t ht

/-- Exact 3/5 fibre geometry. Each surviving word fixes the designated
    original 3/5 digits when it has the corresponding prime. -/
theorem weak35_fibre_geometry (D : Finset ℕ) (b : ℕ → ℤ) (w u : ℤ)
    (hpar : CoversFam (D.erase 2) half b) :
    ∃ I : Finset ℕ, ∃ c : ℕ → ℤ, I⊆D.erase 2 ∧ CoversFam I proj35R c ∧
      (∀ d∈I, 3∣half d → b d ≡ w [ZMOD 3]) ∧
      (∀ d∈I, 5∣half d → b d ≡ u [ZMOD 5]) ∧
      (∀ d∈D.erase 2, (3∣half d → b d ≡ w [ZMOD 3]) →
        (5∣half d → b d ≡ u [ZMOD 5]) → d∈I) := by
  classical
  obtain ⟨b',_,hb',hc'⟩ := fibre_geometry (D.erase 2) half b hpar 3 Nat.prime_three w
  let J := (D.erase 2).filter (fun d => ¬3∣half d ∨ b d ≡ w [ZMOD 3])
  let t₀ : ℤ := 2*(u-w)
  obtain ⟨c,_,hc,hcov⟩ := fibre_geometry J (fun d => red 3 (half d)) b' hc' 5 Nat.prime_five t₀
  let I := J.filter (fun d => ¬5∣red 3 (half d) ∨ b' d ≡ t₀ [ZMOD 5])
  refine ⟨I,c,(filter_subset _ _).trans (filter_subset _ _),hcov,?_ ,?_,?_⟩
  · intro d hd h3
    have hdJ := (mem_filter.mp hd).1
    exact (mem_filter.mp hdJ).2.resolve_left (not_not.mpr h3)
  · intro d hd h5
    have hdJ := (mem_filter.mp hd).1
    let x := w+3*(t₀+5*c d)
    have hx : InClass (b d) (half d) x :=
      (hb' d hdJ _).mp ((hc d hd _).mp (by unfold InClass; exact Int.ModEq.refl _))
    have hx5 : x ≡ u [ZMOD 5] := by unfold Int.ModEq x t₀; omega
    exact (Int.ModEq.of_dvd (by exact_mod_cast h5) hx).symm.trans hx5

  · intro d hd h3 h5
    have hdJ : d∈J := by
      apply mem_filter.mpr
      refine ⟨hd,?_⟩
      by_cases h : 3∣half d
      · exact Or.inr (h3 h)
      · exact Or.inl h
    apply mem_filter.mpr
    refine ⟨hdJ,?_⟩
    by_cases h : 5∣red 3 (half d)
    · right
      have hx : InClass (b d) (half d) (w+3*b' d) :=
        (hb' d hdJ _).mp (by unfold InClass; exact Int.ModEq.refl _)
      have hx5 := (Int.ModEq.of_dvd (by exact_mod_cast (h.trans (red_dvd 3 _))) hx).trans
        (h5 (h.trans (red_dvd 3 _)))
      unfold Int.ModEq at hx5 ⊢
      dsimp [t₀]
      omega
    · exact Or.inl h

end NDCSGeneral
