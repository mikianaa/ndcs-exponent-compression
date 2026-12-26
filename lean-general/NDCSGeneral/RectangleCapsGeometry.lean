import NDCSGeneral.RectangleArithmetic
import NDCSGeneral.DoubledFiveGeometry
namespace NDCSGeneral
open NDCS Finset

theorem residue_eq_modEq {p : ℕ} (hp : 0<p) (x y : ℤ)
    (h : residue p hp x=residue p hp y) : x≡y [ZMOD (p:ℤ)] := by
  have h1 := residue_modEq p hp x
  have h2 := residue_modEq p hp y
  rw [h] at h1
  exact h1.symm.trans h2

theorem half_small_rank (d : ℕ) (h : half d=3 ∨ half d=5 ∨ half d=15) :
    rankAboveFive (half d)=0 := by
  rcases h with h|h|h
  · rw [h]; unfold rankAboveFive; rw [Nat.prime_three.primeFactors]; decide
  · rw [h]; unfold rankAboveFive; rw [Nat.prime_five.primeFactors]; decide
  · rw [h]; unfold rankAboveFive
    rw [show (15:ℕ)=3*5 by decide,Nat.primeFactors_mul (by decide : 3≠0) (by decide : 5≠0),Nat.prime_three.primeFactors,Nat.prime_five.primeFactors]; decide

theorem small_core_separated {D : Finset ℕ} {a b : ℕ→ℤ}
    (hgt : ∀ d∈D,1<d) (hW : WeakLocal D a) (hb : ParityKeys D a b)
    {d e : ℕ} (hd : d∈D.erase 2) (he : e∈D.erase 2) (hne : d≠e)
    (hsmall : half d=3 ∨ half d=5 ∨ half d=15)
    (hg : 1<Nat.gcd (half d) (half e)) (hdiv : Nat.gcd (half d) (half e)∣15) :
    ¬ b d≡b e [ZMOD (Nat.gcd (half d) (half e):ℤ)] := by
  intro h
  have hr := half_small_rank d hsmall
  obtain ⟨x,hx⟩ := (classes_meet_iff (b d) (b e) (half d) (half e)).2 h
  exact odd_projected_separated hgt hW hb hd he hne hg hdiv (by rw [hr]; simp) x hx

theorem residue_range_of_survive3 {I : Finset ℕ} {n : ℕ→ℕ} {b : ℕ→ℤ}
    {a₁ : Fin 2→Fin 3} {a₂ : Fin 3→Fin 5} {l : ℕ}
    (hl : l∈surviving2 I n b a₁ a₂) (hd : 3∣n l) :
    residue 3 (by decide) (b l)∈Set.range a₁ :=
  (mem_filter.mp hl).2.1.resolve_left (not_not.mpr hd)

theorem residue_range_of_survive5 {I : Finset ℕ} {n : ℕ→ℕ} {b : ℕ→ℤ}
    {a₁ : Fin 2→Fin 3} {a₂ : Fin 3→Fin 5} {l : ℕ}
    (hl : l∈surviving2 I n b a₁ a₂) (hd : 5∣n l) :
    residue 5 (by decide) (b l)∈Set.range a₂ :=
  (mem_filter.mp hl).2.2.resolve_left (not_not.mpr hd)

theorem bare_mem_iff (J : Finset ℕ) (q : ℕ→ℕ) (P c k : ℕ) :
    k∈prefixBareSet J half q P c ↔ k<P ∧ ∃ l∈J,half l=c*q (k+2) := by
  classical
  simp [prefixBareSet]

/-- Choose one representative for each outside prime in a bare type. -/
theorem bare_choose (J : Finset ℕ) (q : ℕ→ℕ) (P c : ℕ) :
    ∃ f : ℕ→ℕ,∀ k∈prefixBareSet J half q P c,
      f k∈J ∧ half (f k)=c*q (k+2) := by
  classical
  have h (k : ℕ) (hk : k∈prefixBareSet J half q P c) :
      ∃ l, l∈J ∧ half l=c*q (k+2) := (bare_mem_iff J q P c k).mp hk |>.2
  choose! f hf using h
  exact ⟨f,hf⟩

theorem bare_digit3_inj {D : Finset ℕ} {a b : ℕ→ℤ}
    (hgt : ∀ d∈D,1<d) (hW : WeakLocal D a) (hb : ParityKeys D a b)
    (q : ℕ→ℕ) (P : ℕ) (hq : ∀ k<P,(q (k+2)).Prime ∧ 7≤q (k+2))
    (hinj : Set.InjOn (fun k=>q (k+2)) (Set.Iio P))
    (J : Finset ℕ) (hJ : J⊆D.erase 2) (f : ℕ→ℕ)
    (hf : ∀ k∈prefixBareSet J half q P 3,f k∈J ∧ half (f k)=3*q (k+2)) :
    Set.InjOn (fun k=>residue 3 (by decide) (b (f k))) ↑(prefixBareSet J half q P 3) := by
  intro k hk j hj he
  by_contra hn
  have hk' := (bare_mem_iff J q P 3 k).mp hk
  have hj' := (bare_mem_iff J q P 3 j).mp hj
  exact (bare_rectangle_disjoint hgt hW hb (hJ (hf k hk).1) (hJ (hf j hj).1)
    (hq k hk'.1).1 (hq j hj'.1).1 (hq k hk'.1).2 (hq j hj'.1).2
    (fun hh=>hn (hinj hk'.1 hj'.1 hh)) (by decide : 3∣15) (by decide : 3∣15)
    (by decide) (by decide) (hf k hk).2 (hf j hj).2 (by decide))
    (by simpa using residue_eq_modEq (by decide : 0<3) _ _ he)

theorem bare_digit5_inj {D : Finset ℕ} {a b : ℕ→ℤ}
    (hgt : ∀ d∈D,1<d) (hW : WeakLocal D a) (hb : ParityKeys D a b)
    (q : ℕ→ℕ) (P : ℕ) (hq : ∀ k<P,(q (k+2)).Prime ∧ 7≤q (k+2))
    (hinj : Set.InjOn (fun k=>q (k+2)) (Set.Iio P))
    (J : Finset ℕ) (hJ : J⊆D.erase 2) (f : ℕ→ℕ)
    (hf : ∀ k∈prefixBareSet J half q P 5,f k∈J ∧ half (f k)=5*q (k+2)) :
    Set.InjOn (fun k=>residue 5 (by decide) (b (f k))) ↑(prefixBareSet J half q P 5) := by
  intro k hk j hj he
  by_contra hn
  have hk' := (bare_mem_iff J q P 5 k).mp hk
  have hj' := (bare_mem_iff J q P 5 j).mp hj
  exact (bare_rectangle_disjoint hgt hW hb (hJ (hf k hk).1) (hJ (hf j hj).1)
    (hq k hk'.1).1 (hq j hj'.1).1 (hq k hk'.1).2 (hq j hj'.1).2
    (fun hh=>hn (hinj hk'.1 hj'.1 hh)) (by decide : 5∣15) (by decide : 5∣15)
    (by decide) (by decide) (hf k hk).2 (hf j hj).2 (by decide))
    (by simpa using residue_eq_modEq (by decide : 0<5) _ _ he)

theorem bare_digit15_inj {D : Finset ℕ} {a b : ℕ→ℤ}
    (hgt : ∀ d∈D,1<d) (hW : WeakLocal D a) (hb : ParityKeys D a b)
    (q : ℕ→ℕ) (P : ℕ) (hq : ∀ k<P,(q (k+2)).Prime ∧ 7≤q (k+2))
    (hinj : Set.InjOn (fun k=>q (k+2)) (Set.Iio P))
    (J : Finset ℕ) (hJ : J⊆D.erase 2) (f : ℕ→ℕ)
    (hf : ∀ k∈prefixBareSet J half q P 15,f k∈J ∧ half (f k)=15*q (k+2)) :
    Set.InjOn (fun k=>(residue 3 (by decide) (b (f k)),residue 5 (by decide) (b (f k))))
      ↑(prefixBareSet J half q P 15) := by
  intro k hk j hj he
  by_contra hn
  have hk' := (bare_mem_iff J q P 15 k).mp hk
  have hj' := (bare_mem_iff J q P 15 j).mp hj
  have h3 := residue_eq_modEq (by decide : 0<3) _ _ (congrArg Prod.fst he)
  have h5 := residue_eq_modEq (by decide : 0<5) _ _ (congrArg Prod.snd he)
  have hh : b (f k)≡b (f j) [ZMOD (15:ℤ)] := by
    rw [show (15:ℤ)=3*5 by decide,←Int.modEq_and_modEq_iff_modEq_mul (by decide : (Int.natAbs (3:ℤ)).Coprime (Int.natAbs (5:ℤ)))]
    exact ⟨h3,h5⟩
  exact (bare_rectangle_disjoint hgt hW hb (hJ (hf k hk).1) (hJ (hf j hj).1)
    (hq k hk'.1).1 (hq j hj'.1).1 (hq k hk'.1).2 (hq j hj'.1).2
    (fun hh=>hn (hinj hk'.1 hj'.1 hh)) (by decide : 15∣15) (by decide : 15∣15)
    (by decide) (by decide) (hf k hk).2 (hf j hj).2 (by decide)) (by simpa using hh)

end NDCSGeneral
