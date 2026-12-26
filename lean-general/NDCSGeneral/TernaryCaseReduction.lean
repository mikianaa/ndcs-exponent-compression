/- Structural dispatch of the doubled-3 and equal-centre cases.
   The remaining numerical rule assumption is explicit. -/
import NDCSGeneral.WeakRuleRouting
import NDCSGeneral.Weak35Geometry
import NDCSGeneral.Double3Centre5
import NDCSGeneral.Same5Routing
import NDCSGeneral.LargeCentreRouting
namespace NDCSGeneral
open NDCS Finset

def Available3 (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) : Prop :=
  ∀ d∈D.erase 2,half d=3→¬b d≡v [ZMOD 3]

def APrime (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (p : ℕ) : Prop :=
  ∃ d∈slice D b v,InA D d ∧ red 3 (half d)=p

def BCPrime (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (p : ℕ) : Prop :=
  ∃ d∈slice D b v,(InB D b v d ∨ InC D b v d) ∧ red 3 (half d)=p

theorem half_three_cases {d : ℕ} (h : half d=3) : d=3 ∨ d=6 := by
  unfold half at h
  split_ifs at h with hd
  · obtain ⟨m,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left m two_pos] at h
    exact Or.inr (by omega)
  · exact Or.inl h

theorem available3_exists (D : Finset ℕ) (b : ℕ → ℤ) : ∃ v,Available3 D b v := by
  have h : ∃ v : ℤ,¬b 3≡v [ZMOD 3] ∧ ¬b 6≡v [ZMOD 3] := by
    by_contra! hn
    have h0 := hn 0
    have h1 := hn 1
    have h2 := hn 2
    unfold Int.ModEq at h0 h1 h2
    omega
  obtain ⟨v,h3,h6⟩ := h
  refine ⟨v,?_⟩
  intro d hd he
  rcases half_three_cases he with rfl|rfl
  · exact h3
  · exact h6

theorem available3_two (D : Finset ℕ) (b : ℕ → ℤ) (h6 : 6∉D) :
    ∃ v w,Available3 D b v ∧ Available3 D b w ∧ ¬v≡w [ZMOD 3] := by
  refine ⟨b 3+1,b 3+2,?_,?_,?_⟩
  · intro d hd h
    rcases half_three_cases h with rfl|rfl
    · unfold Int.ModEq; omega
    · exact (h6 (mem_erase.mp hd).2).elim
  · intro d hd h
    rcases half_three_cases h with rfl|rfl
    · unfold Int.ModEq; omega
    · exact (h6 (mem_erase.mp hd).2).elim
  · unfold Int.ModEq; omega

theorem APrime_transfer {D : Finset ℕ} {b : ℕ → ℤ} {v w : ℤ} {p : ℕ} (h : APrime D b v p) :
    APrime D b w p := by
  classical
  obtain ⟨d,hd,ha,hm⟩ := h
  exact ⟨d,mem_filter.mpr ⟨(mem_filter.mp hd).1,Or.inl ha.1⟩,ha,hm⟩

theorem slice_prime_ge5
    (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ)
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    {d : ℕ} (hd : d∈slice D b v) (hp : (red 3 (half d)).Prime) :
    5≤red 3 (half d) := by
  have h4 : ∀ d∈D,¬4∣d := fun d hd=>not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  have h9 : ∀ d∈D,¬9∣d := fun d hd=>not_sq_dvd_of_squarefree Nat.prime_three (hsq d hd)
  have hcop := slice_coprime_six D b v h4 h9 hgt d hd
  have hp2 := hp.two_le
  by_contra! hn
  rcases (show red 3 (half d)=2 ∨ red 3 (half d)=3 ∨ red 3 (half d)=4 by omega) with h|h|h
  · rw [h] at hcop; exact hcop.1 (by decide)
  · rw [h] at hcop; exact hcop.2 (by decide)
  · rw [h] at hp; norm_num at hp

theorem prime_ge5_cases {p : ℕ} (hp : p.Prime) (h5 : 5≤p) :
    p=5 ∨ p=7 ∨ 11≤p := by
  by_contra! hn
  obtain ⟨h1,h2,h3⟩ := hn
  rcases (show p=6 ∨ p=8 ∨ p=9 ∨ p=10 by omega) with rfl|rfl|rfl|rfl <;> norm_num at hp

theorem doubled3_all_cases_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ)
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D) (h6 : 6∈D)
    (hb : ∀ d∈D.erase 2,∀ t : ℤ,InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (hnum : ∀ hi,33554432≤hi → ∀ r : Rule ℕ,r.Distinct →
      (∑ k∈range (ruleSchedule hi).length,ruleCharge (ruleSchedule hi) r k)<1) :
    ¬ Covers D a := by
  classical
  obtain ⟨v,hv⟩ := available3_exists D b
  by_cases h : ∃ p : ℕ,p.Prime ∧ BCPrime D b v p
  · obtain ⟨p,hp,hBC⟩ := h
    have hBCcopy := hBC
    obtain ⟨d,hd,_,hm⟩ := hBCcopy
    have hp5 : 5≤p := hm ▸ slice_prime_ge5 D b v hgt hsq hd (hm.symm ▸ hp)
    rcases prime_ge5_cases hp hp5 with rfl|rfl|h11
    · exact double3_centre5_weak_case_noncover D a b v hgt hsq hW h2 h6 hb hv hBC
    · exact double3_centre7_weak_case_noncover D a b v hgt hsq hW h2 h6 hb hv hBC
    · exact large_centre_double3_noncover D a b v p hp h11 hgt hsq hW h2 h6 hb hv hBC
  · have h4 : ∀ d∈D,¬4∣d := fun d hd=>not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
    apply weak_no_extra_singleton_case_noncover D a b v hgt hsq hW h2 hb hv _ hnum
    intro d hd he hp
    rcases he with ha|hbc
    · exact weak_A_empty_of_six hgt hW h2 h4 h6 hd ha
    · exact h ⟨_,hp,⟨d,hd,hbc,rfl⟩⟩

theorem same_BC_noA_cases_noncover
    (D : Finset ℕ) (a b : ℕ → ℤ) (v w : ℤ) (p : ℕ) (hp : p.Prime)
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D)
    (hb : ∀ d∈D.erase 2,∀ t : ℤ,InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t))
    (hv : Available3 D b v) (hvw : ¬v≡w [ZMOD 3])
    (hBCv : BCPrime D b v p) (hBCw : BCPrime D b w p)
    (hnoA : ¬APrime D b v p) : ¬Covers D a := by
  have hBCcopy := hBCv
  obtain ⟨d,hd,_,hm⟩ := hBCcopy
  have hp5 : 5≤p := hm ▸ slice_prime_ge5 D b v hgt hsq hd (hm.symm ▸ hp)
  have hA : ∀ d∈slice D b v,red 3 (half d)=p→¬InA D d := fun d hd hm ha=>hnoA ⟨d,hd,ha,hm⟩
  rcases prime_ge5_cases hp hp5 with rfl|rfl|h11
  · exact same5_noA_singleton_weak_case_noncover D a b v w hgt hsq hW h2 hb hvw hv hA hBCv hBCw
  · exact same7_noA_singleton_weak_case_noncover D a b v w hgt hsq hW h2 hb hvw hv hA hBCv hBCw
  · exact large_centre_two_ternary_singletons_noncover D a b v w p hp h11 hgt hsq hW h2 hb hv hvw hBCv hBCw

end NDCSGeneral
