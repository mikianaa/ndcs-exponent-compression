/- Exhaustion of the ternary case split, with the remaining grid and mixed
   branches stated as explicit hypotheses rather than axioms. -/
import NDCSGeneral.TernaryCaseReduction
import NDCSGeneral.GeneralTwoStarArithmetic
import NDCSGeneral.PrimeInsertion
namespace NDCSGeneral
open NDCS Finset

def NoAPrime (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ APrime D b v p

def NoBCPrime (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ BCPrime D b v p

def ParityKeys (D : Finset ℕ) (a b : ℕ → ℤ) : Prop :=
  ∀ d∈D.erase 2,∀ t : ℤ,InClass (b d) (half d) t ↔ InClass (a d) d (a 2+1+2*t)

def RuleBound : Prop := ∀ hi,33554432≤hi → ∀ r : Rule ℕ,r.Distinct →
  (∑ k∈range (ruleSchedule hi).length,ruleCharge (ruleSchedule hi) r k)<1

/-- Explicit unproved branches of the case exhaustion. The first is the
    doubled-5 rectangle, the next two are mixed singleton configurations. -/
def DoubledFiveBranch : Prop :=
  ∀ (D : Finset ℕ) (a b : ℕ → ℤ),
  (∀ d∈D,1<d) → (∀ d∈D,Squarefree d) → WeakLocal D a → 2∈D → 6∉D →
  5∈D → 10∈D → ParityKeys D a b → ¬ Covers D a

def MixedABranch : Prop :=
  ∀ (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ) (p : ℕ),
  p.Prime → 7≤p → (∀ d∈D,1<d) → (∀ d∈D,Squarefree d) →
  WeakLocal D a → 2∈D → 6∉D → ParityKeys D a b →
  Available3 D b v → APrime D b v p → NoBCPrime D b v → ¬ Covers D a

def MixedBCBranch : Prop :=
  ∀ (D : Finset ℕ) (a b : ℕ → ℤ) (v w : ℤ) (p r : ℕ),
  p.Prime → r.Prime → 5≤p → p<r →
  (∀ d∈D,1<d) → (∀ d∈D,Squarefree d) → WeakLocal D a → 2∈D → 6∉D →
  ParityKeys D a b → Available3 D b v → Available3 D b w →
  (¬v≡w [ZMOD 3]) → NoAPrime D b v → BCPrime D b v p →
  BCPrime D b w r → ¬ Covers D a

theorem noAPrime_transfer {D : Finset ℕ} {b : ℕ → ℤ} {v w : ℤ}
    (h : NoAPrime D b v) : NoAPrime D b w := by
  intro p hp hw
  exact h p hp (APrime_transfer hw)

theorem APrime_ge5 {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ} {p : ℕ}
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    (hp : p.Prime) (h : APrime D b v p) : 5≤p := by
  obtain ⟨d,hd,_,hm⟩ := h
  exact hm ▸ slice_prime_ge5 D b v hgt hsq hd (hm.symm ▸ hp)

theorem BCPrime_ge5 {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ} {p : ℕ}
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    (hp : p.Prime) (h : BCPrime D b v p) : 5≤p := by
  obtain ⟨d,hd,_,hm⟩ := h
  exact hm ▸ slice_prime_ge5 D b v hgt hsq hd (hm.symm ▸ hp)

theorem APrime_five_mem {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ}
    (h : APrime D b v 5) : 5∈D := by
  obtain ⟨d,hd,ha,hm⟩ := h
  have hhalf : half d=5 := by simpa [red,ha.1] using hm
  exact hhalf ▸ ha.2.2

theorem APrime_five_even {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ}
    (h : APrime D b v 5) : 10∈D := by
  obtain ⟨d,hd,ha,hm⟩ := h
  have hhalf : half d=5 := by simpa [red,ha.1] using hm
  obtain ⟨m,he⟩ := ha.2.1
  have hEq : d=10 := by
    unfold half at hhalf
    rw [if_pos ha.2.1,he,Nat.mul_div_cancel_left _ two_pos] at hhalf
    omega
  exact hEq ▸ (mem_erase.mp (mem_filter.mp hd).1).2

theorem BCPrime_isB {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ} {p : ℕ}
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d) (h : BCPrime D b v p) :
    ∃ d∈slice D b v, InB D b v d ∧ red 3 (half d)=p := by
  obtain ⟨d,hd,hbc,hm⟩ := h
  rcases hbc with hB|hC
  · exact ⟨d,hd,hB,hm⟩
  · obtain ⟨e,he,hB,heq⟩ := weak_C_support_in_B hgt
      (fun d hd=>not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)) hd hC
    exact ⟨e,he,hB,heq.trans hm⟩

theorem one3_case_exhaustion
    (hnum : RuleBound) (hfive : DoubledFiveBranch)
    (hmixA : MixedABranch) (hmixBC : MixedBCBranch)
    (D : Finset ℕ) (a b : ℕ → ℤ)
    (hgt : ∀ d∈D,1<d) (hsq : ∀ d∈D,Squarefree d)
    (hW : WeakLocal D a) (h2 : 2∈D) (h6 : 6∉D) (hb : ParityKeys D a b) :
    ¬ Covers D a := by
  classical
  obtain ⟨v,w,hv,hw,hvw⟩ := available3_two D b h6
  by_cases hA : ∃ p : ℕ,p.Prime ∧ APrime D b v p
  · obtain ⟨p,hp,hAv⟩ := hA
    have hAw : APrime D b w p := APrime_transfer hAv
    have hp5 := APrime_ge5 hgt hsq hp hAv
    by_cases hp5eq : p=5
    · subst p
      exact hfive D a b hgt hsq hW h2 h6 (APrime_five_mem hAv) (APrime_five_even hAv) hb
    have hp7 : 7≤p := by
      rcases prime_ge5_cases hp hp5 with h|h|h <;> omega
    by_cases hBv : ∃ r : ℕ,r.Prime ∧ BCPrime D b v r
    · obtain ⟨r,hr,hBr⟩ := hBv
      have hr5 := BCPrime_ge5 hgt hsq hr hBr
      by_cases hrp : r=p
      · subst r
        by_cases hBw : ∃ r : ℕ,r.Prime ∧ BCPrime D b w r
        · obtain ⟨r,hr,hBrw⟩ := hBw
          have hr5 := BCPrime_ge5 hgt hsq hr hBrw
          by_cases hrp : r=p
          · subst r
            rcases prime_ge5_cases hp hp5 with h|h|h
            · omega
            · subst p
              exact average7_weak_case_noncover D a b v w hgt hsq hW h2 hb hvw
                (by intro s; cases s <;> assumption)
                (by intro s; cases s <;> assumption)
                (by intro s; cases s <;> assumption)
            · exact large_centre_same_singletons_noncover D a b v p hp h hgt hsq hW h2 hb hv hAv hBr
          · exact general_two_stars_weak_case_noncover D a b w r p hr hp hr5 hp5 hrp hgt hsq hW h2 hb hw hAw
              (BCPrime_isB hgt hsq hBrw)
        · exact hmixA D a b w p hp hp7 hgt hsq hW h2 h6 hb hw hAw
            (fun r hr h => hBw ⟨r,hr,h⟩)
      · exact general_two_stars_weak_case_noncover D a b v r p hr hp hr5 hp5 hrp hgt hsq hW h2 hb hv hAv
          (BCPrime_isB hgt hsq hBr)
    · exact hmixA D a b v p hp hp7 hgt hsq hW h2 h6 hb hv hAv
        (fun r hr h => hBv ⟨r,hr,h⟩)
  · have hAv : NoAPrime D b v := fun p hp h=>hA ⟨p,hp,h⟩
    have hAw : NoAPrime D b w := noAPrime_transfer hAv
    have hno (u : ℤ) (hu : Available3 D b u) (ha : NoAPrime D b u) (hb' : NoBCPrime D b u) : ¬ Covers D a := by
      apply weak_no_extra_singleton_case_noncover D a b u hgt hsq hW h2 hb hu _ hnum
      intro d hd h hp
      rcases h with h|h
      · exact ha _ hp ⟨d,hd,h,rfl⟩
      · exact hb' _ hp ⟨d,hd,h,rfl⟩
    by_cases hBv : ∃ r : ℕ,r.Prime ∧ BCPrime D b v r
    · obtain ⟨p,hp,hBv⟩ := hBv
      by_cases hBw : ∃ r : ℕ,r.Prime ∧ BCPrime D b w r
      · obtain ⟨r,hr,hBw⟩ := hBw
        by_cases hpr : p=r
        · subst r
          exact same_BC_noA_cases_noncover D a b v w p hp hgt hsq hW h2 hb hv hvw hBv hBw (hAv p hp)
        · rcases lt_or_gt_of_ne hpr with hlt|hlt
          · exact hmixBC D a b v w p r hp hr (BCPrime_ge5 hgt hsq hp hBv) hlt hgt hsq hW h2 h6 hb hv hw hvw hAv hBv hBw
          · exact hmixBC D a b w v r p hr hp (BCPrime_ge5 hgt hsq hr hBw) hlt hgt hsq hW h2 h6 hb hw hv
              (fun h=>hvw h.symm) hAw hBw hBv
      · exact hno w hw hAw (fun r hr h=>hBw ⟨r,hr,h⟩)
    · exact hno v hv hAv (fun r hr h=>hBv ⟨r,hr,h⟩)

theorem weak_squarefree_of_remaining_branches
    (hnum : RuleBound) (hfive : DoubledFiveBranch)
    (hmixA : MixedABranch) (hmixBC : MixedBCBranch) : WeakSquarefreeNoncoverage := by
  apply weak_noncoverage_of_saturated [2,3,5,7] (by decide)
  intro D a hgt hsq hW hsat hc
  have h2 := hsat 2 (by simp)
  have h4 : ∀ d∈D,¬4∣d := fun d hd=>not_sq_dvd_of_squarefree Nat.prime_two (hsq d hd)
  obtain ⟨b,hb,_,_,_⟩ := parity_weak_geometry D a hgt hW hc h2 h4
  by_cases h6 : 6∈D
  · exact doubled3_all_cases_noncover D a b hgt hsq hW h2 h6 hb hnum hc
  · exact one3_case_exhaustion hnum hfive hmixA hmixBC D a b hgt hsq hW h2 h6 hb hc

end NDCSGeneral
