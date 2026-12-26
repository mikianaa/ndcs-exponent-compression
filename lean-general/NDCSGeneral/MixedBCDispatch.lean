import NDCSGeneral.GlobalCaseReduction
import NDCSGeneral.Double5Double7Routing
namespace NDCSGeneral
open NDCS Finset

/-- The case of differing B/C singleton centres, when the larger is at least 11. -/
def MixedLargeBC : Prop :=
  ∀ (D : Finset ℕ) (a b : ℕ → ℤ) (v w : ℤ) (p r : ℕ),
  p.Prime → r.Prime → 5≤p → p<r → 11≤r →
  (∀ d∈D,1<d) → (∀ d∈D,Squarefree d) → WeakLocal D a → 2∈D → 6∉D →
  ParityKeys D a b → Available3 D b v → Available3 D b w →
  (¬v≡w [ZMOD 3]) → NoAPrime D b v → BCPrime D b v p →
  BCPrime D b w r → ¬ Covers D a

/-- If the even source 42 is absent, there is just one ternary 7 singleton. -/
def MixedSevenBC : Prop :=
  ∀ (D : Finset ℕ) (a b : ℕ → ℤ) (v w : ℤ),
  (∀ d∈D,1<d) → (∀ d∈D,Squarefree d) → WeakLocal D a → 2∈D → 6∉D →
  42∉D → ParityKeys D a b → Available3 D b v → Available3 D b w →
  (¬v≡w [ZMOD 3]) → NoAPrime D b v → BCPrime D b v 5 →
  BCPrime D b w 7 → ¬ Covers D a

/-- The opposite slice with centres 5 and 7 when 42 is present but 30 is not. -/
def SingleFiveOppositeBranch : Prop :=
  ∀ (D : Finset ℕ) (a b : ℕ → ℤ) (v w : ℤ),
  (∀ d∈D,1<d) → (∀ d∈D,Squarefree d) → WeakLocal D a → 2∈D → 6∉D →
  42∈D → 30∉D → ParityKeys D a b → Available3 D b v → Available3 D b w →
  (¬v≡w [ZMOD 3]) → NoAPrime D b v → BCPrime D b v 5 →
  BCPrime D b w 7 → ¬ Covers D a

theorem mixed_BC_of_three_branches (hlarge : MixedLargeBC) (hseven : MixedSevenBC)
    (hopposite : SingleFiveOppositeBranch) : MixedBCBranch := by
  intro D a b v w p r hp hr hp5 hpr hgt hsq hW h2 h6 hb hv hw hvw ha hBv hBw
  by_cases hr11 : 11≤r
  · exact hlarge D a b v w p r hp hr hp5 hpr hr11 hgt hsq hW h2 h6 hb hv hw hvw ha hBv hBw
  have hr5 : 5≤r := by omega
  rcases prime_ge5_cases hr hr5 with h|h|h
  · omega
  · subst r
    rcases prime_ge5_cases hp hp5 with h|h|h
    · subst p
      by_cases h42 : 42∈D
      · by_cases h30 : 30∈D
        · exact double5_double7_weak_case_noncover D a b w hgt hsq hW h2 h30 h42 hb hw hBw
        · exact hopposite D a b v w hgt hsq hW h2 h6 h42 h30 hb hv hw hvw ha hBv hBw
      · exact hseven D a b v w hgt hsq hW h2 h6 h42 hb hv hw hvw ha hBv hBw
    · omega
    · omega
  · omega

end NDCSGeneral
