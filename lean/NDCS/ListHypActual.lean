import NDCS.ListPairCap

namespace NDCS.ListInst
open Finset Assembly ListMath ListProg
set_option maxHeartbeats 2000000
variable {ι : Type*} [DecidableEq ι]

theorem allPairPrimes_cap (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (p : ℕ)
    (hp : p.Prime) (hND : IsNDFam I n b)
    (hsing : (allPairPrimes I n p).Nonempty → ∃ j∈I,n j=p) :
    ((allPairPrimes I n p).image pos).card ≤ p-1 := by
  classical
  rcases (allPairPrimes I n p).eq_empty_or_nonempty with he|hne
  · simp [he]
  · exact card_image_le.trans (allPairPrimes_card I n b p hp hND (hsing hne))

/-- Actual rule weights meet all list-program assumptions. -/
theorem listHyp_actual (I : Finset ι) (n : ι→ℕ) (b : ι→ℤ) (tag : ι→Fin 4)
    (r : Rule ℕ) (u : Fin 4) (qs0 : List ℕ)
    (hr : r.Distinct) (hs : Assembly.StarOK r)
    (hp : ∀ e∈elems r,e.Prime ∧ 5≤e)
    (hND : IsNDFam I n b) (hn : ∀ l∈I,n l≠0)
    (hsmall : ∀ l∈I,∀ p, p.Prime → p<17 → (n l).factorization p≤1)
    (hsing : ∀ p, p.Prime → p<17 → (allPairPrimes I n p).Nonempty → ∃ j∈I,n j=p)
    (hperm : ∀ l∈I,tag l=u → r.Permits (n l).primeFactors) :
    ListHyp qs0 ((allPairPrimes I n 5).image pos)
      (weightAt I n tag 0) (weightAt I n tag u) r := by
  classical
  refine ⟨hr,hs,hp,?_,?_,?_⟩
  · intro k hk S hS
    by_cases hc : SaveAt (ruleMap pos r) ((allPairPrimes I n 5).image pos) k ∧ S={3}
    · obtain ⟨hSave,rfl⟩ := hc
      obtain ⟨hhas,hk4,habs⟩ := hSave
      have hw := pair_weight_zero I n tag (0:Fin 4) 5 (by decide) k (by rw [pos_five]; omega) hn
        (fun l hl => hsmall l hl 5 (by decide) (by decide)) habs
      rw [pos_five] at hw
      simp [hw,show SaveAt (ruleMap pos r) ((allPairPrimes I n 5).image pos) k from ⟨hhas,hk4,habs⟩]
    · rw [if_neg hc,add_zero]
      exact weightAt_le _ _ _ _ _ _
  · intro k hk S hS
    exact weightAt_extra I n tag u r hperm k S
  · cases r with
    | star p x y z =>
      let Pres := (allPairPrimes I n p).image pos
      have hp' := hp p (by simp [elems])
      have hcap : pos p < 5 → Pres.card ≤ capOf (pos p) := by
        intro hc
        rcases hs with h5|h7|h11
        · subst p
          simpa [Pres,pos_five,capOf] using allPairPrimes_cap I n b 5 (by decide) hND (hsing 5 (by decide) (by decide))
        · subst p
          simpa [Pres,pos_seven,capOf] using allPairPrimes_cap I n b 7 (by decide) hND (hsing 7 (by decide) (by decide))
        · have := five_le_pos h11.2 h11.1
          omega
      refine ⟨Pres,?_,?_⟩
      · intro c a b d he hc
        simp only [ruleMap,Rule.star.injEq] at he
        obtain ⟨rfl,_,_,_⟩ := he
        exact (card_filter_le _ _).trans (hcap hc)
      · intro k hk hc
        simp only [ruleMap,cutOf] at hc
        split_ifs at hc with h
        · obtain ⟨hcp,hpk,habs⟩ := h
          have hp17 : p<17 := by
            by_contra h'
            have := five_le_pos hp'.1 (by omega : 11≤p)
            omega
          have h1 := fun l hl => hsmall l hl p hp'.1 hp17
          change weightAt I n tag 0 k {pos p}=0 ∧ weightAt I n tag u k {pos p}=0
          exact ⟨pair_weight_zero I n tag 0 p hp'.1 k hpk hn h1 habs,
            pair_weight_zero I n tag u p hp'.1 k hpk hn h1 habs⟩
    | rank4 => exact ⟨∅,by simp [ruleMap],by simp [ruleMap,cutOf]⟩
    | triple x y z => exact ⟨∅,by simp [ruleMap],by simp [ruleMap,cutOf]⟩
    | pair x y => exact ⟨∅,by simp [ruleMap],by simp [ruleMap,cutOf]⟩
    | fork c x y => exact ⟨∅,by simp [ruleMap],by simp [ruleMap,cutOf]⟩
    | triangle x y z => exact ⟨∅,by simp [ruleMap],by simp [ruleMap,cutOf]⟩

end NDCS.ListInst

