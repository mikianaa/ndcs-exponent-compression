/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Normalized two-centre grid hypotheses.
-/
import NDCS.InstTwoPres

namespace NDCS
namespace InstTwo

open Finset Assembly CaseInst GridCase GridBridge Slice InstOne Inst35

variable {ι τ : Type*} [DecidableEq τ]

theorem gridTwo (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (tag : ι → τ)
    (p r : ℕ) (A B : Finset ℕ) [∀ i, Nonempty (Rc35 A B i)]
    (hp : p.Prime) (hr : r.Prime) (hne : p≠r)
    (hA : A ⊆ range p) (hB : B ⊆ range r)
    (q e : ℕ → ℕ) [∀ i, NeZero (q i ^ e i)] (K : ℕ)
    (P t R : ℕ → ℕ) (caps : List (Option ℕ))
    (hcov : CoversFam I n b) (hn : ∀ l∈I, 1<n l)
    (hq2 : ∀ i, 2≤q i) (hqP : ∀ i<K, (q i).Prime)
    (hqinj : ∀ j<K, ∀ i<K, q j=q i → j=i) (hqcs : ∀ i<K, q i≠p ∧ q i≠r)
    (hexp : ∀ l ∈ I, ∀ k < K, (n l).factorization (q k) ≤ e k)
    (htag : ∀ l∈I, ∀ l'∈I, tag l=tag l' → n l=n l' → l=l')
    (hPe : ∀ i, P i = q i ∨ P i+1 = q i) (ht : ∀ i, t i ≤ P i)
    (hexp1 : ∀ i, q i = P i → e i ≤ 1) (heR : ∀ i, e i+1 ≤ 2^R i)
    (hsmall : ∀ l∈I, (n l).factorization p ≤ 1 ∧ (n l).factorization r ≤ 1)
    (hprimes : ∀ l∈I, ∀ s∈(n l).primeFactors, s=p ∨ s=r ∨ ∃ i<K, q i=s)
    (hmult : ∀ k < K, ∀ m : ℕ, ((I.filter fun l => stg q K (n l) = some k ∧
        n l / q k ^ (n l).factorization (q k) = m).image tag).card ≤
          if cS (pcTwo p r) 2 m = ∅ then 1 else multOf 2 [2,2,4] (cS (pcTwo p r) 2 m)) :
    GridCapHyp (Rc35 A B) (Yq q e) 2 K (twoI I n b p r A B)
      (cls (Rc35 A B) (pcTwo p r) (cres35 A B) 2 q e K (twoN n p r) (twoB b)) q e P t R
      (keyOf q K (twoTag tag) (twoN n p r)) (Acore (Rc35 A B) (pcTwo p r) (cres35 A B) (twoN n p r) (twoB b))
      (cpart (pcTwo p r) 2 (twoN n p r)) (partsOf 2 3) (multOf 2 [2,2,4])
      (KcOf 2 [2,2,4] caps) (presOf (pcTwo p r) 2 q K (twoN n p r) (twoI I n b p r A B))
      (fun S => (presOf (pcTwo p r) 2 q K (twoN n p r) (twoI I n b p r A B) S).card) := by
  classical
  let J := twoI I n b p r A B
  let N := twoN n p r
  let C := twoB b
  let tg := twoTag tag
  have hn' : ∀ l∈J, N l≠0 := fun l hl => (lt_trans Nat.zero_lt_one (two_moduli_gt I n b p r A B hp hr hn l hl)).ne'
  have hcs : ∀ k<K, ∀ i<2, q k≠pcTwo p r i := by
    intro k hk i hi; interval_cases i
    · exact (hqcs k hk).1
    · exact (hqcs k hk).2
  have hp' : ∀ l∈J, ∀ s∈(N l).primeFactors, (∃ i<2, pcTwo p r i=s) ∨ ∃ k<K, q k=s := by
    intro l hl s hs
    rcases two_prime_factors I n b p r A B q K hp hr hprimes l hl s hs with rfl | rfl | h
    · exact Or.inl ⟨0,by decide,rfl⟩
    · exact Or.inl ⟨1,by decide,rfl⟩
    · exact Or.inr h
  have hc := two_core_exp I n b p r A B hp hr hne hsmall
  have hm := two_hmult I n b tag p r A B q K hp hr hqP hqcs (multOf 2 [2,2,4]) hmult
  have hg := gridHyp_of_mult (pcTwo p r) 2 N J tg (Rc35 A B) (cres35 A B) e C P t R
    (multOf 2 [2,2,4]) (two_covers I n b p r A B hp.pos hr.pos hcov) hn'
    (pcTwo_prime p r hp hr) (pcTwo_inj p r hne) (cresTwo_inj p r A B hA hB) hq2 hqP hqinj hcs
    (two_stage_exp I n b p r A B q e K hp hr hqcs hexp) (two_tag_inj I n b tag p r A B htag)
    hPe ht hexp1 heR hc hp' hm
  have hsub : KcOf 2 [2,2,4] caps ⊆ partsOf 2 3 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i, capIdx_sub [2,2,4] caps hi, rfl⟩
  refine gridCapHyp_of (Rc35 A B) (pcTwo p r) (cres35 A B) 2 q e K N C tg J _
    _ _ (partsOf35 ▸ hg) hsub (fun S _ => presOf_sub (pcTwo p r) 2 q K N J S)
    (fun S _ => le_rfl) ?_
  rw [partsOf35] at hsub ⊢
  exact count_cap_of (pcTwo p r) 2 N J tg (multOf 2 [2,2,4]) _ hsub
    hn' (pcTwo_prime p r hp hr) hqP hqinj hcs hc hp' hm

end InstTwo
end NDCS


