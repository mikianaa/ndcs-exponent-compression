/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Concrete two-centre stage and certificate assembly.
-/
import NDCS.InstTwoGrid

namespace NDCS
namespace InstTwo

open Finset Assembly GridCase GridBridge GridRun GridCert Slice CaseInst InstOne Inst35

variable {ι τ : Type*} [DecidableEq τ]

theorem certTwo (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (tag : ι → τ)
    (p r : ℕ) (A B : Finset ℕ) [∀ i, Nonempty (Rc35 A B i)]
    (hp : p.Prime) (hr : r.Prime) (hne : p≠r)
    (hA : A ⊆ range p) (hB : B ⊆ range r)
    (q e : ℕ → ℕ) [∀ i, NeZero (q i ^ e i)] (K : ℕ)
    (P t R : ℕ → ℕ) (caps : List (Option ℕ))
    (hcov : CoversFam I n b) (hND : IsNDFam I n b) (hn : ∀ l∈I, 1<n l)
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
          if cS (pcTwo p r) 2 m = ∅ then 1 else multOf 2 [2,2,4] (cS (pcTwo p r) 2 m))
    (hp0 : ∀ l ∈ I, n l=p → digit b p l ∉ A)
    (hr0 : ∀ l ∈ I, n l=r → digit b r l ∉ B)
    (hcopy : (I.filter (fun l => n l=p*r)).card ≤ 4)
    (r1 r2 : ℕ) (hAr : A.card = r1) (hBr : B.card = r2)
    (hcap : ∀ i ∈ capIdx [2,2,4] caps,
      (∏ j∈pmask 2 i,(Rof A B j).card) ≤ (caps.getD i none).getD 0)
    (skip T l₃ : List ℕ) (hK : K = (stagesOf skip T (qsOf l₃) 3).length)
    (hq : ∀ k < K, q k = sq (stagesOf skip T (qsOf l₃) 3) k)
    (hP' : ∀ k < K, P k = stageP (q k))
    (ht' : ∀ k < K, t k = stt (stagesOf skip T (qsOf l₃) 3) k)
    (hR1 : ∀ k < K, q k = P k → R k = 1)
    (U : ℝ)
    (hnum : ∀ sel : ℕ → ℕ → Bool, (∀ i < 3,
      keep (ctables [r1,r2] [2,2,4] caps) i = true →
      activeCount skip sel i stagePrimes 3 ≤ (capSizes caps).getD i 0) →
      ∀ M, (4 + GridChain.totalCost (ctables [r1,r2] [2,2,4] caps) skip T 3 sel M
        (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃))) / (r1*r2) ≤ U) :
    1 ≤ U := by
  classical
  have hg := gridTwo I n b tag p r A B hp hr hne hA hB q e K P t R caps hcov hn
    hq2 hqP hqinj hqcs hexp htag hPe ht hexp1 heR hsmall hprimes hmult
  let pres := presOf (pcTwo p r) 2 q K (twoN n p r) (twoI I n b p r A B)
  let sel := selOf 2 pres skip (qsOf l₃) 3
  have hcp : ∀ i ∈ capIdx [2,2,4] caps, (pres (pmask 2 i)).card ≤ (caps.getD i none).getD 0 := by
    intro i hi
    have hi3 : i < 3 := mem_range.mp (capIdx_sub [2,2,4] caps hi)
    have hsub : pmask 2 i ⊆ range 2 := by
      have hmem : pmask 2 i ∈ partsOf 2 3 := mem_image.mpr ⟨i,mem_range.mpr hi3,rfl⟩
      rw [partsOf35] at hmem
      exact mem_powerset.mp (mem_erase.mp hmem).2
    have hne' : pmask 2 i ≠ ∅ := by
      have hmem : pmask 2 i ∈ partsOf 2 3 := mem_image.mpr ⟨i,mem_range.mpr hi3,rfl⟩
      rw [partsOf35] at hmem
      exact (mem_erase.mp hmem).1
    exact (presTwo_cap I n b hND p r A B hp hr hne q K hqP hqinj hqcs hn hsmall hprimes _ hsub hne').trans (hcap i hi)
  have hrs : ∀ i < [r1,r2].length, Fintype.card (Rc35 A B i) = ([r1,r2] : List ℕ).getD i 0 := by
    intro i hi
    have hi' : i < 2 := by simpa using hi
    interval_cases i
    · simp [Rc35,Rof,hAr]
    · simp [Rc35,Rof,hBr]
  have hnorm : normR [r1,r2] [r1,r2].length = r1*r2 := by simp [normR,prod_range_succ]
  have hc := normTwo_core_mass p r hp hr hne I n b A B hA hB q e K hn hsmall hprimes hp0 hr0 hcopy
  rw [hAr,hBr] at hc
  have hsel : ∀ i < 3, keep (ctables [r1,r2] [2,2,4] caps) i = true →
      activeCount skip sel i stagePrimes 3 ≤ (capSizes caps).getD i 0 := by
    intro i hi hkeep
    exact activeCount_selOf_prefix [r1,r2] [2,2,4] caps hg hcp skip T stagePrimes
      (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃)) 3 hK i hkeep
  have hh := grid_cap_bridge [r1,r2] [2,2,4] caps hg (by change 3 < 2^2; decide) hrs skip T (qsOf l₃) 3
    hK hq hP' ht' hR1 (U - 4 / (r1*r2)) 0 (fun M _ => by
      have h := hnum sel hsel M
      rw [hnorm]
      push_cast
      unfold GridChain.totalCost at h
      change (4 + exactCapOn (ctables [r1,r2] [2,2,4] caps) skip T 3 sel (range M) (qsOf l₃) 3 delta0) /
        (r1*r2) ≤ U at h
      rw [add_div] at h
      change exactCapOn (ctables [r1,r2] [2,2,4] caps) skip T 3 sel (range M) (qsOf l₃) 3 delta0 / (r1*r2) ≤ _
      linarith only [h])
  change 1 ≤ coreMass (mCore (Rc35 A B) 2) (twoI I n b p r A B)
      (cls (Rc35 A B) (pcTwo p r) (cres35 A B) 2 q e K (twoN n p r) (twoB b)) + (U-4/(r1*r2)) at hh
  linarith only [hh,hc]

end InstTwo
end NDCS

