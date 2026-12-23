/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Glue of the actual 3,5 grid to the numerical certificate.
-/
import NDCS.Inst35Charge
import NDCS.InstOneGrid

namespace NDCS
namespace Inst35

open Finset Assembly GridCase GridBridge GridRun GridCert Slice CaseInst InstOne

theorem partsOf35 : partsOf 2 3 = (range 2).powerset.erase ∅ := by decide

section grid

variable {D : Finset ℕ} {a b : ℕ → ℤ}
variable (A B : Finset ℕ) [∀ i, Nonempty (Rc35 A B i)]
variable (q e : ℕ → ℕ) [∀ i, NeZero (q i ^ e i)] (K : ℕ)

theorem grid35 (hP : ParityCtx D a b) (hS : Stages35 D q K)
    (hA : A ⊆ range 3) (hB : B ⊆ range 5)
    (P t R : ℕ → ℕ) (weights : List ℕ) (caps : List (Option ℕ))
    (hw : weights.length = 3)
    (hq2 : ∀ i, 2 ≤ q i)
    (hexp : ∀ l ∈ D.erase 2, ∀ k < K, (half l).factorization (q k) ≤ e k)
    (hPe : ∀ i, P i = q i ∨ P i+1 = q i) (ht : ∀ i, t i ≤ P i)
    (hexp1 : ∀ i, q i = P i → e i ≤ 1) (heR : ∀ i, e i+1 ≤ 2^R i)
    (hmult : ∀ k < K, ∀ m : ℕ,
      (((D.erase 2).filter fun l => stg q K (half l) = some k ∧
          half l / q k ^ (half l).factorization (q k) = m).image tag35).card ≤
        if cS pc35 2 m = ∅ then 1 else multOf 2 weights (cS pc35 2 m)) :
    GridCapHyp (Rc35 A B) (Yq q e) 2 K (D.erase 2)
      (cls (Rc35 A B) pc35 (cres35 A B) 2 q e K half b) q e P t R
      (keyOf q K tag35 half) (Acore (Rc35 A B) pc35 (cres35 A B) half b)
      (cpart pc35 2 half) (partsOf 2 weights.length) (multOf 2 weights)
      (KcOf 2 weights caps) (presOf pc35 2 q K half (D.erase 2))
      (fun S => (presOf pc35 2 q K half (D.erase 2) S).card) := by
  classical
  have hg := gridHyp_of_mult pc35 2 half (D.erase 2) tag35 (Rc35 A B) (cres35 A B) e b P t R
    (multOf 2 weights) (parity_family D a hP.counter.ndcs b hP.parity).2 (hn35 hP)
    pc35_prime pc35_inj (cres35_inj A B hA hB) hq2 hS.prime hS.inj hS.hcs hexp htag35
    hPe ht hexp1 heR (hcore1_35 hP) hS.hprimes hmult
  have hp : partsOf 2 weights.length = (range 2).powerset.erase ∅ := by rw [hw,partsOf35]
  have hsub : KcOf 2 weights caps ⊆ partsOf 2 weights.length := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i, capIdx_sub weights caps hi, rfl⟩
  refine gridCapHyp_of (Rc35 A B) pc35 (cres35 A B) 2 q e K half b tag35 (D.erase 2) _
    _ _ (hp ▸ hg) hsub (fun S _ => presOf_sub pc35 2 q K half (D.erase 2) S)
    (fun S _ => le_rfl) ?_
  rw [hp] at hsub
  rw [hp]
  exact count_cap_of pc35 2 half (D.erase 2) tag35 (multOf 2 weights) _ hsub
    (hn35 hP) pc35_prime hS.prime hS.inj hS.hcs (hcore1_35 hP) hS.hprimes hmult

theorem cert35 (hP : ParityCtx D a b) (hS : Stages35 D q K)
    (hA : A ⊆ range 3) (hB : B ⊆ range 5)
    (P t R : ℕ → ℕ) (r : ℕ) (weights : List ℕ) (caps : List (Option ℕ))
    (hw : weights.length = 3)
    (hq2 : ∀ i, 2 ≤ q i)
    (hexp : ∀ l ∈ D.erase 2, ∀ k < K, (half l).factorization (q k) ≤ e k)
    (hPe : ∀ i, P i = q i ∨ P i+1 = q i) (htle : ∀ i, t i ≤ P i)
    (hexp1 : ∀ i, q i = P i → e i ≤ 1) (heR : ∀ i, e i+1 ≤ 2^R i)
    (hmult : ∀ k < K, ∀ m : ℕ,
      (((D.erase 2).filter fun l => stg q K (half l) = some k ∧
          half l / q k ^ (half l).factorization (q k) = m).image tag35).card ≤
        if cS pc35 2 m = ∅ then 1 else multOf 2 weights (cS pc35 2 m))
    (hcap : ∀ i ∈ capIdx weights caps,
      (presOf pc35 2 q K half (D.erase 2) (pmask 2 i)).card ≤ (caps.getD i none).getD 0)
    (hAr : A.card = 2) (hBr : B.card = r)
    (T l₃ : List ℕ) (hK : K = (stagesOf [5] T (qsOf l₃) 3).length)
    (hq : ∀ k < K, q k = sq (stagesOf [5] T (qsOf l₃) 3) k)
    (hP' : ∀ k < K, P k = stageP (q k))
    (ht : ∀ k < K, t k = stt (stagesOf [5] T (qsOf l₃) 3) k)
    (hR1 : ∀ k < K, q k = P k → R k = 1)
    (core U : ℝ)
    (hc : coreMass (mCore (Rc35 A B) 2) (D.erase 2)
      (cls (Rc35 A B) pc35 (cres35 A B) 2 q e K half b) ≤ core / (2*r))
    (hnum : ∀ sel : ℕ → ℕ → Bool, (∀ i < 3,
      keep (ctables [2,r] weights caps) i = true →
      activeCount [5] sel i stagePrimes 3 ≤ (capSizes caps).getD i 0) →
      ∀ M, (core + GridChain.totalCost (ctables [2,r] weights caps) [5] T 3 sel M
        (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃))) / (2*r) ≤ U) :
    1 ≤ U := by
  classical
  have hg := grid35 A B q e K hP hS hA hB P t R weights caps hw hq2 hexp hPe htle hexp1 heR hmult
  let pres := presOf pc35 2 q K half (D.erase 2)
  let sel := selOf 2 pres [5] (qsOf l₃) 3
  have hrs : ∀ i < [2,r].length, Fintype.card (Rc35 A B i) = ([2,r] : List ℕ).getD i 0 := by
    intro i hi
    have hi' : i < 2 := by simpa using hi
    interval_cases i
    · simp [Rc35,Rof,hAr]
    · simp [Rc35,Rof,hBr]
  have hnorm : normR [2,r] [2,r].length = 2*r := by simp [normR,prod_range_succ]
  have hrpos : 0 < r := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (Rc35 A B 1))
    have hBn : B.Nonempty := ⟨w.val, by simpa [Rof] using w.property⟩
    rw [← hBr]
    exact Finset.card_pos.mpr hBn

  have hsel : ∀ i < 3, keep (ctables [2,r] weights caps) i = true →
      activeCount [5] sel i stagePrimes 3 ≤ (capSizes caps).getD i 0 := by
    intro i hi hkeep
    have hh := activeCount_selOf_prefix [2,r] weights caps hg hcap [5] T stagePrimes
      (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃)) 3 hK i hkeep
    exact hh
  have hh := grid_cap_bridge [2,r] weights caps hg (by rw [hw]; change 3 < 2^2; decide) hrs [5] T (qsOf l₃) 3
    hK hq hP' ht hR1 (U - core / (2*r)) 0 (fun M _ => by
      have h := hnum sel hsel M
      rw [hnorm]
      push_cast
      unfold GridChain.totalCost at h
      change (core + exactCapOn (ctables [2,r] weights caps) [5] T 3 sel (range M) (qsOf l₃) 3 delta0) /
        (2*r) ≤ U at h
      rw [add_div] at h
      rw [hw]
      change exactCapOn (ctables [2,r] weights caps) [5] T 3 sel (range M) (qsOf l₃) 3 delta0 / (2*r) ≤ _
      linarith only [h])
  change 1 ≤ coreMass (mCore (Rc35 A B) 2) (D.erase 2) (cls (Rc35 A B) pc35 (cres35 A B) 2 q e K half b) + (U-core/(2*r)) at hh
  linarith only [hh,hc]

end grid
end Inst35
end NDCS



