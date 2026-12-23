/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
The 57 and 511 actual routing cases.
-/
import NDCS.InstTwoAll

namespace NDCS
namespace InstTwo

open Finset Assembly GridCase GridBridge GridRun GridCert Slice CaseInst InstOne Inst35

theorem two_mult_symm (p r m : ℕ) :
    (if cS (pcTwo p r) 2 m = ∅ then 1 else multOf 2 [2,2,4] (cS (pcTwo p r) 2 m)) =
    (if cS (pcTwo r p) 2 m = ∅ then 1 else multOf 2 [2,2,4] (cS (pcTwo r p) 2 m)) := by
  rw [cSTwo_eq,cSTwo_eq]
  by_cases hp : p∣m <;> by_cases hr : r∣m <;> simp only [hp,hr,if_true,if_false] <;> decide

theorem sliceTwo_swap {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ} (ctx : SliceCtx D a b v)
    (p r : ℕ) (h : TwoCase D b v p r) (hp17 : p<17) (hr17 : r<17)
    (r1 r2 : ℕ) (hr1 : 0<r1) (hr2 : 0<r2)
    (hr1' : r1+2≤r) (hr2' : r2+2≤p)
    (caps : List (Option ℕ)) (T : List ℕ)
    (hcap : ∀ i ∈ capIdx [2,2,4] caps,
       (∏ j∈pmask 2 i, if j=0 then r1 else r2) ≤ (caps.getD i none).getD 0)
    (hnum : ∀ l₃ : List ℕ, L3OK l₃ → ∀ sel : ℕ → ℕ → Bool,
      (∀ i < 3, keep (ctables [r1,r2] [2,2,4] caps) i = true →
        activeCount [r,p] sel i stagePrimes 3 ≤ (capSizes caps).getD i 0) →
      ∀ M, (4 + GridChain.totalCost (ctables [r1,r2] [2,2,4] caps) [r,p] T 3 sel M
        (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃))) / (r1*r2) ≤ 999/1000) : False := by
  classical
  obtain ⟨b',_,hND,hcov,_⟩ := ctx.facts
  obtain ⟨hc1,hc2⟩ := two_copy_bounds ctx h
  have hcp := slice_copy_card ctx (r*p) (range 4) (sliceTag_four D b v)
  rw [card_range] at hcp
  exact allTwo (slice D b v) proj b' (sliceTag D b v) r p h.2.2.1 h.2.1 h.2.2.2.1.symm
    hr17 hp17 r1 r2 hr1 hr2 (by omega) (by omega) hcp hcov hND ctx.one_lt (sliceTag_inj ctx)
    (slice_prime_ge ctx) (slice_small_exp ctx) caps T
    (by
      intro q K hq k hk m
      have hh := hmultTwo ctx h q K (fun i hi => ⟨(hq i hi).2,(hq i hi).1⟩) k hk m
      rwa [two_mult_symm] at hh)
    hcap hnum

theorem case_57 {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (h : TwoCase D b v 7 5) : False := by
  refine sliceTwo_swap ctx 7 5 h (by decide) (by decide) 3 5 (by decide) (by decide)
    (by decide) (by decide) [some 3,some 5,some 15] schedPlain ?_ ?_
  · intro i hi
    have hi3 : i < 3 := mem_range.mp (capIdx_sub [2,2,4] _ hi)
    interval_cases i <;> decide
  · intro l₃ h₃ sel hsel M
    have hh := GridChain.total_bound_57 sel hsel l₃ h₃.1 h₃.2 M
    rw [show (↑(3:ℕ):ℝ)*(↑(5:ℕ):ℝ) = 15 by norm_num]
    refine le_trans hh ?_
    change _ ≤ (999 : ℝ)/1000
    norm_num

theorem case_511 {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (h : TwoCase D b v 11 5) : False := by
  refine sliceTwo_swap ctx 11 5 h (by decide) (by decide) 3 9 (by decide) (by decide)
    (by decide) (by decide) [none,none,none] schedPlain ?_ ?_
  · intro i hi
    have he : capIdx [2,2,4] [none,none,none] = ∅ := by decide
    rw [he] at hi; exact (notMem_empty _ hi).elim
  · intro l₃ h₃ sel hsel M
    have hh := GridChain.total_bound_511 sel hsel l₃ h₃.1 h₃.2 M
    rw [show (↑(3:ℕ):ℝ)*(↑(9:ℕ):ℝ) = 27 by norm_num]
    refine le_trans hh ?_
    change _ ≤ (999 : ℝ)/1000
    norm_num

end InstTwo
end NDCS



