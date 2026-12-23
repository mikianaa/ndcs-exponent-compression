/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
The actual eight 35a/35c contradiction fields.
-/
import NDCS.Inst35All

namespace NDCS
namespace Inst35

open Finset Assembly GridCase GridBridge GridRun GridCert Slice CaseInst InstOne

theorem all35a (D : Finset ℕ) (a b : ℕ → ℤ) (hP : ParityCtx D a b) (hcase : C35a D)
    (caps : List (Option ℕ))
    (hcap : ∀ q K, Stages35 D q K → ∀ i ∈ capIdx [1,2,2] caps,
      (presOf pc35 2 q K half (D.erase 2) (pmask 2 i)).card ≤ (caps.getD i none).getD 0)
    (hnum : ∀ l₃ : List ℕ, L3OK l₃ → ∀ sel : ℕ → ℕ → Bool,
      (∀ i < 3, keep (ctables [2,3] [1,2,2] caps) i = true →
        activeCount [5] sel i stagePrimes 3 ≤ (capSizes caps).getD i 0) →
      ∀ M, ((0:ℝ) + GridChain.totalCost (ctables [2,3] [1,2,2] caps) [5] schedAb 3 sel M
        (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃))) / 6 ≤ 999/1000) : False := by
  refine all35 D a b hP (Rfive b) subset_rfl 3 (Rfive_card hP hcase.1) (by decide)
    [1,2,2] caps rfl schedAb 0 (fun q K hS => hmult35a hP hcase.1 hS) hcap ?_ ?_
  · intro q e K _ _ hS
    have he := coreMass_of_empty (Rc35 (Rthree b) (Rfive b)) (D.erase 2)
      (cls (Rc35 (Rthree b) (Rfive b)) pc35 (cres35 (Rthree b) (Rfive b)) 2 q e K half b)
      (coreCov_35a_empty hP hcase q e K hS (Rfive b) subset_rfl)
    rw [he,zero_div]
  · intro l₃ h₃ sel hsel M
    have h := hnum l₃ h₃ sel hsel M
    rw [show (2:ℝ)*(↑(3:ℕ):ℝ)=6 by norm_num]
    exact h

theorem all35c_biggrid (D : Finset ℕ) (a b : ℕ → ℤ) (hP : ParityCtx D a b) (hcase : C35c D b)
    (caps : List (Option ℕ))
    (hcap : ∀ q K, Stages35 D q K → ∀ i ∈ capIdx [0,2,2] caps,
      (presOf pc35 2 q K half (D.erase 2) (pmask 2 i)).card ≤ (caps.getD i none).getD 0)
    (hnum : ∀ l₃ : List ℕ, L3OK l₃ → ∀ sel : ℕ → ℕ → Bool,
      (∀ i < 3, keep (ctables [2,3] [0,2,2] caps) i = true →
        activeCount [5] sel i stagePrimes 3 ≤ (capSizes caps).getD i 0) →
      ∀ M, ((2:ℝ) + GridChain.totalCost (ctables [2,3] [0,2,2] caps) [5] schedC 3 sel M
        (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃))) / 6 ≤ 999/1000) : False := by
  refine all35 D a b hP (Rfive b) subset_rfl 3 (Rfive_card hP hcase.1) (by decide)
    [0,2,2] caps rfl schedC 2 (fun q K hS => hmult35c hP hcase hS) hcap ?_ ?_
  · intro q e K _ _ hS
    have h := coreMass_of_digit (Rthree b) (Rfive b) (D.erase 2)
      (cls (Rc35 (Rthree b) (Rfive b)) pc35 (cres35 (Rthree b) (Rfive b)) 2 q e K half b)
      (digit b 5 15) (coreCov_35c_digit hP hcase q e K hS (Rfive b) subset_rfl)
    rw [Rfive_card hP hcase.1] at h
    exact h.trans (by norm_num)
  · intro l₃ h₃ sel hsel M
    have h := hnum l₃ h₃ sel hsel M
    rw [show (2:ℝ)*(↑(3:ℕ):ℝ)=6 by norm_num]
    exact h

theorem case_35c2 (D : Finset ℕ) (a b : ℕ → ℤ) (hP : ParityCtx D a b) (hcase : C35c D b)
    (hb : 2 ≤ (alone D 5).card) : False := by
  refine all35 D a b hP (RfiveSmall b) (RfiveSmall_sub b) 2 (RfiveSmall_card hP hcase) (by decide)
    [0,2,2] [none,some 2,some 2] rfl schedC 0 (fun q K hS => hmult35c hP hcase hS)
    (fun q K hS => caps_35c2 hP hcase hb hS) ?_ ?_
  · intro q e K _ _ hS
    have he := coreMass_of_empty (Rc35 (Rthree b) (RfiveSmall b)) (D.erase 2)
      (cls (Rc35 (Rthree b) (RfiveSmall b)) pc35 (cres35 (Rthree b) (RfiveSmall b)) 2 q e K half b) (by
        intro ω hc
        have h := coreCov_35c_digit hP hcase q e K hS (RfiveSmall b) (RfiveSmall_sub b) ω hc
        have hm : ω.2.val ∈ RfiveSmall b := by simpa [Rof] using ω.2.property
        rw [h] at hm
        exact (mem_erase.mp hm).1 rfl)
    rw [he,zero_div]
  · intro l₃ h₃ sel hsel M
    have h := GridChain.total_bound_35c2 sel hsel l₃ h₃.1 h₃.2 M
    rw [show (2:ℝ)*(↑(2:ℕ):ℝ)=4 by norm_num]
    exact h.trans (by norm_num)

theorem case_35a0 (D : Finset ℕ) (a b : ℕ → ℤ) (hP : ParityCtx D a b) (hcase : C35a D)
    (hc : 6 ≤ (alone D 15).card) : False := by
  refine all35a D a b hP hcase [some 0,some 0,some 6] (fun q K hS => caps_35a0 hP hcase hc hS) ?_
  intro l₃ h₃ sel hsel M
  exact (GridChain.total_bound_35a0 sel hsel l₃ h₃.1 h₃.2 M).trans (by norm_num)

theorem case_35a1 (D : Finset ℕ) (a b : ℕ → ℤ) (hP : ParityCtx D a b) (hcase : C35a D)
    (hc : (alone D 15).card = 5) : False := by
  refine all35a D a b hP hcase [some 0,some 1,some 5] (fun q K hS => caps_35a1 hP hcase hc hS) ?_
  intro l₃ h₃ sel hsel M
  exact (GridChain.total_bound_35a1 sel hsel l₃ h₃.1 h₃.2 M).trans (by norm_num)

theorem case_35a2 (D : Finset ℕ) (a b : ℕ → ℤ) (hP : ParityCtx D a b) (hcase : C35a D)
    (hc : (alone D 15).card = 4) : False := by
  refine all35a D a b hP hcase [some 1,some 2,some 4] (fun q K hS => caps_35a2 hP hcase hc hS) ?_
  intro l₃ h₃ sel hsel M
  exact (GridChain.total_bound_35a2 sel hsel l₃ h₃.1 h₃.2 M).trans (by norm_num)

theorem case_35a3 (D : Finset ℕ) (a b : ℕ → ℤ) (hP : ParityCtx D a b) (hcase : C35a D)
    (hc : (alone D 15).card = 3) : False := by
  refine all35a D a b hP hcase [some 1,some 3,some 3] (fun q K hS => caps_35a3 hP hcase hc hS) ?_
  intro l₃ h₃ sel hsel M
  exact (GridChain.total_bound_35a3 sel hsel l₃ h₃.1 h₃.2 M).trans (by norm_num)

theorem case_35a4 (D : Finset ℕ) (a b : ℕ → ℤ) (hP : ParityCtx D a b) (hcase : C35a D)
    (hc : (alone D 15).card ≤ 2) : False := by
  refine all35a D a b hP hcase [some 2,some 3,some 2] (fun q K hS => caps_35a4 hP hcase hc hS) ?_
  intro l₃ h₃ sel hsel M
  exact (GridChain.total_bound_35a4 sel hsel l₃ h₃.1 h₃.2 M).trans (by norm_num)

theorem case_35c0 (D : Finset ℕ) (a b : ℕ → ℤ) (hP : ParityCtx D a b) (hcase : C35c D b)
    (hc : (alone D 5).card = 0) : False := by
  refine all35c_biggrid D a b hP hcase [none,some 0,some 4] (fun q K hS => caps_35c0 hP hcase hc hS) ?_
  intro l₃ h₃ sel hsel M
  exact (GridChain.total_bound_35c0 sel hsel l₃ h₃.1 h₃.2 M).trans (by norm_num)

theorem case_35c1 (D : Finset ℕ) (a b : ℕ → ℤ) (hP : ParityCtx D a b) (hcase : C35c D b)
    (hc : (alone D 5).card = 1) : False := by
  refine all35c_biggrid D a b hP hcase [none,some 1,some 3] (fun q K hS => caps_35c1 hP hcase hc hS) ?_
  intro l₃ h₃ sel hsel M
  exact (GridChain.total_bound_35c1 sel hsel l₃ h₃.1 h₃.2 M).trans (by norm_num)

end Inst35
end NDCS

