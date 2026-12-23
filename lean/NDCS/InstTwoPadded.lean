/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
The 5g, 7g and gg routing cases, using safe ordinary dummy-stage padding.
-/
import NDCS.InstTwoAssemble
import NDCS.GridPadTotal

namespace NDCS
namespace InstTwo

open Finset Assembly GridCase GridBridge GridRun GridCert Slice CaseInst InstOne Inst35

theorem padded_numeric (r1 r2 : ℕ) (hr1 : 0<r1) (hr2 : 0<r2)
    (caps : List (Option ℕ)) (big small T : List ℕ) (hsub : ∀ q∈small,q∈big)
    (hnum : ∀ l₃ : List ℕ, L3OK l₃ → ∀ sel : ℕ → ℕ → Bool,
      (∀ i < 3, keep (ctables [r1,r2] [2,2,4] caps) i = true →
        activeCount small sel i stagePrimes 3 ≤ (capSizes caps).getD i 0) →
      ∀ M, (4 + GridChain.totalCost (ctables [r1,r2] [2,2,4] caps) small T 3 sel M
        (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃))) / (r1*r2) ≤ 999/1000) :
    ∀ l₃ : List ℕ, L3OK l₃ → ∀ sel : ℕ → ℕ → Bool,
      (∀ i < 3, keep (ctables [r1,r2] [2,2,4] caps) i = true →
        activeCount big sel i stagePrimes 3 ≤ (capSizes caps).getD i 0) →
      ∀ M, (4 + GridChain.totalCost (ctables [r1,r2] [2,2,4] caps) big T 3 sel M
        (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃))) / (r1*r2) ≤ 999/1000 := by
  intro l₃ h₃ sel hsel
  have hr : 0 < (r1:ℝ)*(r2:ℝ) := mul_pos (Nat.cast_pos.mpr hr1) (Nat.cast_pos.mpr hr2)
  exact GridPad.totalCost_pad _ 3 big small T hsub sel (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃))
    (fun q hq => (qsOf_prime h₃ _ hq).1.two_le) _ hr (999/1000) 4
    (fun pad hcount M => hnum l₃ h₃ pad (fun i hi hk => by rw [hcount i]; exact hsel i hi hk) M)

theorem sliceTwo_direct {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ} (ctx : SliceCtx D a b v)
    (p r : ℕ) (h : TwoCase D b v p r) (hp17 : p<17) (hr17 : r<17)
    (r1 r2 : ℕ) (hr1 : 0<r1) (hr2 : 0<r2)
    (hr1' : r1+2≤p) (hr2' : r2+2≤r)
    (caps : List (Option ℕ)) (T : List ℕ)
    (hcap : ∀ i ∈ capIdx [2,2,4] caps,
       (∏ j∈pmask 2 i, if j=0 then r1 else r2) ≤ (caps.getD i none).getD 0)
    (hnum : ∀ l₃ : List ℕ, L3OK l₃ → ∀ sel : ℕ → ℕ → Bool,
      (∀ i < 3, keep (ctables [r1,r2] [2,2,4] caps) i = true →
        activeCount [p,r] sel i stagePrimes 3 ≤ (capSizes caps).getD i 0) →
      ∀ M, (4 + GridChain.totalCost (ctables [r1,r2] [2,2,4] caps) [p,r] T 3 sel M
        (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃))) / (r1*r2) ≤ 999/1000) : False := by
  classical
  obtain ⟨b',_,hND,hcov,_⟩ := ctx.facts
  obtain ⟨hc1,hc2⟩ := two_copy_bounds ctx h
  have hcp := slice_copy_card ctx (p*r) (range 4) (sliceTag_four D b v)
  rw [card_range] at hcp
  exact allTwo (slice D b v) proj b' (sliceTag D b v) p r h.2.1 h.2.2.1 h.2.2.2.1
    hp17 hr17 r1 r2 hr1 hr2 (by omega) (by omega) hcp hcov hND ctx.one_lt (sliceTag_inj ctx)
    (slice_prime_ge ctx) (slice_small_exp ctx) caps T
    (fun q K hq => hmultTwo ctx h q K hq) hcap hnum

theorem numeric_5g : ∀ l₃ : List ℕ, L3OK l₃ → ∀ sel : ℕ → ℕ → Bool,
      (∀ i < 3, keep (ctables [3,11] [2,2,4] [some 3,none,none]) i = true →
        activeCount [5,13] sel i stagePrimes 3 ≤ (capSizes [some 3,none,none]).getD i 0) →
      ∀ M, (4 + GridChain.totalCost (ctables [3,11] [2,2,4] [some 3,none,none]) [5,13] schedPlain 3 sel M
        (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃))) / ((3:ℝ)*11) ≤ 999/1000 := by
  refine padded_numeric 3 11 (by decide) (by decide) [some 3,none,none] [5,13] [5] schedPlain ?_ ?_
  · intro q hq; simp at hq; simp [hq]
  · intro l₃ h₃ sel hsel M
    have hh := GridChain.total_bound_5g sel hsel l₃ h₃.1 h₃.2 M
    rw [show (↑(3:ℕ):ℝ)*(↑(11:ℕ):ℝ)=33 by norm_num]
    exact hh.trans (by norm_num)

theorem numeric_7g (s : ℕ) (hs : s=11∨s=13) : ∀ l₃ : List ℕ, L3OK l₃ → ∀ sel : ℕ → ℕ → Bool,
      (∀ i < 3, keep (ctables [5,9] [2,2,4] [none,none,none]) i = true →
        activeCount [7,s] sel i stagePrimes 3 ≤ (capSizes [none,none,none]).getD i 0) →
      ∀ M, (4 + GridChain.totalCost (ctables [5,9] [2,2,4] [none,none,none]) [7,s] schedPlain 3 sel M
        (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃))) / ((5:ℝ)*9) ≤ 999/1000 := by
  refine padded_numeric 5 9 (by decide) (by decide) [none,none,none] [7,s] [7] schedPlain ?_ ?_
  · intro q hq; simp at hq; simp [hq]
  · intro l₃ h₃ sel hsel M
    have hh := GridChain.total_bound_7g sel hsel l₃ h₃.1 h₃.2 M
    rw [show (↑(5:ℕ):ℝ)*(↑(9:ℕ):ℝ)=45 by norm_num]
    exact hh.trans (by norm_num)

theorem numeric_gg : ∀ l₃ : List ℕ, L3OK l₃ → ∀ sel : ℕ → ℕ → Bool,
      (∀ i < 3, keep (ctables [9,11] [2,2,4] [none,none,none]) i = true →
        activeCount [11,13] sel i stagePrimes 3 ≤ (capSizes [none,none,none]).getD i 0) →
      ∀ M, (4 + GridChain.totalCost (ctables [9,11] [2,2,4] [none,none,none]) [11,13] schedPlain 3 sel M
        (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃))) / ((9:ℝ)*11) ≤ 999/1000 := by
  refine padded_numeric 9 11 (by decide) (by decide) [none,none,none] [11,13] [] schedPlain (by simp) ?_
  intro l₃ h₃ sel hsel M
  have hh := GridChain.total_bound_gg sel hsel l₃ h₃.1 h₃.2 M
  rw [show (↑(9:ℕ):ℝ)*(↑(11:ℕ):ℝ)=99 by norm_num]
  exact hh.trans (by norm_num)

theorem no_caps (r1 r2 : ℕ) : ∀ i ∈ capIdx [2,2,4] [none,none,none],
    (∏ j∈pmask 2 i, if j=0 then r1 else r2) ≤ (([none,none,none]:List (Option ℕ)).getD i none).getD 0 := by
  intro i hi
  have he : capIdx [2,2,4] [none,none,none] = ∅ := by decide
  rw [he] at hi; exact (notMem_empty _ hi).elim

theorem case_5g {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (h : TwoCase D b v 13 5) : False := by
  refine sliceTwo_swap ctx 13 5 h (by decide) (by decide) 3 11 (by decide) (by decide)
    (by decide) (by decide) [some 3,none,none] schedPlain ?_ ?_
  · intro i hi
    have he : capIdx [2,2,4] [some 3,none,none] = {0} := by decide
    rw [he] at hi
    have hi0 := Finset.mem_singleton.mp hi
    subst i; decide
  · exact numeric_5g

theorem case_7g {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ} {p r : ℕ}
    (ctx : SliceCtx D a b v)
    (hs : (p=7 ∧ (r=11∨r=13)) ∨ (r=7 ∧ (p=11∨p=13))) (h : TwoCase D b v p r) : False := by
  rcases hs with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · exact sliceTwo_direct ctx 7 11 h (by decide) (by decide) 5 9 (by decide) (by decide)
      (by decide) (by decide) [none,none,none] schedPlain (no_caps 5 9) (numeric_7g 11 (by decide))
  · exact sliceTwo_direct ctx 7 13 h (by decide) (by decide) 5 9 (by decide) (by decide)
      (by decide) (by decide) [none,none,none] schedPlain (no_caps 5 9) (numeric_7g 13 (by decide))
  · exact sliceTwo_swap ctx 11 7 h (by decide) (by decide) 5 9 (by decide) (by decide)
      (by decide) (by decide) [none,none,none] schedPlain (no_caps 5 9) (numeric_7g 11 (by decide))
  · exact sliceTwo_swap ctx 13 7 h (by decide) (by decide) 5 9 (by decide) (by decide)
      (by decide) (by decide) [none,none,none] schedPlain (no_caps 5 9) (numeric_7g 13 (by decide))

theorem case_gg {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ} {p r : ℕ}
    (ctx : SliceCtx D a b v) (hp : p=11∨p=13) (hr : r=11∨r=13) (h : TwoCase D b v p r) : False := by
  rcases hp with rfl|rfl <;> rcases hr with rfl|rfl
  · exact h.2.2.2.1 rfl
  · exact sliceTwo_direct ctx 11 13 h (by decide) (by decide) 9 11 (by decide) (by decide)
      (by decide) (by decide) [none,none,none] schedPlain (no_caps 9 11) numeric_gg
  · exact sliceTwo_swap ctx 13 11 h (by decide) (by decide) 9 11 (by decide) (by decide)
      (by decide) (by decide) [none,none,none] schedPlain (no_caps 9 11) numeric_gg
  · exact h.2.2.2.1 rfl

end InstTwo
end NDCS


