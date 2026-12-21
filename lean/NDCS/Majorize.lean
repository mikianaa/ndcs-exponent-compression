/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 4.2: replacing independent variables one at a time

The dyadic majorization of the paper replaces each `1 + X_i` by `2^{Y_i}`, one coordinate at a time,
using that the cost is separately convex and nondecreasing in every coordinate. This file gives the
general form: an expectation `Ex` over independent coordinates, and the statement that if every
one-dimensional comparison holds for all convex nondecreasing functions on a box, then it holds for
every function that is separately convex and nondecreasing on the box.

`Ex π B val K f v` is the expectation of `f` when the coordinates `0, …, K-1` of the vector `v` are
replaced by independent values `val i b` taken with probability `π i b` for `b < B i`.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NDCS

open Finset

/-- Expectation over the independent coordinates `0, …, K-1`. -/
def Ex (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ) :
    ℕ → ((ℕ → ℝ) → ℝ) → (ℕ → ℝ) → ℝ
  | 0, f, v => f v
  | K + 1, f, v => ∑ b ∈ range (B K), π K b * Ex π B val K f (Function.update v K (val K b))

/-- `F` lies below its chords and is nondecreasing on `[lo, hi]`. -/
def ChordMono (F : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  (∀ a x b, lo ≤ a → a ≤ x → x ≤ b → b ≤ hi → a < b →
      F x ≤ F a + (x - a) / (b - a) * (F b - F a)) ∧
    (∀ a b, lo ≤ a → a ≤ b → b ≤ hi → F a ≤ F b)

theorem chordMono_const (C lo hi : ℝ) : ChordMono (fun _ => C) lo hi :=
  ⟨fun a x b _ _ _ _ _ => by simp, fun _ _ _ _ _ => le_rfl⟩

/-- `ChordMono` is closed under nonnegative combinations. -/
theorem chordMono_sum {β : Type*} (S : Finset β) (w : β → ℝ) (hw : ∀ b ∈ S, 0 ≤ w b)
    (F : β → ℝ → ℝ) (lo hi : ℝ) (hF : ∀ b ∈ S, ChordMono (F b) lo hi) :
    ChordMono (fun x => ∑ b ∈ S, w b * F b x) lo hi := by
  constructor
  · intro a x c ha hax hxc hc hac
    have : ∀ b ∈ S, w b * F b x
        ≤ w b * F b a + (x - a) / (c - a) * (w b * F b c - w b * F b a) := by
      intro b hb
      have h := mul_le_mul_of_nonneg_left ((hF b hb).1 a x c ha hax hxc hc hac) (hw b hb)
      linarith
    calc ∑ b ∈ S, w b * F b x
        ≤ ∑ b ∈ S, (w b * F b a + (x - a) / (c - a) * (w b * F b c - w b * F b a)) :=
          sum_le_sum this
      _ = ∑ b ∈ S, w b * F b a + (x - a) / (c - a)
            * (∑ b ∈ S, w b * F b c - ∑ b ∈ S, w b * F b a) := by
          rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
  · intro a c ha hac hc
    exact sum_le_sum (fun b hb => mul_le_mul_of_nonneg_left ((hF b hb).2 a c ha hac hc) (hw b hb))

/-- The box `1 ≤ v i ≤ M i`. -/
def InBox (M : ℕ → ℝ) (v : ℕ → ℝ) : Prop := ∀ i, 1 ≤ v i ∧ v i ≤ M i

theorem inBox_update {M : ℕ → ℝ} {v : ℕ → ℝ} (hv : InBox M v) (i : ℕ) {x : ℝ}
    (hx : 1 ≤ x ∧ x ≤ M i) : InBox M (Function.update v i x) := by
  intro j
  by_cases h : j = i
  · subst h; simpa using hx
  · simpa [Function.update_of_ne h] using hv j

section ex

variable (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ)

/-- `Ex` is linear. -/
theorem Ex_sum {β : Type*} (S : Finset β) (w : β → ℝ) (f : β → (ℕ → ℝ) → ℝ) :
    ∀ K v, Ex π B val K (fun v' => ∑ b ∈ S, w b * f b v') v = ∑ b ∈ S, w b * Ex π B val K (f b) v
  | 0, v => rfl
  | K + 1, v => by
    simp only [Ex, Ex_sum S w f K, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro c _
    ring

/-- Updating a coordinate not yet integrated commutes with `Ex`. -/
theorem Ex_update (g : (ℕ → ℝ) → ℝ) (i : ℕ) (c : ℝ) :
    ∀ K, K ≤ i → ∀ v, Ex π B val K g (Function.update v i c)
      = Ex π B val K (fun v' => g (Function.update v' i c)) v
  | 0, _, v => rfl
  | K + 1, hK, v => by
    simp only [Ex]
    apply sum_congr rfl
    intro b _
    rw [Function.update_comm (show i ≠ K by omega), Ex_update g i c K (by omega)]

variable (M : ℕ → ℝ)

/-- `Ex` is monotone on the box. -/
theorem Ex_mono (hπ : ∀ K, ∀ b ∈ range (B K), 0 ≤ π K b)
    (hval : ∀ K, ∀ b ∈ range (B K), 1 ≤ val K b ∧ val K b ≤ M K) :
    ∀ K (f g : (ℕ → ℝ) → ℝ), (∀ v, InBox M v → f v ≤ g v) →
      ∀ v, InBox M v → Ex π B val K f v ≤ Ex π B val K g v
  | 0, f, g, hfg, v, hv => hfg v hv
  | K + 1, f, g, hfg, v, hv => by
    simp only [Ex]
    apply sum_le_sum
    intro b hb
    exact mul_le_mul_of_nonneg_left
      (Ex_mono hπ hval K f g hfg _ (inBox_update hv K (hval K b hb))) (hπ K b hb)

/-- Integrating coordinate `K` innermost. -/
theorem Ex_succ (g : (ℕ → ℝ) → ℝ) (K : ℕ) (v : ℕ → ℝ) :
    Ex π B val (K + 1) g v
      = Ex π B val K (fun v' => ∑ b ∈ range (B K), π K b * g (Function.update v' K (val K b))) v := by
  rw [Ex_sum]
  simp only [Ex]
  apply sum_congr rfl
  intro b _
  rw [Ex_update π B val g K (val K b) K le_rfl]

end ex

/-- **Replacing independent coordinates one at a time.** Suppose that for each coordinate `i` the
law `(πX i, valX i)` is dominated by `(πY i, valY i)` for every function that lies below its chords and
is nondecreasing on `[1, M i]`. Then the same comparison holds for the joint expectation of any `g` that
is separately below its chords and nondecreasing on the box. -/
theorem majorize (M : ℕ → ℝ)
    (πX : ℕ → ℕ → ℝ) (BX : ℕ → ℕ) (valX : ℕ → ℕ → ℝ)
    (πY : ℕ → ℕ → ℝ) (BY : ℕ → ℕ) (valY : ℕ → ℕ → ℝ)
    (hπX : ∀ K, ∀ b ∈ range (BX K), 0 ≤ πX K b)
    (hπY : ∀ K, ∀ b ∈ range (BY K), 0 ≤ πY K b)
    (hvalX : ∀ K, ∀ b ∈ range (BX K), 1 ≤ valX K b ∧ valX K b ≤ M K)
    (hvalY : ∀ K, ∀ b ∈ range (BY K), 1 ≤ valY K b ∧ valY K b ≤ M K)
    (hcmp : ∀ K (F : ℝ → ℝ), ChordMono F 1 (M K) →
      ∑ b ∈ range (BX K), πX K b * F (valX K b) ≤ ∑ b ∈ range (BY K), πY K b * F (valY K b)) :
    ∀ K (g : (ℕ → ℝ) → ℝ), (∀ i v, InBox M v → ChordMono (fun x => g (Function.update v i x)) 1 (M i)) →
      ∀ v, InBox M v → Ex πX BX valX K g v ≤ Ex πY BY valY K g v
  | 0, g, _, v, _ => le_rfl
  | K + 1, g, hg, v, hv => by
    rw [Ex_succ, Ex_succ]
    set hY : (ℕ → ℝ) → ℝ :=
      fun v' => ∑ b ∈ range (BY K), πY K b * g (Function.update v' K (valY K b))
    -- first the last coordinate, pointwise
    have h1 : Ex πX BX valX K
          (fun v' => ∑ b ∈ range (BX K), πX K b * g (Function.update v' K (valX K b))) v
        ≤ Ex πX BX valX K hY v := by
      apply Ex_mono πX BX valX M hπX hvalX K _ _ _ v hv
      intro v' hv'
      exact hcmp K (fun x => g (Function.update v' K x)) (hg K v' hv')
    -- then the remaining coordinates, by induction
    have hYg : ∀ i v', InBox M v' → ChordMono (fun x => hY (Function.update v' i x)) 1 (M i) := by
      intro i v' hv'
      by_cases hi : i = K
      · subst hi
        simp only [hY, Function.update_idem]
        exact chordMono_const _ _ _
      · have : (fun x => hY (Function.update v' i x))
            = fun x => ∑ b ∈ range (BY K), πY K b
                * g (Function.update (Function.update v' K (valY K b)) i x) := by
          funext x
          simp only [hY]
          apply sum_congr rfl
          intro b _
          rw [Function.update_comm (Ne.symm hi)]
        rw [this]
        exact chordMono_sum _ _ (hπY K) _ _ _
          (fun b hb => hg i _ (inBox_update hv' K (hvalY K b hb)))
    exact h1.trans (majorize M πX BX valX πY BY valY hπX hπY hvalX hvalY hcmp K hY hYg v hv)

end NDCS
