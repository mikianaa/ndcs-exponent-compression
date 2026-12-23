/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 5 (`eq:sat`): the exchange argument over all positions

The paper (Section 5, "One small centre"): *For each stage minimize the expected deduction by
putting the `|Q|` most probable previous positions in `Q`, or all positions if fewer. This follows
by conditioning on all but two positions and exchanging the outcomes with exactly one success. The
calculation checks that the first `|Q|` positions suffice.*

`NDCS/GridSatDeduction.lean` proves the exchange of two positions (`GridSat.exchange_two`). This
file iterates it (link (a) of that file) and connects the result to the exact deduction
`GridSat.satDed` that the program `GridSat.satGo` bounds.

## Main results

* `pexp g L`: for independent binary positions `L = [(a₁, b₁), …]` (success probability `aᵢ`, and
  `bᵢ = true` iff the position lies in `Q`), the expectation of `g(i, j)` where `i` (resp. `j`)
  counts the successes in `Q` (resp. outside `Q`).
* `pexp_tgt_le` (**the iterated exchange**): if `g (i+1) j ≤ g i (j+1)` (`Shift g`), then for any
  assignment `L` with at most `c` positions in `Q`, whose first `c` positions are at least as probable
  as every later one, `pexp g (tgt c ps) ≤ pexp g L`, where `tgt c ps` puts exactly the first `c`
  positions into `Q`. No monotonicity of `g` is needed: moving a success out of `Q` never lowers `g`.
* `pexp_eq_sum`: `pexp g L = ∑_{i,j<N} Pr(i) Pr(j) g i j` with the convolution laws
  `lawB` (`CertStep.conv` of `CertStep.binPt`) of the positions in and outside `Q`, for any `N` above
  the number of positions.
* `sum_le_pexp`: the truncated sum `∑_{i,j<n} lawB(first c) i · lawB(rest) j · g i j` (the shape of
  `GridSat.dedAt`) is at most `pexp g L` for every admissible `L`, when `g ≥ 0`.
* `qDed` and `satDed_le_qDed` (**the program form**): `qDed … inQ` is the exact deduction of
  `eq:sat` with the true set `Q` (`inQ q`): at every non-skipped stage `q ∉ Q`,
  `E[cmin(i, j)] / d` with `i`, `j` the binary successes of the previous non-skipped stages in and
  outside `Q`. If every stage of `Q` is excluded (`ExclOK`), at most `cap` stages are in `Q`, and the
  first `cap` non-skipped stages are the most probable ones, then
  `GridSat.satDed … excl qs k 0 δ₀ δ₀ ≤ qDed … inQ qs k []`: the program's deduction, computed
  with the first `cap` stages in `Q`, is below the true one.
* `probsOK_of_mostProbable`: the kernel check `GridSat.mostProbable cap (stageXY …)` (proved in
  `NDCS/GridSat5f.lean`, …) gives the real hypothesis used here.
-/
import NDCS.GridSatDeduction

namespace NDCS

namespace SatInst

open Finset CertStep GridCert

/-! ### Expectations over independent binary positions -/

/-- Shift the counts of `g`: a success in `Q` (`true`) or outside `Q` (`false`). -/
def sh : Bool → (ℕ → ℕ → ℝ) → (ℕ → ℕ → ℝ)
  | true, g => fun i j => g (i + 1) j
  | false, g => fun i j => g i (j + 1)

theorem sh_comm (b b' : Bool) (g : ℕ → ℕ → ℝ) : sh b (sh b' g) = sh b' (sh b g) := by
  cases b <;> cases b' <;> rfl

/-- `pexp g L`: the expectation of `g(i, j)` for independent positions `(a, b) ∈ L` (success
probability `a`), where `i` counts the successes at positions with `b = true` (in `Q`) and `j` the
others. -/
noncomputable def pexp : (ℕ → ℕ → ℝ) → List (ℝ × Bool) → ℝ
  | g, [] => g 0 0
  | g, (a, b) :: L => (1 - a) * pexp g L + a * pexp (sh b g) L

theorem pexp_cons (g : ℕ → ℕ → ℝ) (a : ℝ) (b : Bool) (L : List (ℝ × Bool)) :
    pexp g ((a, b) :: L) = (1 - a) * pexp g L + a * pexp (sh b g) L := rfl

/-- The deduction decreases when a success moves into `Q`. -/
def Shift (g : ℕ → ℕ → ℝ) : Prop := ∀ i j, g (i + 1) j ≤ g i (j + 1)

/-- All probabilities lie in `[0, 1]`. -/
def Probs (L : List (ℝ × Bool)) : Prop := ∀ x ∈ L, 0 ≤ x.1 ∧ x.1 ≤ 1

theorem shift_sh {g : ℕ → ℕ → ℝ} (hg : Shift g) (b : Bool) : Shift (sh b g) := by
  cases b <;> intro i j <;> exact hg _ _

theorem probs_cons {x : ℝ × Bool} {L : List (ℝ × Bool)} (h : Probs (x :: L)) :
    (0 ≤ x.1 ∧ x.1 ≤ 1) ∧ Probs L :=
  ⟨h x (List.mem_cons_self ..), fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem pexp_mono : ∀ (L : List (ℝ × Bool)), Probs L → ∀ (g g' : ℕ → ℕ → ℝ),
    (∀ i j, g i j ≤ g' i j) → pexp g L ≤ pexp g' L
  | [], _, _, _, h => h 0 0
  | (a, b) :: L, hL, g, g', h => by
    obtain ⟨⟨h0, h1⟩, hL'⟩ := probs_cons hL
    have e1 := pexp_mono L hL' g g' h
    have e2 := pexp_mono L hL' (sh b g) (sh b g') (by cases b <;> intro i j <;> exact h _ _)
    rw [pexp_cons, pexp_cons]
    have : 0 ≤ 1 - a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left e1 this, mul_le_mul_of_nonneg_left e2 h0]

theorem pexp_nonneg (L : List (ℝ × Bool)) (hL : Probs L) (g : ℕ → ℕ → ℝ) (hg : ∀ i j, 0 ≤ g i j) :
    0 ≤ pexp g L := by
  have h := pexp_mono L hL (fun _ _ => 0) g hg
  have h0 : ∀ L' : List (ℝ × Bool), pexp (fun _ _ => 0) L' = 0 := by
    intro L'
    induction L' with
    | nil => rfl
    | cons x L' ih =>
      obtain ⟨a, b⟩ := x
      rw [pexp_cons]
      have : sh b (fun _ _ => (0 : ℝ)) = fun _ _ => 0 := by cases b <;> rfl
      rw [this, ih]; ring
  rw [h0] at h; exact h

theorem pexp_swap (g : ℕ → ℕ → ℝ) (x y : ℝ × Bool) (L : List (ℝ × Bool)) :
    pexp g (x :: y :: L) = pexp g (y :: x :: L) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  rw [pexp_cons, pexp_cons, pexp_cons, pexp_cons, pexp_cons, pexp_cons, sh_comm b b' g]
  ring

/-- `pexp` does not depend on the order of the positions. -/
theorem pexp_perm {L L' : List (ℝ × Bool)} (h : L.Perm L') : ∀ g, pexp g L = pexp g L' := by
  induction h with
  | nil => intro g; rfl
  | cons x _ ih =>
    intro g
    obtain ⟨a, b⟩ := x
    rw [pexp_cons, pexp_cons, ih, ih]
  | swap x y L => intro g; exact pexp_swap g y x L
  | trans _ _ ih1 ih2 => intro g; rw [ih1, ih2]

/-- Moving one position into `Q` does not increase the expectation. -/
theorem pexp_flip (g : ℕ → ℕ → ℝ) (hg : Shift g) (a : ℝ) (ha : 0 ≤ a) (L : List (ℝ × Bool))
    (hL : Probs L) : pexp g ((a, true) :: L) ≤ pexp g ((a, false) :: L) := by
  rw [pexp_cons, pexp_cons]
  have := pexp_mono L hL (sh true g) (sh false g) (fun i j => hg i j)
  nlinarith

/-- **The exchange of two adjacent positions** (`GridSat.exchange_two` for `pexp`). -/
theorem pexp_exchange (g : ℕ → ℕ → ℝ) (hg : Shift g) (a a' : ℝ) (ha : a' ≤ a) (_ha0 : 0 ≤ a')
    (L : List (ℝ × Bool)) (hL : Probs L) :
    pexp g ((a, true) :: (a', false) :: L) ≤ pexp g ((a, false) :: (a', true) :: L) := by
  rw [pexp_cons, pexp_cons, pexp_cons, pexp_cons, pexp_cons, pexp_cons, sh_comm false true g]
  have hm := pexp_mono L hL (sh true g) (sh false g) (fun i j => hg i j)
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hm)]

/-- Prepending a common position preserves a comparison that holds for every `Shift` function. -/
theorem pexp_prepend (x : ℝ × Bool) (hx : 0 ≤ x.1 ∧ x.1 ≤ 1) (a : ℝ) (R R' : List (ℝ × Bool))
    (h : ∀ g, Shift g → pexp g ((a, true) :: R') ≤ pexp g ((a, false) :: R)) :
    ∀ g, Shift g → pexp g ((a, true) :: x :: R') ≤ pexp g ((a, false) :: x :: R) := by
  intro g hg
  rw [pexp_swap g (a, true) x R', pexp_swap g (a, false) x R]
  obtain ⟨c, b⟩ := x
  rw [pexp_cons g c b ((a, true) :: R'), pexp_cons g c b ((a, false) :: R)]
  have e1 := h g hg
  have e2 := h (sh b g) (shift_sh hg b)
  have h1 : 0 ≤ 1 - c := by linarith [hx.2]
  nlinarith [mul_le_mul_of_nonneg_left e1 h1, mul_le_mul_of_nonneg_left e2 hx.1]

/-! ### Counting the positions in `Q` -/

/-- The number of positions in `Q`. -/
def ntrue : List (ℝ × Bool) → ℕ
  | [] => 0
  | (_, b) :: L => (if b then 1 else 0) + ntrue L

theorem ntrue_append : ∀ L L' : List (ℝ × Bool), ntrue (L ++ L') = ntrue L + ntrue L'
  | [], _ => by simp [ntrue]
  | (a, b) :: L, L' => by
    simp only [List.cons_append, ntrue, ntrue_append L L']; omega

theorem ntrue_le_length : ∀ L : List (ℝ × Bool), ntrue L ≤ L.length
  | [] => le_rfl
  | (a, b) :: L => by
    have := ntrue_le_length L
    simp only [ntrue, List.length_cons]; split_ifs <;> omega

/-- Take the first position in `Q` out of `Q`. -/
def flipFirst : List (ℝ × Bool) → List (ℝ × Bool)
  | [] => []
  | (a, true) :: L => (a, false) :: L
  | (a, false) :: L => (a, false) :: flipFirst L

theorem flipFirst_fst : ∀ L : List (ℝ × Bool), (flipFirst L).map Prod.fst = L.map Prod.fst
  | [] => rfl
  | (a, true) :: L => rfl
  | (a, false) :: L => by simp only [flipFirst, List.map_cons, flipFirst_fst L]

theorem ntrue_flipFirst : ∀ L : List (ℝ × Bool), 0 < ntrue L → ntrue (flipFirst L) + 1 = ntrue L
  | [], h => by simp [ntrue] at h
  | (a, true) :: L, _ => by simp [flipFirst, ntrue]; omega
  | (a, false) :: L, h => by
    simp only [flipFirst, ntrue, Bool.false_eq_true, if_false, zero_add] at h ⊢
    exact ntrue_flipFirst L h

theorem mem_flipFirst : ∀ (L : List (ℝ × Bool)) (x : ℝ × Bool), x ∈ flipFirst L →
    ∃ y ∈ L, y.1 = x.1
  | [], x, h => by simp [flipFirst] at h
  | (a, true) :: L, x, h => by
    simp only [flipFirst, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨(a, true), List.mem_cons_self .., rfl⟩
    · exact ⟨x, List.mem_cons_of_mem _ h, rfl⟩
  | (a, false) :: L, x, h => by
    simp only [flipFirst, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨(a, false), List.mem_cons_self .., rfl⟩
    · obtain ⟨y, hy, e⟩ := mem_flipFirst L x h
      exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

theorem probs_flipFirst (L : List (ℝ × Bool)) (hL : Probs L) : Probs (flipFirst L) := by
  intro x hx
  obtain ⟨y, hy, e⟩ := mem_flipFirst L x hx
  rw [← e]; exact hL y hy

/-- A less probable position in `Q` behind the position `a` can be exchanged with it. -/
theorem flip_core (a : ℝ) : ∀ (R : List (ℝ × Bool)), Probs R → (∀ x ∈ R, x.1 ≤ a) →
    0 < ntrue R → ∀ g, Shift g → pexp g ((a, true) :: flipFirst R) ≤ pexp g ((a, false) :: R)
  | [], _, _, h, _, _ => by simp [ntrue] at h
  | (c, true) :: R, hR, ha, _, g, hg => by
    obtain ⟨⟨hc0, _⟩, hR'⟩ := probs_cons hR
    exact pexp_exchange g hg a c (ha _ (List.mem_cons_self ..)) hc0 R hR'
  | (c, false) :: R, hR, ha, hn, g, hg => by
    obtain ⟨hc, hR'⟩ := probs_cons hR
    have hn' : 0 < ntrue R := by simpa [ntrue] using hn
    exact pexp_prepend (c, false) hc a R (flipFirst R)
      (flip_core a R hR' (fun x hx => ha x (List.mem_cons_of_mem _ hx)) hn') g hg

theorem flip_gen (a : ℝ) (R : List (ℝ × Bool)) (hR : Probs R) (ha : ∀ x ∈ R, x.1 ≤ a)
    (hn : 0 < ntrue R) : ∀ (L₁ : List (ℝ × Bool)), Probs L₁ → ∀ g, Shift g →
      pexp g ((a, true) :: (L₁ ++ flipFirst R)) ≤ pexp g ((a, false) :: (L₁ ++ R))
  | [], _ => flip_core a R hR ha hn
  | x :: L₁, hL => by
    obtain ⟨hx, hL'⟩ := probs_cons hL
    exact pexp_prepend x hx a (L₁ ++ R) (L₁ ++ flipFirst R) (flip_gen a R hR ha hn L₁ hL')

/-! ### The first `c` positions in `Q` -/

/-- The assignment putting exactly the first `c` positions into `Q`. -/
def tgt : ℕ → List ℝ → List (ℝ × Bool)
  | _, [] => []
  | 0, a :: L => (a, false) :: tgt 0 L
  | c + 1, a :: L => (a, true) :: tgt c L

theorem tgt_nil (c : ℕ) : tgt c [] = [] := by cases c <;> rfl

/-- The first `c` entries are at least as large as every later one. -/
def TopFirst (c : ℕ) (ps : List ℝ) : Prop := ∀ x ∈ ps.drop c, ∀ y ∈ ps.take c, x ≤ y

theorem ntrue_zero_cons {a : ℝ} {b : Bool} {L : List (ℝ × Bool)} (h : ntrue ((a, b) :: L) ≤ 0) :
    b = false ∧ ntrue L = 0 := by
  simp only [ntrue] at h
  cases b
  · simp at h; exact ⟨rfl, h⟩
  · simp at h

/-- **The iterated exchange.** If `g` satisfies `Shift`, every assignment `L` with at most `c`
positions in `Q`, whose first `c` probabilities are at least the later ones, has expectation at least
that of the assignment putting the first `c` positions into `Q`. -/
theorem pexp_tgt_le : ∀ (n : ℕ) (L : List (ℝ × Bool)), L.length = n → ∀ (c : ℕ), Probs L →
    ntrue L ≤ c → TopFirst c (L.map Prod.fst) → ∀ g, Shift g →
      pexp g (tgt c (L.map Prod.fst)) ≤ pexp g L
  | 0, L, hn, c, _, _, _, g, _ => by
    rw [List.length_eq_zero_iff.1 hn]; simp [tgt_nil]
  | n + 1, [], hn, _, _, _, _, _, _ => by simp at hn
  | n + 1, (a, b) :: L, hn, 0, hL, hc, _, g, hg => by
    obtain ⟨rfl, hc'⟩ := ntrue_zero_cons hc
    obtain ⟨⟨h0, h1⟩, hL'⟩ := probs_cons hL
    have hlen : L.length = n := by simpa using hn
    have htop : TopFirst 0 (L.map Prod.fst) := by intro x _ y hy; simp at hy
    have e1 := pexp_tgt_le n L hlen 0 hL' (by omega) htop g hg
    have e2 := pexp_tgt_le n L hlen 0 hL' (by omega) htop (sh false g) (shift_sh hg false)
    simp only [List.map_cons, tgt]
    rw [pexp_cons, pexp_cons]
    have : 0 ≤ 1 - a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left e1 this, mul_le_mul_of_nonneg_left e2 h0]
  | n + 1, (a, b) :: L, hn, c + 1, hL, hc, htop, g, hg => by
    obtain ⟨⟨h0, h1⟩, hL'⟩ := probs_cons hL
    have hlen : L.length = n := by simpa using hn
    have htop' : TopFirst c (L.map Prod.fst) := by
      intro x hx y hy
      exact htop x (by simpa using hx) y (by simp [List.take_succ_cons, hy])
    have hle : ∀ x ∈ (L.map Prod.fst).drop c, x ≤ a := by
      intro x hx
      exact htop x (by simpa using hx) a (by simp)
    simp only [List.map_cons, tgt]
    -- the case of a head in `Q`, for any tail with at most `c` positions in `Q`
    have htrue : ∀ L' : List (ℝ × Bool), L'.length = n → Probs L' → ntrue L' ≤ c →
        L'.map Prod.fst = L.map Prod.fst →
        pexp g ((a, true) :: tgt c (L.map Prod.fst)) ≤ pexp g ((a, true) :: L') := by
      intro L' hl' hp' hc' hm'
      have htop'' : TopFirst c (L'.map Prod.fst) := by rw [hm']; exact htop'
      have e1 := pexp_tgt_le n L' hl' c hp' hc' htop'' g hg
      have e2 := pexp_tgt_le n L' hl' c hp' hc' htop'' (sh true g) (shift_sh hg true)
      rw [hm'] at e1 e2
      rw [pexp_cons, pexp_cons]
      have : 0 ≤ 1 - a := by linarith
      nlinarith [mul_le_mul_of_nonneg_left e1 this, mul_le_mul_of_nonneg_left e2 h0]
    cases b with
    | true =>
      have hc' : ntrue L ≤ c := by simp [ntrue] at hc; omega
      exact htrue L hlen hL' hc' rfl
    | false =>
      have hc' : ntrue L ≤ c + 1 := by simpa [ntrue] using hc
      rcases Nat.lt_or_ge (ntrue L) (c + 1) with hlt | hge
      · exact (htrue L hlen hL' (by omega) rfl).trans (pexp_flip g hg a h0 L hL')
      · -- exactly `c + 1` positions of the tail are in `Q`: one of them lies beyond the first `c`
        set L₁ := L.take c
        set R := L.drop c
        have hsplit : L₁ ++ R = L := List.take_append_drop c L
        have hn1 : ntrue L₁ ≤ c := (ntrue_le_length L₁).trans (by simp [L₁])
        have hnR : 0 < ntrue R := by
          have := ntrue_append L₁ R; rw [hsplit] at this; omega
        have hp1 : Probs L₁ := fun x hx => hL' x (List.mem_of_mem_take hx)
        have hpR : Probs R := fun x hx => hL' x (List.mem_of_mem_drop hx)
        have haR : ∀ x ∈ R, x.1 ≤ a := by
          intro x hx
          apply hle
          rw [← List.map_drop]
          exact List.mem_map_of_mem hx
        set L'' := L₁ ++ flipFirst R
        have hm'' : L''.map Prod.fst = L.map Prod.fst := by
          rw [← hsplit]; simp only [L'', List.map_append, flipFirst_fst]
        have hl'' : L''.length = n := by
          rw [← hlen, ← List.length_map (f := Prod.fst), hm'', List.length_map]
        have hc'' : ntrue L'' ≤ c := by
          have h1 := ntrue_append L₁ (flipFirst R)
          have h2 := ntrue_flipFirst R hnR
          have h3 := ntrue_append L₁ R
          rw [hsplit] at h3
          simp only [L''] at h1 ⊢
          omega
        have hp'' : Probs L'' := by
          intro x hx
          rcases List.mem_append.1 hx with h | h
          · exact hp1 x h
          · exact probs_flipFirst R hpR x h
        refine (htrue L'' hl'' hp'' hc'' hm'').trans ?_
        have := flip_gen a R hpR haR hnR L₁ hp1 g hg
        rw [hsplit] at this
        exact this

/-! ### The laws of the numbers of successes -/

/-- The law of the number of successes of independent binary variables with the given
probabilities (convolutions of `binPt`, from the point mass `δ₀`). -/
noncomputable def lawB : List ℝ → ℕ → ℝ
  | [] => delta0
  | a :: L => conv (binPt a) (lawB L)

/-- The probabilities of the positions in `Q`. -/
def qPart (L : List (ℝ × Bool)) : List ℝ := (L.filter fun x => x.2).map Prod.fst

/-- The probabilities of the positions outside `Q`. -/
def nPart (L : List (ℝ × Bool)) : List ℝ := (L.filter fun x => !x.2).map Prod.fst

theorem qPart_true (a : ℝ) (L : List (ℝ × Bool)) : qPart ((a, true) :: L) = a :: qPart L := by
  simp [qPart]

theorem qPart_false (a : ℝ) (L : List (ℝ × Bool)) : qPart ((a, false) :: L) = qPart L := by
  simp [qPart]

theorem nPart_true (a : ℝ) (L : List (ℝ × Bool)) : nPart ((a, true) :: L) = nPart L := by
  simp [nPart]

theorem nPart_false (a : ℝ) (L : List (ℝ × Bool)) : nPart ((a, false) :: L) = a :: nPart L := by
  simp [nPart]

theorem qPart_length_le (L : List (ℝ × Bool)) : (qPart L).length ≤ L.length := by
  unfold qPart; rw [List.length_map]; exact List.length_filter_le _ _

theorem nPart_length_le (L : List (ℝ × Bool)) : (nPart L).length ≤ L.length := by
  unfold nPart; rw [List.length_map]; exact List.length_filter_le _ _

theorem tgt_qPart : ∀ (c : ℕ) (ps : List ℝ), qPart (tgt c ps) = ps.take c
  | _, [] => by simp [tgt_nil, qPart]
  | 0, a :: L => by simp only [tgt, qPart_false, tgt_qPart 0 L]; simp
  | c + 1, a :: L => by simp only [tgt, qPart_true, tgt_qPart c L, List.take_succ_cons]

theorem tgt_nPart : ∀ (c : ℕ) (ps : List ℝ), nPart (tgt c ps) = ps.drop c
  | _, [] => by simp [tgt_nil, nPart]
  | 0, a :: L => by simp only [tgt, nPart_false, tgt_nPart 0 L]; simp
  | c + 1, a :: L => by simp only [tgt, nPart_true, tgt_nPart c L, List.drop_succ_cons]

theorem tgt_fst : ∀ (c : ℕ) (ps : List ℝ), (tgt c ps).map Prod.fst = ps
  | _, [] => by simp [tgt_nil]
  | 0, a :: L => by simp only [tgt, List.map_cons, tgt_fst 0 L]
  | c + 1, a :: L => by simp only [tgt, List.map_cons, tgt_fst c L]

theorem probs_tgt (c : ℕ) (ps : List ℝ) (hps : ∀ a ∈ ps, 0 ≤ a ∧ a ≤ 1) : Probs (tgt c ps) := by
  intro x hx
  apply hps
  rw [← tgt_fst c ps]
  exact List.mem_map_of_mem hx

theorem lawB_nonneg : ∀ (l : List ℝ), (∀ a ∈ l, 0 ≤ a ∧ a ≤ 1) → ∀ j, 0 ≤ lawB l j
  | [], _, j => by unfold lawB delta0; split_ifs <;> norm_num
  | a :: l, hl, j => by
    have ha := hl a (List.mem_cons_self ..)
    exact GridSat.conv_bin_nonneg a ha.1 ha.2 _
      (lawB_nonneg l (fun b hb => hl b (List.mem_cons_of_mem _ hb))) j

/-- The law vanishes beyond the number of positions. -/
theorem lawB_zero : ∀ (l : List ℝ) (j : ℕ), l.length < j → lawB l j = 0
  | [], j, h => by simp only [lawB, delta0]; rw [if_neg (by simp at h; omega)]
  | a :: l, j, h => by
    simp only [lawB]
    rw [conv_bin]
    simp only [List.length_cons] at h
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [prevR]
    rw [lawB_zero l (j' + 1) (by omega), lawB_zero l j' (by omega)]
    ring

/-- One binary convolution inside a sum. -/
theorem sum_conv_bin (a : ℝ) (v G : ℕ → ℝ) (N : ℕ) (hv : v N = 0) :
    ∑ i ∈ range (N + 1), conv (binPt a) v i * G i =
      (1 - a) * ∑ i ∈ range (N + 1), v i * G i + a * ∑ i ∈ range (N + 1), v i * G (i + 1) := by
  have h1 : ∑ i ∈ range (N + 1), conv (binPt a) v i * G i =
      (1 - a) * ∑ i ∈ range (N + 1), v i * G i + a * ∑ i ∈ range (N + 1), prevR v i * G i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    rw [conv_bin]; ring
  have h2 : ∑ i ∈ range (N + 1), prevR v i * G i = ∑ i ∈ range (N + 1), v i * G (i + 1) := by
    rw [sum_range_succ', sum_range_succ]
    simp only [prevR, hv, zero_mul, add_zero]
  rw [h1, h2]

theorem sum_swap_mul (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (N : ℕ) (u : ℕ → ℝ) :
    ∑ i ∈ range N, ∑ j ∈ range N, f i * u j * g i j =
      ∑ i ∈ range N, f i * ∑ j ∈ range N, u j * g i j := by
  apply sum_congr rfl; intro i _
  rw [mul_sum]; apply sum_congr rfl; intro j _; ring

/-- **`pexp` as a double sum over the laws** of the numbers of successes in and outside `Q`. -/
theorem pexp_eq_sum : ∀ (L : List (ℝ × Bool)) (g : ℕ → ℕ → ℝ) (N : ℕ), L.length < N →
    pexp g L = ∑ i ∈ range N, ∑ j ∈ range N, lawB (qPart L) i * lawB (nPart L) j * g i j
  | [], g, N, hN => by
    simp only [qPart, nPart, List.filter_nil, List.map_nil, lawB]
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [sum_eq_single_of_mem 0 (by simp)]
    · rw [sum_eq_single_of_mem 0 (by simp)]
      · simp [pexp, delta0]
      · intro j _ hj; simp [delta0, hj]
    · intro i _ hi
      apply sum_eq_zero; intro j _; simp [delta0, hi]
  | (a, true) :: L, g, N, hN => by
    simp only [List.length_cons] at hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [pexp_cons, pexp_eq_sum L g (N' + 1) (by omega),
      pexp_eq_sum L (sh true g) (N' + 1) (by omega), qPart_true, nPart_true]
    simp only [lawB]
    rw [sum_swap_mul, sum_swap_mul, sum_swap_mul]
    rw [sum_conv_bin a _ (fun i => ∑ j ∈ range (N' + 1), lawB (nPart L) j * g i j) N'
      (lawB_zero _ _ (by have := qPart_length_le L; omega))]
    rfl
  | (a, false) :: L, g, N, hN => by
    simp only [List.length_cons] at hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [pexp_cons, pexp_eq_sum L g (N' + 1) (by omega),
      pexp_eq_sum L (sh false g) (N' + 1) (by omega), qPart_false, nPart_false]
    simp only [lawB]
    rw [sum_swap_mul, sum_swap_mul, sum_swap_mul, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    rw [sum_conv_bin a _ (fun j => g i j) N'
      (lawB_zero _ _ (by have := nPart_length_le L; omega))]
    simp only [sh]
    ring

/-- The truncated double sum is nondecreasing in the truncation. -/
theorem dsum_mono (f u : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hu : ∀ j, 0 ≤ u j)
    (hg : ∀ i j, 0 ≤ g i j) {n N : ℕ} (h : n ≤ N) :
    ∑ i ∈ range n, ∑ j ∈ range n, f i * u j * g i j ≤
      ∑ i ∈ range N, ∑ j ∈ range N, f i * u j * g i j := by
  have hs : range n ⊆ range N := range_subset_range.2 h
  calc ∑ i ∈ range n, ∑ j ∈ range n, f i * u j * g i j
      ≤ ∑ i ∈ range n, ∑ j ∈ range N, f i * u j * g i j :=
        sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg hs
          fun j _ _ => mul_nonneg (mul_nonneg (hf i) (hu j)) (hg i j)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun i _ _ =>
        sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hf i) (hu j)) (hg i j)

/-- **The deduction with the first `c` positions in `Q` is below the true one.** For `g ≥ 0` with
`Shift g`, any truncation `n`, and any assignment `L` of the positions (probabilities `ps`) with at
most `c` positions in `Q`, if the first `c` probabilities are the largest:
`∑_{i,j<n} lawB(ps.take c) i · lawB(ps.drop c) j · g i j ≤ pexp g L`. -/
theorem sum_le_pexp (g : ℕ → ℕ → ℝ) (hg : Shift g) (hg0 : ∀ i j, 0 ≤ g i j)
    (L : List (ℝ × Bool)) (hL : Probs L) (c : ℕ) (hc : ntrue L ≤ c)
    (htop : TopFirst c (L.map Prod.fst)) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n,
        lawB ((L.map Prod.fst).take c) i * lawB ((L.map Prod.fst).drop c) j * g i j ≤
      pexp g L := by
  set ps := L.map Prod.fst
  have hps : ∀ a ∈ ps, 0 ≤ a ∧ a ≤ 1 := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact hL x hx
  set N := max n (L.length + 1)
  have h1 := dsum_mono (lawB (ps.take c)) (lawB (ps.drop c)) g
    (lawB_nonneg _ fun a ha => hps a (List.mem_of_mem_take ha))
    (lawB_nonneg _ fun a ha => hps a (List.mem_of_mem_drop ha)) hg0 (le_max_left n (L.length + 1))
  have h2 := pexp_eq_sum (tgt c ps) g N (by
    have : (tgt c ps).length = L.length := by
      rw [← List.length_map (f := Prod.fst), tgt_fst, List.length_map]
    omega)
  rw [tgt_qPart, tgt_nPart] at h2
  have h3 := pexp_tgt_le L.length L rfl c hL hc htop g hg
  linarith

/-! ### The program form -/

/-- A binary convolution can be applied last. -/
theorem conv_bin_comm (a b : ℝ) (v : ℕ → ℝ) :
    conv (binPt a) (conv (binPt b) v) = conv (binPt b) (conv (binPt a) v) := by
  funext j
  rw [conv_bin a (conv (binPt b) v), conv_bin b (conv (binPt a) v), conv_bin b v, conv_bin a v]
  cases j with
  | zero => simp only [prevR]; ring
  | succ j =>
    simp only [prevR]
    rw [conv_bin, conv_bin]
    ring

theorem lawB_append (l : List ℝ) (a : ℝ) : lawB (l ++ [a]) = conv (binPt a) (lawB l) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.cons_append, lawB, ih]; exact conv_bin_comm b a _

/-- The binary positions of the non-skipped stages: probability `a_k = 2P/(qd)` (`GridSat.binA`)
and membership in `Q`. -/
noncomputable def pairsOf (skip T : List ℕ) (inQ : ℕ → Bool) : List ℕ → ℕ → List (ℝ × Bool)
  | [], _ => []
  | q :: qs, k =>
    if q ∈ skip then pairsOf skip T inQ qs (k + 1)
    else (GridSat.binA T k q, inQ q) :: pairsOf skip T inQ qs (k + 1)

/-- **The exact deduction of `eq:sat` with the true set `Q`.** At every non-skipped stage `q`
(paper index `k`) with `q ∉ Q`: `E[cmin(i, j)] / d`, with `i` and `j` the numbers of binary
successes (probabilities `a_s`, independent) of the previous non-skipped stages in and outside `Q`;
`hist` lists these previous positions. -/
noncomputable def qDed (skip T : List ℕ) (m : ℕ) (inQ : ℕ → Bool) :
    List ℕ → ℕ → List (ℝ × Bool) → ℝ
  | [], _, _ => 0
  | q :: qs, k, hist =>
    if q ∈ skip then qDed skip T m inQ qs (k + 1) hist else
    (if inQ q then 0 else pexp (GridSat.cmin (stageT T k (stageP q)) m) hist / stageD T k q) +
      qDed skip T m inQ qs (k + 1) (hist ++ [(GridSat.binA T k q, inQ q)])

/-- Every non-skipped stage in `Q` is excluded from the program's deduction. -/
def ExclOK (skip : List ℕ) (excl : ℕ → Bool) (inQ : ℕ → Bool) : List ℕ → ℕ → Prop
  | [], _ => True
  | q :: qs, k => (q ∉ skip → inQ q = true → excl k = true) ∧ ExclOK skip excl inQ qs (k + 1)

theorem shift_cmin (t m : ℕ) : Shift (GridSat.cmin t m) := GridSat.cmin_shift t m

theorem topFirst_prefix (c : ℕ) (l₁ l₂ : List ℝ) (h : TopFirst c (l₁ ++ l₂)) : TopFirst c l₁ := by
  intro x hx y hy
  apply h
  · rw [List.drop_append]; exact List.mem_append_left _ hx
  · rw [List.take_append]; exact List.mem_append_left _ hy

theorem pairsOf_probs (skip T : List ℕ) (inQ : ℕ → Bool) :
    ∀ (qs : List ℕ) (k : ℕ), (∀ q ∈ qs, 2 ≤ q) → Probs (pairsOf skip T inQ qs k)
  | [], _, _ => by intro x hx; simp [pairsOf] at hx
  | q :: qs, k, hq => by
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    unfold pairsOf
    split_ifs
    · exact pairsOf_probs skip T inQ qs (k + 1) hqs
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact GridSat.binA_bounds T k q (hq q (List.mem_cons_self ..))
      · exact pairsOf_probs skip T inQ qs (k + 1) hqs x hx

/-- **The program's deduction is below the true one** (general form, from any stage, with the
history `hist` of previous positions; `Mv`, `Rv`, `cnt` are the laws and count kept by
`GridSat.satDed`). -/
theorem satDed_le_qDed_gen (skip T : List ℕ) (m cap n : ℕ) (excl inQ : ℕ → Bool) :
    ∀ (qs : List ℕ) (k : ℕ) (hist : List (ℝ × Bool)),
      (∀ q ∈ qs, 2 ≤ q) → Probs hist → ExclOK skip excl inQ qs k →
      ntrue (hist ++ pairsOf skip T inQ qs k) ≤ cap →
      TopFirst cap ((hist ++ pairsOf skip T inQ qs k).map Prod.fst) →
      GridSat.satDed skip T m cap n excl qs k (min hist.length cap)
          (lawB ((hist.map Prod.fst).take cap)) (lawB ((hist.map Prod.fst).drop cap)) ≤
        qDed skip T m inQ qs k hist
  | [], _, _, _, _, _, _, _ => by simp [GridSat.satDed, qDed]
  | q :: qs, k, hist, hq, hh, hex, hcnt, htop => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    obtain ⟨hex0, hex'⟩ := hex
    by_cases hs : q ∈ skip
    · have hp : pairsOf skip T inQ (q :: qs) k = pairsOf skip T inQ qs (k + 1) := by
        simp [pairsOf, hs]
      rw [hp] at hcnt htop
      simp only [GridSat.satDed, qDed, if_pos hs]
      exact satDed_le_qDed_gen skip T m cap n excl inQ qs (k + 1) hist hqs hh hex' hcnt htop
    · have hp : pairsOf skip T inQ (q :: qs) k =
          (GridSat.binA T k q, inQ q) :: pairsOf skip T inQ qs (k + 1) := by
        simp [pairsOf, hs]
      rw [hp] at hcnt htop
      set a := GridSat.binA T k q
      have ha := GridSat.binA_bounds T k q hq0
      set hist' := hist ++ [(a, inQ q)]
      have hh' : Probs hist' := by
        intro x hx
        rcases List.mem_append.1 hx with h | h
        · exact hh x h
        · simp at h; rw [h]; exact ha
      have e' : hist' ++ pairsOf skip T inQ qs (k + 1) =
          hist ++ (a, inQ q) :: pairsOf skip T inQ qs (k + 1) := by simp [hist']
      have ih := satDed_le_qDed_gen skip T m cap n excl inQ qs (k + 1) hist' hqs hh' hex'
        (by rw [e']; exact hcnt) (by rw [e']; exact htop)
      simp only [GridSat.satDed, qDed, if_neg hs]
      -- the stage term
      have hstage : (if excl k = true then 0 else
            GridSat.dedAt (stageT T k (stageP q)) (stageD T k q) m n
              (lawB ((hist.map Prod.fst).take cap)) (lawB ((hist.map Prod.fst).drop cap))) ≤
          (if inQ q = true then 0 else
            pexp (GridSat.cmin (stageT T k (stageP q)) m) hist / stageD T k q) := by
        have hd : (0 : ℝ) < stageD T k q := by exact_mod_cast (stage_ok T k q hq0).1
        have hpos : 0 ≤ pexp (GridSat.cmin (stageT T k (stageP q)) m) hist / stageD T k q :=
          div_nonneg (pexp_nonneg hist hh _ (GridSat.cmin_nonneg _ _)) hd.le
        by_cases hQ : inQ q = true
        · rw [if_pos (hex0 hs hQ), if_pos hQ]
        · rw [if_neg hQ]
          split_ifs
          · exact hpos
          · unfold GridSat.dedAt
            apply div_le_div_of_nonneg_right _ hd.le
            have hc : ntrue hist ≤ cap := by
              have := ntrue_append hist ((a, inQ q) :: pairsOf skip T inQ qs (k + 1)); omega
            have ht : TopFirst cap (hist.map Prod.fst) := by
              rw [List.map_append] at htop; exact topFirst_prefix cap _ _ htop
            exact sum_le_pexp _ (shift_cmin _ m) (GridSat.cmin_nonneg _ _) hist hh cap hc ht n
      -- the recursion
      have hrec : (if min hist.length cap < cap then
            GridSat.satDed skip T m cap n excl qs (k + 1) (min hist.length cap + 1)
              (conv (binPt a) (lawB ((hist.map Prod.fst).take cap)))
              (lawB ((hist.map Prod.fst).drop cap))
          else GridSat.satDed skip T m cap n excl qs (k + 1) (min hist.length cap)
              (lawB ((hist.map Prod.fst).take cap))
              (conv (binPt a) (lawB ((hist.map Prod.fst).drop cap)))) =
          GridSat.satDed skip T m cap n excl qs (k + 1) (min hist'.length cap)
            (lawB ((hist'.map Prod.fst).take cap)) (lawB ((hist'.map Prod.fst).drop cap)) := by
        have hl : hist'.length = hist.length + 1 := by simp [hist']
        have hm : hist'.map Prod.fst = hist.map Prod.fst ++ [a] := by simp [hist']
        rw [hl, hm]
        have hlen : (hist.map Prod.fst).length = hist.length := List.length_map _
        split_ifs with hc
        · have h1 : min hist.length cap + 1 = min (hist.length + 1) cap := by omega
          have h2 : (hist.map Prod.fst ++ [a]).take cap = hist.map Prod.fst ++ [a] :=
            List.take_of_length_le (by simp; omega)
          have h3 : (hist.map Prod.fst ++ [a]).drop cap = (hist.map Prod.fst).drop cap := by
            rw [List.drop_eq_nil_of_le (by simp; omega),
              List.drop_eq_nil_of_le (by rw [hlen]; omega)]
          have h4 : (hist.map Prod.fst).take cap = hist.map Prod.fst :=
            List.take_of_length_le (by rw [hlen]; omega)
          rw [h1, h2, h3, lawB_append, h4]
        · have h1 : min hist.length cap = min (hist.length + 1) cap := by omega
          have h2 : (hist.map Prod.fst ++ [a]).take cap = (hist.map Prod.fst).take cap := by
            rw [List.take_append]
            have : cap - (hist.map Prod.fst).length = 0 := by rw [hlen]; omega
            rw [this, List.take_zero, List.append_nil]
          have h3 : (hist.map Prod.fst ++ [a]).drop cap = (hist.map Prod.fst).drop cap ++ [a] := by
            rw [List.drop_append]
            have : cap - (hist.map Prod.fst).length = 0 := by rw [hlen]; omega
            rw [this, List.drop_zero]
          rw [← h1, h2, h3, lawB_append]
      rw [hrec]
      linarith

/-- **The program's deduction is below the true one.** With the laws started at `δ₀`: if every
non-skipped stage of `Q` is excluded (`ExclOK`), at most `cap` non-skipped stages are in `Q`, and
the first `cap` non-skipped stages are the most probable ones, then
`satDed … excl qs k 0 δ₀ δ₀ ≤ qDed … inQ qs k []`. -/
theorem satDed_le_qDed (skip T : List ℕ) (m cap n : ℕ) (excl inQ : ℕ → Bool) (qs : List ℕ) (k : ℕ)
    (hq : ∀ q ∈ qs, 2 ≤ q) (hex : ExclOK skip excl inQ qs k)
    (hcnt : ntrue (pairsOf skip T inQ qs k) ≤ cap)
    (htop : TopFirst cap ((pairsOf skip T inQ qs k).map Prod.fst)) :
    GridSat.satDed skip T m cap n excl qs k 0 delta0 delta0 ≤ qDed skip T m inQ qs k [] := by
  have h := satDed_le_qDed_gen skip T m cap n excl inQ qs k [] hq (fun x hx => by simp at hx)
    hex (by simpa using hcnt) (by simpa using htop)
  simpa [lawB] using h

/-! ### From the kernel check `mostProbable` -/

theorem pairsOf_fst (skip T : List ℕ) (inQ : ℕ → Bool) : ∀ (qs : List ℕ) (k : ℕ),
    (pairsOf skip T inQ qs k).map Prod.fst =
      (GridSat.stageXY skip T qs k).map fun p => (p.1 : ℝ) / p.2
  | [], _ => rfl
  | q :: qs, k => by
    unfold pairsOf GridSat.stageXY
    split_ifs
    · exact pairsOf_fst skip T inQ qs (k + 1)
    · simp only [List.map_cons, pairsOf_fst skip T inQ qs (k + 1)]
      congr 1
      unfold GridSat.binA
      push_cast; ring

theorem stageXY_pos (skip T : List ℕ) : ∀ (qs : List ℕ) (k : ℕ), (∀ q ∈ qs, 2 ≤ q) →
    ∀ p ∈ GridSat.stageXY skip T qs k, 0 < p.2
  | [], _, _ => by simp [GridSat.stageXY]
  | q :: qs, k, hq => by
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    unfold GridSat.stageXY
    split_ifs
    · exact stageXY_pos skip T qs (k + 1) hqs
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · have hq0 := hq q (List.mem_cons_self ..)
        exact Nat.mul_pos (by omega) (stage_ok T k q hq0).1
      · exact stageXY_pos skip T qs (k + 1) hqs p hp

/-- The kernel check `GridSat.mostProbable cap (stageXY …) = true` gives `TopFirst`. -/
theorem probsOK_of_mostProbable (skip T : List ℕ) (inQ : ℕ → Bool) (cap : ℕ) (qs : List ℕ) (k : ℕ)
    (hq : ∀ q ∈ qs, 2 ≤ q) (h : GridSat.mostProbable cap (GridSat.stageXY skip T qs k) = true) :
    TopFirst cap ((pairsOf skip T inQ qs k).map Prod.fst) := by
  rw [pairsOf_fst]
  intro x hx y hy
  rw [← List.map_drop] at hx
  rw [← List.map_take] at hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
  have hpos := stageXY_pos skip T qs k hq
  rcases GridSat.mostProbable_spec cap _ h a ha b hb with h1 | h1 | h1
  · exact h1
  · exact absurd h1 (hpos a (List.mem_of_mem_drop ha)).ne'
  · exact absurd h1 (hpos b (List.mem_of_mem_take hb)).ne'

end SatInst

end NDCS
