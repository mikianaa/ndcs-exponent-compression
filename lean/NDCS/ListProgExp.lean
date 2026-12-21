/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6.1: expectations over independent successes and the role exchange

Section 6.1 of the paper ("Maximizing the binary costs") replaces each `Y_i` by its success
indicator `I_i` and bounds, at a stage, the expectation of a cost that depends only on the numbers of
successful centres, leaves and ordinary primes among the previous positions. This file contains the
probabilistic part of that argument, independent of the particular count.

* `bexp l g` is `E g(C, B, J)` where the list `l` gives, for each previous position, its success
  probability and its role (centre, leaf or ordinary), the indicators are independent, and `C`, `B`,
  `J` count the successful centres, leaves and ordinary positions. It is defined by conditioning on
  the first position (`bexp_cons`).
* `bexp_perm`: the expectation does not depend on the order of the positions.
* `bexp_mono_on`: monotonicity in `g`, only on the counts that can occur.
* `bexp_exchange`: **the role exchange for one transition.** If the position with the larger
  probability has the worse role and the one with the smaller probability the better role, exchanging
  the roles does not decrease the expectation. "Better" means: one success of the better role is worth
  at least one success of the worse one, for every outcome of the other positions.
* `bexp_append`: positions can be split into two groups (designated, ordinary).
* `bexp_ord`: for ordinary positions only, `bexp` is the sum over `j` of the law of the number of
  successes (`lawR`, iterated binary convolutions `CertStep.conv (CertStep.binPt a)`) times `g 0 0 j`.
  This connects `bexp` with the integer laws of the certificate.
* `canon_le`: **the placement of Section 6.1.** Positions are `3, …, k - 1`; their probabilities
  satisfy the "calculation check" of the paper: `p_m ≥ p_s` whenever `3 ≤ m ≤ 6` and `m < s`. Suppose at
  most one centre, at most three leaves, the centre (if any) not before the pivot, and the exchange
  inequalities of the cost `g` (ordinary to leaf, and, if the centre must be moved, ordinary to centre
  and leaf to centre). Then the expectation is at most the one with the centre at the pivot and the
  leaves at the earliest remaining positions (`canonRole`), exactly the placement of `profiles` in
  `verification/experiments/verify_general.py` (centre first, leaves at the earliest positions,
  `leafSlots`).

Downstream (`NDCS/ListProgSound.lean`, `payoff_sound`) the cost `g` is the stage cost `φ_q` of the list count
`numberNat` (minus the pair subtraction), whose exchange inequalities are the role-exchange
monotonicity facts of `NDCS/ListCount.lean`.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import NDCS.CertStep

namespace NDCS

namespace ListProg

open Finset

/-- The role of a position in a rule: centre, leaf or ordinary prime. -/
inductive Role
  | centre | leaf | ord
  deriving DecidableEq, Repr

/-- Costs as functions of the numbers of successful centres, leaves and ordinary positions. -/
abbrev Cost3 := ℕ → ℕ → ℕ → ℝ

/-- One more success of the given role. -/
def Role.shift : Role → Cost3 → Cost3
  | .centre, g => fun c b j => g (c + 1) b j
  | .leaf, g => fun c b j => g c (b + 1) j
  | .ord, g => fun c b j => g c b (j + 1)

theorem Role.shift_comm (r s : Role) (g : Cost3) : r.shift (s.shift g) = s.shift (r.shift g) := by
  cases r <;> cases s <;> rfl

/-- `E g(C, B, J)` for independent indicators with the given probabilities and roles. -/
noncomputable def bexp : List (ℝ × Role) → Cost3 → ℝ
  | [], g => g 0 0 0
  | p :: l, g => (1 - p.1) * bexp l g + p.1 * bexp l (p.2.shift g)

theorem bexp_nil (g : Cost3) : bexp [] g = g 0 0 0 := rfl

theorem bexp_cons (p : ℝ × Role) (l : List (ℝ × Role)) (g : Cost3) :
    bexp (p :: l) g = (1 - p.1) * bexp l g + p.1 * bexp l (p.2.shift g) := rfl

/-- Probabilities in `[0, 1]`. -/
def Valid (l : List (ℝ × Role)) : Prop := ∀ p ∈ l, 0 ≤ p.1 ∧ p.1 ≤ 1

theorem Valid.tail {p : ℝ × Role} {l : List (ℝ × Role)} (h : Valid (p :: l)) : Valid l :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Number of positions with a given role. -/
def cntR (r : Role) (l : List (ℝ × Role)) : ℕ := l.countP (fun p => decide (p.2 = r))

theorem cntR_cons (r : Role) (p : ℝ × Role) (l : List (ℝ × Role)) :
    cntR r (p :: l) = cntR r l + if p.2 = r then 1 else 0 := by
  unfold cntR; rw [List.countP_cons]; simp

/-! ### Order of the positions -/

theorem bexp_perm {l l' : List (ℝ × Role)} (h : l.Perm l') : ∀ g, bexp l g = bexp l' g := by
  induction h with
  | nil => intro g; rfl
  | cons p _ ih => intro g; simp only [bexp_cons, ih]
  | swap p p' l =>
    intro g
    simp only [bexp_cons]
    rw [Role.shift_comm p.2 p'.2]
    ring
  | trans _ _ ih1 ih2 => intro g; rw [ih1, ih2]

/-! ### Monotonicity -/

theorem bexp_mono_on : ∀ (l : List (ℝ × Role)) (g1 g2 : Cost3), Valid l →
    (∀ c b j, c ≤ cntR .centre l → b ≤ cntR .leaf l → g1 c b j ≤ g2 c b j) →
    bexp l g1 ≤ bexp l g2
  | [], g1, g2, _, h => h 0 0 0 (Nat.zero_le _) (Nat.zero_le _)
  | p :: l, g1, g2, hv, h => by
    have ha := hv p (List.mem_cons_self ..)
    have hl := hv.tail
    rw [bexp_cons, bexp_cons]
    have h1 := bexp_mono_on l g1 g2 hl (fun c b j hc hb => h c b j
      (le_trans hc (by rw [cntR_cons]; omega)) (le_trans hb (by rw [cntR_cons]; omega)))
    have h2 := bexp_mono_on l (p.2.shift g1) (p.2.shift g2) hl (by
      intro c b j hc hb
      have hc' := cntR_cons .centre p l
      have hb' := cntR_cons .leaf p l
      rcases p with ⟨a, r⟩
      cases r <;> simp only [Role.shift] at hc' hb' ⊢ <;> apply h <;> simp at hc' hb' <;> omega)
    have h0 : 0 ≤ 1 - p.1 := by linarith [ha.2]
    have := mul_le_mul_of_nonneg_left h1 h0
    have := mul_le_mul_of_nonneg_left h2 ha.1
    linarith

theorem bexp_mono (l : List (ℝ × Role)) (g1 g2 : Cost3) (hv : Valid l)
    (h : ∀ c b j, g1 c b j ≤ g2 c b j) : bexp l g1 ≤ bexp l g2 :=
  bexp_mono_on l g1 g2 hv fun c b j _ _ => h c b j

theorem bexp_zero : ∀ (l : List (ℝ × Role)), bexp l (fun _ _ _ => 0) = 0
  | [] => rfl
  | p :: l => by
    rw [bexp_cons]
    have : p.2.shift (fun _ _ _ => (0 : ℝ)) = fun _ _ _ => 0 := by cases p.2 <;> rfl
    rw [this, bexp_zero l]; ring

theorem bexp_nonneg (l : List (ℝ × Role)) (g : Cost3) (hv : Valid l) (h : ∀ c b j, 0 ≤ g c b j) :
    0 ≤ bexp l g := by
  have := bexp_mono l (fun _ _ _ => 0) g hv h
  rwa [bexp_zero] at this

/-! ### The exchange of two roles -/

/-- **The role exchange for one transition.** Positions with probabilities `a₁ ≥ a₂`; if the role
`r₁` is better than `r₂` given the other positions `l`, putting `r₁` at the larger probability does
not decrease the expectation. -/
theorem bexp_exchange (a₁ a₂ : ℝ) (r₁ r₂ : Role) (l : List (ℝ × Role)) (g : Cost3) (ha : a₂ ≤ a₁)
    (h : bexp l (r₂.shift g) ≤ bexp l (r₁.shift g)) :
    bexp ((a₁, r₂) :: (a₂, r₁) :: l) g ≤ bexp ((a₁, r₁) :: (a₂, r₂) :: l) g := by
  simp only [bexp_cons]
  rw [Role.shift_comm r₂ r₁]
  have e : ((1 - a₁) * ((1 - a₂) * bexp l g + a₂ * bexp l (r₂.shift g)) +
      a₁ * ((1 - a₂) * bexp l (r₁.shift g) + a₂ * bexp l (r₁.shift (r₂.shift g)))) -
      ((1 - a₁) * ((1 - a₂) * bexp l g + a₂ * bexp l (r₁.shift g)) +
      a₁ * ((1 - a₂) * bexp l (r₂.shift g) + a₂ * bexp l (r₁.shift (r₂.shift g)))) =
      (a₁ - a₂) * (bexp l (r₁.shift g) - bexp l (r₂.shift g)) := by ring
  have : 0 ≤ (a₁ - a₂) * (bexp l (r₁.shift g) - bexp l (r₂.shift g)) :=
    mul_nonneg (by linarith) (by linarith)
  simp only [] at e ⊢
  linarith

/-! ### Splitting the positions -/

theorem bexp_append : ∀ (l₁ l₂ : List (ℝ × Role)) (g : Cost3),
    bexp (l₁ ++ l₂) g =
      bexp l₁ (fun c b j => bexp l₂ (fun c' b' j' => g (c + c') (b + b') (j + j')))
  | [], l₂, g => by simp [bexp_nil]
  | p :: l₁, l₂, g => by
    rw [List.cons_append, bexp_cons, bexp_cons, bexp_append l₁ l₂ g, bexp_append l₁ l₂]
    congr 2
    congr 1
    funext c b j
    rcases p with ⟨a, r⟩
    cases r <;> simp only [Role.shift] <;> congr 1 <;> funext c' b' j' <;> congr 1 <;> ring

/-! ### Ordinary positions only: the law of the number of successes -/

/-- The point mass at `0` (the law of an empty sum), as `delta0`. -/
noncomputable def delta0 (j : ℕ) : ℝ := if j = 0 then 1 else 0

/-- The law of the number of successes of independent indicators with the given probabilities, as
iterated binary convolutions (the head of the list is the last convolution). -/
noncomputable def lawR : List ℝ → ℕ → ℝ
  | [] => delta0
  | a :: l => CertStep.conv (CertStep.binPt a) (lawR l)

/-- Ordinary positions with the given probabilities. -/
def ordList (l : List ℝ) : List (ℝ × Role) := l.map fun a => (a, .ord)

theorem sum_prevR_mul (v h : ℕ → ℝ) : ∀ n, h n = 0 →
    ∑ j ∈ range n, CertStep.prevR v j * h j = ∑ j ∈ range n, v j * h (j + 1)
  | 0, _ => by simp
  | n + 1, hn => by
    rw [sum_range_succ', sum_range_succ, hn, mul_zero, add_zero]
    simp [CertStep.prevR]

theorem bexp_ord : ∀ (l : List ℝ) (h : Cost3) (n : ℕ), (∀ j, n ≤ j → h 0 0 j = 0) →
    bexp (ordList l) h = ∑ j ∈ range n, lawR l j * h 0 0 j
  | [], h, n, hn => by
    simp only [ordList, List.map_nil, bexp_nil, lawR]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp [hn 0 le_rfl]
    · rw [← Finset.add_sum_erase _ _ (mem_range.mpr h0)]
      rw [Finset.sum_eq_zero (fun j hj => by
        simp [delta0, (Finset.mem_erase.mp hj).1])]
      simp [delta0]
  | a :: l, h, n, hn => by
    show bexp ((a, Role.ord) :: ordList l) h = _
    rw [bexp_cons]
    simp only []
    rw [bexp_ord l h n hn, bexp_ord l (Role.ord.shift h) n (fun j hj => hn (j + 1) (by omega))]
    simp only [lawR, CertStep.conv_bin, Role.shift]
    have hn' : h 0 0 n = 0 := hn n le_rfl
    rw [show ∑ j ∈ range n, ((1 - a) * lawR l j + a * CertStep.prevR (lawR l) j) * h 0 0 j =
      (1 - a) * ∑ j ∈ range n, lawR l j * h 0 0 j +
        a * ∑ j ∈ range n, CertStep.prevR (lawR l) j * h 0 0 j by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro j _; ring]
    rw [sum_prevR_mul (lawR l) (fun j => h 0 0 j) n hn']

/-! ### Exchanging the roles of two positions in a list of positions -/

/-- The list of positions with probabilities `prob` and roles `ρ`. -/
def posList (P : List ℕ) (prob : ℕ → ℝ) (ρ : ℕ → Role) : List (ℝ × Role) :=
  P.map fun i => (prob i, ρ i)

/-- Exchange the roles of `m` and `s`. -/
def swapR (ρ : ℕ → Role) (m s : ℕ) : ℕ → Role :=
  fun i => if i = m then ρ s else if i = s then ρ m else ρ i

theorem posList_congr (P : List ℕ) (prob : ℕ → ℝ) (ρ ρ' : ℕ → Role) (h : ∀ i ∈ P, ρ i = ρ' i) :
    posList P prob ρ = posList P prob ρ' := by
  unfold posList
  exact List.map_congr_left fun i hi => by rw [h i hi]

theorem posList_valid (P : List ℕ) (prob : ℕ → ℝ) (ρ : ℕ → Role)
    (hp : ∀ i ∈ P, 0 ≤ prob i ∧ prob i ≤ 1) : Valid (posList P prob ρ) := by
  intro q hq
  simp only [posList, List.mem_map] at hq
  obtain ⟨i, hi, rfl⟩ := hq
  exact hp i hi

theorem cntR_posList (r : Role) (P : List ℕ) (prob : ℕ → ℝ) (ρ : ℕ → Role) :
    cntR r (posList P prob ρ) = P.countP (fun i => decide (ρ i = r)) := by
  unfold cntR posList
  rw [List.countP_map]
  rfl

/-- The perm bringing `m` and `s` to the front. -/
theorem perm_two (P : List ℕ) (hnd : P.Nodup) {m s : ℕ} (hm : m ∈ P) (hs : s ∈ P) (hms : m ≠ s) :
    P.Perm (m :: s :: (P.erase m).erase s) := by
  have h1 := List.perm_cons_erase hm
  have hs' : s ∈ P.erase m := (hnd.mem_erase_iff).mpr ⟨Ne.symm hms, hs⟩
  have h2 := List.perm_cons_erase hs'
  exact h1.trans (List.Perm.cons _ h2)

theorem mem_rest {P : List ℕ} (hnd : P.Nodup) {m s i : ℕ} (hi : i ∈ (P.erase m).erase s) :
    i ≠ m ∧ i ≠ s ∧ i ∈ P := by
  have hnd' : (P.erase m).Nodup := hnd.erase m
  rw [hnd'.mem_erase_iff] at hi
  rw [hnd.mem_erase_iff] at hi
  exact ⟨hi.2.1, hi.1, hi.2.2⟩

/-- **Exchange of two positions.** If `p_s ≤ p_m` and the role of `s` is better than the role of `m`
given the other positions, swapping the roles of `m` and `s` does not decrease the expectation. -/
theorem swap_le (P : List ℕ) (hnd : P.Nodup) (prob : ℕ → ℝ) (ρ : ℕ → Role) {m s : ℕ}
    (hm : m ∈ P) (hs : s ∈ P) (hms : m ≠ s) (hp : prob s ≤ prob m) (g : Cost3)
    (hgood : bexp (posList ((P.erase m).erase s) prob ρ) ((ρ m).shift g) ≤
      bexp (posList ((P.erase m).erase s) prob ρ) ((ρ s).shift g)) :
    bexp (posList P prob ρ) g ≤ bexp (posList P prob (swapR ρ m s)) g := by
  have hperm := perm_two P hnd hm hs hms
  have e1 : bexp (posList P prob ρ) g =
      bexp ((prob m, ρ m) :: (prob s, ρ s) :: posList ((P.erase m).erase s) prob ρ) g :=
    bexp_perm (hperm.map _) g
  have e2 : bexp (posList P prob (swapR ρ m s)) g =
      bexp ((prob m, ρ s) :: (prob s, ρ m) :: posList ((P.erase m).erase s) prob ρ) g := by
    unfold posList
    rw [bexp_perm (hperm.map (fun i => (prob i, swapR ρ m s i))) g]
    simp only [List.map_cons]
    have : posList ((P.erase m).erase s) prob (swapR ρ m s) =
        posList ((P.erase m).erase s) prob ρ := by
      apply posList_congr
      intro i hi
      obtain ⟨h1, h2, -⟩ := mem_rest hnd hi
      simp [swapR, h1, h2]
    unfold posList at this
    rw [this]
    simp [swapR, Ne.symm hms]
  rw [e1, e2]
  exact bexp_exchange _ _ _ _ _ g hp hgood

/-- Role counts after removing `m` and `s`. -/
theorem countP_rest (P : List ℕ) (hnd : P.Nodup) {m s : ℕ} (hm : m ∈ P) (hs : s ∈ P) (hms : m ≠ s)
    (f : ℕ → Bool) :
    P.countP f = ((P.erase m).erase s).countP f + (if f m then 1 else 0) + (if f s then 1 else 0) := by
  rw [(perm_two P hnd hm hs hms).countP_eq, List.countP_cons, List.countP_cons]
  omega

/-- Counting a predicate after a swap. -/
theorem countP_swap (P : List ℕ) (hnd : P.Nodup) (ρ : ℕ → Role) {m s : ℕ} (hm : m ∈ P) (hs : s ∈ P)
    (hms : m ≠ s) (f : ℕ → Role → Bool) :
    P.countP (fun i => f i (swapR ρ m s i)) =
      ((P.erase m).erase s).countP (fun i => f i (ρ i)) + (if f m (ρ s) then 1 else 0) +
        (if f s (ρ m) then 1 else 0) := by
  rw [countP_rest P hnd hm hs hms]
  have : ((P.erase m).erase s).countP (fun i => f i (swapR ρ m s i)) =
      ((P.erase m).erase s).countP (fun i => f i (ρ i)) := by
    apply List.countP_congr
    intro i hi
    obtain ⟨h1, h2, -⟩ := mem_rest hnd hi
    simp [swapR, h1, h2]
  rw [this]
  simp [swapR, Ne.symm hms]

/-- On a list without repetitions, `countP` is the cardinality of the filtered finset. -/
theorem countP_eq_card (P : List ℕ) (hnd : P.Nodup) (f : ℕ → Bool) :
    P.countP f = (P.toFinset.filter fun i => f i = true).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
    List.toFinset_filter]

/-! ### The placement of Section 6.1 -/

/-- The leaves go to the earliest positions `3, 4, …`, skipping the pivot if a centre is present
(`profiles` in `verify_general.py`). -/
def leafSlots (pivot c b : ℕ) : List ℕ :=
  ([3, 4, 5, 6, 7, 8].filter fun i => decide (c = 0 ∨ i ≠ pivot)).take b

/-- The canonical roles: the centre at the pivot, the leaves at `leafSlots`, the rest ordinary. -/
def canonRole (pivot c b : ℕ) (i : ℕ) : Role :=
  if c = 1 ∧ i = pivot then .centre else if i ∈ leafSlots pivot c b then .leaf else .ord

/-- The positions `3, …, k - 1` before stage `k`. -/
def before (k : ℕ) : List ℕ := List.range' 3 (k - 3)

theorem mem_before {k i : ℕ} : i ∈ before k ↔ 3 ≤ i ∧ i < k := by
  unfold before; rw [List.mem_range'_1]; omega

theorem before_nodup (k : ℕ) : (before k).Nodup := List.nodup_range' ..

set_option synthInstance.maxSize 2000 in
theorem leafSlots_facts : ∀ pivot < 6, ∀ c < 2, ∀ b < 4, ∀ m ∈ leafSlots pivot c b,
    3 ≤ m ∧ m ≤ 6 ∧ (c = 1 → m ≠ pivot) := by decide

theorem leafSlots_nodup : ∀ pivot < 6, ∀ c < 2, ∀ b < 4, (leafSlots pivot c b).Nodup := by decide

theorem leafSlots_length : ∀ pivot < 6, ∀ c < 2, ∀ b < 4, (leafSlots pivot c b).length = b := by
  decide

set_option synthInstance.maxSize 2000 in
theorem leafSlots_lt_small : ∀ s < 9, ∀ pivot < 6, ∀ c < 2, ∀ b < 4, 3 ≤ s →
    s ∉ leafSlots pivot c b → (c = 1 → s ≠ pivot) → ∀ m ∈ leafSlots pivot c b, m < s := by decide

/-- A position outside the leaf slots (and not the pivot when a centre is present) comes after every
leaf slot. -/
theorem leafSlots_lt {pivot c b s : ℕ} (hp : pivot < 6) (hc : c < 2) (hb : b < 4) (hs3 : 3 ≤ s)
    (hs : s ∉ leafSlots pivot c b) (hsp : c = 1 → s ≠ pivot) {m : ℕ}
    (hm : m ∈ leafSlots pivot c b) : m < s := by
  rcases Nat.lt_or_ge s 9 with h | h
  · exact leafSlots_lt_small s h pivot hp c hc b hb hs3 hs hsp m hm
  · have := (leafSlots_facts pivot hp c hc b hb m hm).2.1; omega

set_option synthInstance.maxSize 2000 in
theorem leafSlots_fit_small : ∀ k < 9, ∀ pivot < 6, ∀ c < 2, ∀ b < 4,
    b ≤ (before k).countP (fun i => decide (c = 0 ∨ i ≠ pivot)) →
    ∀ m ∈ leafSlots pivot c b, m < k := by decide

/-- The leaf slots are previous positions as soon as there are enough positions. -/
theorem leafSlots_fit {k pivot c b : ℕ} (hp : pivot < 6) (hc : c < 2) (hb : b < 4)
    (hcount : b ≤ (before k).countP (fun i => decide (c = 0 ∨ i ≠ pivot))) {m : ℕ}
    (hm : m ∈ leafSlots pivot c b) : m ∈ before k := by
  have hf := leafSlots_facts pivot hp c hc b hb m hm
  rw [mem_before]
  refine ⟨hf.1, ?_⟩
  rcases Nat.lt_or_ge k 9 with h | h
  · exact leafSlots_fit_small k h pivot hp c hc b hb hcount m hm
  · omega

section canon

variable (k pivot c b : ℕ) (prob : ℕ → ℝ) (g : Cost3)

theorem centre_count_le (ρ : ℕ → Role) (hc : c ≤ 1)
    (hcent : ∀ i ∈ before k, ρ i = .centre ↔ (c = 1 ∧ i = pivot)) :
    (before k).countP (fun i => decide (ρ i = .centre)) ≤ c := by
  have e : (before k).countP (fun i => decide (ρ i = .centre)) =
      (before k).countP (fun i => decide (c = 1 ∧ i = pivot)) :=
    List.countP_congr (fun i hi => by rw [decide_eq_true_iff, decide_eq_true_iff]; exact hcent i hi)
  rw [e]
  rcases Nat.lt_or_ge c 1 with h | h
  · have h0 : c = 0 := by omega
    subst h0
    apply le_of_eq
    rw [List.countP_eq_zero]
    intro i _; simp
  · have h1 : c = 1 := by omega
    subst h1
    have := List.nodup_iff_count_le_one.mp (before_nodup k) pivot
    rw [List.count_eq_countP] at this
    refine le_trans (le_of_eq (List.countP_congr fun i _ => ?_)) this
    by_cases h : i = pivot <;> simp [h]

/-- **Phase 2: the leaves.** With the centre (if any) already at the pivot, moving the leaves to the
earliest positions does not decrease the expectation. -/
theorem phase_leaves (hpiv : 3 ≤ pivot ∧ pivot ≤ 5) (hc1 : c ≤ 1) (hb3 : b ≤ 3)
    (hp01 : ∀ i, 0 ≤ prob i ∧ prob i ≤ 1)
    (hprob : ∀ m s, 3 ≤ m → m ≤ 6 → m < s → s < k → prob s ≤ prob m)
    (hLO : ∀ c' b' j, c' ≤ c → b' < b → g c' b' (j + 1) ≤ g c' (b' + 1) j) :
    ∀ (n : ℕ) (ρ : ℕ → Role), (before k).countP (fun i => decide (ρ i = .leaf ∧ i ∉ leafSlots pivot c b)) = n →
      (∀ i ∈ before k, ρ i = .centre ↔ (c = 1 ∧ i = pivot)) → (before k).countP (fun i => decide (ρ i = .leaf)) = b →
      bexp (posList (before k) prob ρ) g ≤ bexp (posList (before k) prob (canonRole pivot c b)) g := by
  have hnd := before_nodup k
  have hp6 : pivot < 6 := by omega
  have hc2 : c < 2 := by omega
  have hb4 : b < 4 := by omega
  -- the leaf slots lie in `before k`
  have hfit : ∀ (ρ : ℕ → Role), (∀ i ∈ before k, ρ i = .centre ↔ (c = 1 ∧ i = pivot)) →
      (before k).countP (fun i => decide (ρ i = .leaf)) = b → ∀ m ∈ leafSlots pivot c b, m ∈ before k := by
    intro ρ hcent hnl m hm
    refine leafSlots_fit hp6 hc2 hb4 ?_ hm
    rw [← hnl]
    apply List.countP_mono_left
    intro i hi hl
    simp only [decide_eq_true_eq] at hl ⊢
    by_contra hcon
    have hcon' : c = 1 ∧ i = pivot := by omega
    have := (hcent i hi).mpr hcon'
    rw [hl] at this; exact Role.noConfusion this
  -- leaves and slots as finsets
  have hcard : ∀ (ρ : ℕ → Role), (∀ i ∈ before k, ρ i = .centre ↔ (c = 1 ∧ i = pivot)) →
      (before k).countP (fun i => decide (ρ i = .leaf)) = b → (∀ i ∈ before k, ρ i = .leaf → i ∈ leafSlots pivot c b) →
      ∀ m ∈ leafSlots pivot c b, ρ m = .leaf := by
    intro ρ hcent hnl hsub m hm
    have hS : (leafSlots pivot c b).toFinset ⊆
        ((before k).toFinset.filter fun i => decide (ρ i = .leaf) = true) := by
      have h1 : ((before k).toFinset.filter fun i => decide (ρ i = .leaf) = true) ⊆
          (leafSlots pivot c b).toFinset := by
        intro i hi
        simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq] at hi
        exact List.mem_toFinset.mpr (hsub i hi.1 hi.2)
      have h2 : (leafSlots pivot c b).toFinset.card ≤
          ((before k).toFinset.filter fun i => decide (ρ i = .leaf) = true).card := by
        rw [List.toFinset_card_of_nodup (leafSlots_nodup pivot hp6 c hc2 b hb4),
          leafSlots_length pivot hp6 c hc2 b hb4, ← countP_eq_card _ hnd]
        exact le_of_eq hnl.symm
      rw [Finset.eq_of_subset_of_card_le h1 h2]
    have := hS (List.mem_toFinset.mpr hm)
    simp only [Finset.mem_filter, decide_eq_true_eq] at this
    exact this.2
  intro n
  induction n with
  | zero =>
    intro ρ hmis hcent hnl
    apply le_of_eq
    congr 1
    apply posList_congr
    intro i hi
    have hsub : ∀ i ∈ before k, ρ i = .leaf → i ∈ leafSlots pivot c b := by
      intro i hi hl
      by_contra hn
      have : 0 < (before k).countP (fun i => decide (ρ i = .leaf ∧ i ∉ leafSlots pivot c b)) :=
        List.countP_pos_iff.mpr ⟨i, hi, by simp [hl, hn]⟩
      omega
    have hall := hcard ρ hcent hnl hsub
    unfold canonRole
    by_cases h1 : c = 1 ∧ i = pivot
    · rw [if_pos h1]; exact (hcent i hi).mpr h1
    · rw [if_neg h1]
      by_cases h2 : i ∈ leafSlots pivot c b
      · rw [if_pos h2]; exact hall i h2
      · rw [if_neg h2]
        have hnc : ρ i ≠ .centre := fun h => h1 ((hcent i hi).mp h)
        have hnl' : ρ i ≠ .leaf := fun h => h2 (hsub i hi h)
        cases h : ρ i
        · exact absurd h hnc
        · exact absurd h hnl'
        · rfl
  | succ n ih =>
    intro ρ hmis hcent hnl
    obtain ⟨s, hs, hsl⟩ := List.countP_pos_iff.mp (show 0 < (before k).countP (fun i => decide (ρ i = .leaf ∧ i ∉ leafSlots pivot c b)) by omega)
    simp only [decide_eq_true_eq] at hsl
    obtain ⟨hsleaf, hsS⟩ := hsl
    -- a slot that is not a leaf
    have hex : ∃ m ∈ leafSlots pivot c b, ρ m ≠ .leaf := by
      by_contra hno
      push Not at hno
      have hS : (leafSlots pivot c b).toFinset ⊆
          ((before k).toFinset.filter fun i => decide (ρ i = .leaf) = true) := by
        intro i hi
        rw [List.mem_toFinset] at hi
        simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq]
        exact ⟨hfit ρ hcent hnl i hi, hno i hi⟩
      have hsF : s ∈ ((before k).toFinset.filter fun i => decide (ρ i = .leaf) = true) := by
        simp [hs, hsleaf]
      have hlt : (leafSlots pivot c b).toFinset ⊂
          ((before k).toFinset.filter fun i => decide (ρ i = .leaf) = true) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hS, fun he => hsS (List.mem_toFinset.mp (he ▸ hsF))⟩
      have := Finset.card_lt_card hlt
      rw [List.toFinset_card_of_nodup (leafSlots_nodup pivot hp6 c hc2 b hb4),
        leafSlots_length pivot hp6 c hc2 b hb4, ← countP_eq_card _ hnd] at this
      omega
    obtain ⟨m, hmS, hmnl⟩ := hex
    have hm := hfit ρ hcent hnl m hmS
    have hmf := leafSlots_facts pivot hp6 c hc2 b hb4 m hmS
    have hmnc : ρ m ≠ .centre := fun h => hmf.2.2 ((hcent m hm).mp h).1 ((hcent m hm).mp h).2
    have hmo : ρ m = .ord := by
      cases h : ρ m
      · exact absurd h hmnc
      · exact absurd h hmnl
      · rfl
    have hms : m ≠ s := fun h => hsS (h ▸ hmS)
    have hsp : c = 1 → s ≠ pivot := fun hc1 hsp => by
      have := (hcent s hs).mpr ⟨hc1, hsp⟩; rw [hsleaf] at this; exact Role.noConfusion this
    have hsb := mem_before.mp hs
    have hmlt : m < s := leafSlots_lt hp6 hc2 hb4 hsb.1 hsS hsp hmS
    have hpr : prob s ≤ prob m := hprob m s hmf.1 hmf.2.1 hmlt hsb.2
    -- the exchange
    have hstep : bexp (posList (before k) prob ρ) g ≤
        bexp (posList (before k) prob (swapR ρ m s)) g := by
      refine swap_le _ hnd prob ρ hm hs hms hpr g ?_
      rw [hmo, hsleaf]
      refine bexp_mono_on _ _ _ (posList_valid _ _ _ fun i _ => hp01 i) ?_
      intro c' b' j hc' hb'
      rw [cntR_posList] at hc' hb'
      have hcr := countP_rest _ hnd hm hs hms (fun i => decide (ρ i = .centre))
      have hlr := countP_rest _ hnd hm hs hms (fun i => decide (ρ i = .leaf))
      have hcle := centre_count_le k pivot c ρ hc1 hcent
      simp only [hmo, hsleaf] at hcr hlr
      simp at hcr hlr
      exact hLO c' b' j (by omega) (by omega)
    refine le_trans hstep (ih _ ?_ ?_ ?_)
    · -- one fewer misplaced leaf
      have h1 := countP_swap _ hnd ρ hm hs hms
        (fun i r => decide (r = .leaf ∧ i ∉ leafSlots pivot c b))
      have h2 := countP_rest _ hnd hm hs hms
        (fun i => decide (ρ i = .leaf ∧ i ∉ leafSlots pivot c b))
      beta_reduce at h1 h2
      rw [hmo, hsleaf, if_neg (by simp [hmS]), if_neg (by simp)] at h1
      rw [hmo, hsleaf, if_neg (by simp), if_pos (by simp [hsS])] at h2
      omega
    · intro i hi
      unfold swapR
      by_cases him : i = m
      · subst him; simp only [if_true, hsleaf]
        constructor
        · intro h; exact Role.noConfusion h
        · intro h; exact absurd h.2 (hmf.2.2 h.1)
      · by_cases his : i = s
        · subst his; simp only [if_neg him, if_true, hmo]
          constructor
          · intro h; exact Role.noConfusion h
          · intro h; exact absurd h.2 (hsp h.1)
        · simp only [if_neg him, if_neg his]; exact hcent i hi
    · have h1 := countP_swap _ hnd ρ hm hs hms (fun _ r => decide (r = .leaf))
      have h2 := countP_rest _ hnd hm hs hms (fun i => decide (ρ i = .leaf))
      simp only [hmo, hsleaf] at h1 h2
      simp at h1 h2
      omega

/-- **The placement of Section 6.1.** For roles with `c ≤ 1` centres (not before the pivot) and
`b ≤ 3` leaves among the positions `3, …, k - 1`, the expectation is at most the expectation with the
centre at the pivot and the leaves at the earliest remaining positions, provided the probabilities
satisfy the calculation check (`p_s ≤ p_m` for `3 ≤ m ≤ 6`, `m < s`), the cost satisfies the
ordinary-to-leaf exchange inequality, and either the centre is already at the pivot or the cost also
satisfies the ordinary-to-centre and leaf-to-centre inequalities. -/
theorem canon_le (hpiv : 3 ≤ pivot ∧ pivot ≤ 5) (hc1 : c ≤ 1) (hb3 : b ≤ 3)
    (hp01 : ∀ i, 0 ≤ prob i ∧ prob i ≤ 1)
    (hprob : ∀ m s, 3 ≤ m → m ≤ 6 → m < s → s < k → prob s ≤ prob m)
    (ρ : ℕ → Role)
    (hcn : (before k).countP (fun i => decide (ρ i = .centre)) = c)
    (hln : (before k).countP (fun i => decide (ρ i = .leaf)) = b)
    (hcpos : ∀ i ∈ before k, ρ i = .centre → pivot ≤ i)
    (hLO : ∀ c' b' j, c' ≤ c → b' < b → g c' b' (j + 1) ≤ g c' (b' + 1) j)
    (hmove : (∀ i ∈ before k, ρ i = .centre → i = pivot) ∨
      ((∀ c' b' j, c' < c → b' ≤ b → g c' b' (j + 1) ≤ g (c' + 1) b' j) ∧
       (∀ c' b' j, c' < c → b' < b → g c' (b' + 1) j ≤ g (c' + 1) b' j))) :
    bexp (posList (before k) prob ρ) g ≤
      bexp (posList (before k) prob (canonRole pivot c b)) g := by
  have hnd := before_nodup k
  rcases Nat.lt_or_ge c 1 with h0 | h1
  · have hc0 : c = 0 := by omega
    subst hc0
    have hnone : ∀ i ∈ before k, ρ i ≠ .centre := by
      intro i hi hce
      have := List.countP_eq_zero.mp hcn i hi
      simp [hce] at this
    exact phase_leaves k pivot 0 b prob g hpiv hc1 hb3 hp01 hprob hLO _ ρ rfl
      (fun i hi => ⟨fun h => absurd h (hnone i hi), fun h => absurd h.1 (by decide)⟩) hln
  · have hc1' : c = 1 := by omega
    subst hc1'
    obtain ⟨s, hs, hsc⟩ := List.countP_pos_iff.mp (show 0 < (before k).countP
      (fun i => decide (ρ i = .centre)) by omega)
    simp only [decide_eq_true_eq] at hsc
    have huniq : ∀ i ∈ before k, ρ i = .centre → i = s := by
      intro i hi hic
      by_contra hne
      have := countP_rest _ hnd hi hs hne (fun i => decide (ρ i = .centre))
      rw [if_pos (by simp [hic]), if_pos (by simp [hsc])] at this
      omega
    by_cases hsp : s = pivot
    · subst hsp
      exact phase_leaves k s 1 b prob g hpiv hc1 hb3 hp01 hprob hLO _ ρ rfl
        (fun i hi => ⟨fun h => ⟨rfl, huniq i hi h⟩, fun h => h.2 ▸ hsc⟩) hln
    · rcases hmove with hm | ⟨hCO, hCL⟩
      · exact absurd (hm s hs hsc) hsp
      have hsb := mem_before.mp hs
      have hps : pivot < s := lt_of_le_of_ne (hcpos s hs hsc) (Ne.symm hsp)
      have hpP : pivot ∈ before k := mem_before.mpr ⟨hpiv.1, by omega⟩
      have hpnc : ρ pivot ≠ .centre := fun h => hsp (huniq pivot hpP h).symm
      have hstep : bexp (posList (before k) prob ρ) g ≤
          bexp (posList (before k) prob (swapR ρ pivot s)) g := by
        refine swap_le _ hnd prob ρ hpP hs (Ne.symm hsp)
          (hprob pivot s hpiv.1 (by omega) hps hsb.2) g ?_
        rw [hsc]
        refine bexp_mono_on _ _ _ (posList_valid _ _ _ fun i _ => hp01 i) ?_
        intro c' b' j hc' hb'
        rw [cntR_posList] at hc' hb'
        have hcr := countP_rest _ hnd hpP hs (Ne.symm hsp) (fun i => decide (ρ i = .centre))
        have hlr := countP_rest _ hnd hpP hs (Ne.symm hsp) (fun i => decide (ρ i = .leaf))
        rw [if_neg (by simp [hpnc]), if_pos (by simp [hsc])] at hcr
        have hz : (if decide (ρ s = Role.leaf) = true then 1 else 0) = 0 := by simp [hsc]
        rw [hz] at hlr
        cases hpr : ρ pivot
        · exact absurd hpr hpnc
        · rw [if_pos (by simp [hpr])] at hlr
          exact hCL c' b' j (by omega) (by omega)
        · rw [if_neg (by simp [hpr])] at hlr
          exact hCO c' b' j (by omega) (by omega)
      refine le_trans hstep (phase_leaves k pivot 1 b prob g hpiv hc1 hb3 hp01 hprob hLO _ _ rfl
        ?_ ?_)
      · intro i hi
        unfold swapR
        by_cases hip : i = pivot
        · subst hip; simp [hsc]
        · by_cases his : i = s
          · subst his; simp [hip, hpnc]
          · simp only [if_neg hip, if_neg his]
            constructor
            · intro h; exact absurd (huniq i hi h) his
            · intro h; exact absurd h.2 hip
      · have h1 := countP_swap _ hnd ρ hpP hs (Ne.symm hsp) (fun _ r => decide (r = .leaf))
        have h2 := countP_rest _ hnd hpP hs (Ne.symm hsp) (fun i => decide (ρ i = .leaf))
        beta_reduce at h1 h2
        rw [hsc] at h1 h2
        have hz : (if decide (Role.centre = Role.leaf) = true then 1 else 0) = 0 := by decide
        rw [hz] at h2
        omega

end canon

end ListProg

end NDCS
