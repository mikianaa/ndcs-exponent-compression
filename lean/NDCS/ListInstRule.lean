/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: from the rule of a list (on primes) to the label of the certificate

On a slice in the list case (`Assembly.ListsCase`) each extra list obeys a rule `r` of Section 6
whose supports are sets of primes (the prime factors of the projected moduli, all `≥ 5`). The list
program works with *positions*: the `i`-th prime is at position `i` (`2 ↦ 1`, `3 ↦ 2`, `5 ↦ 3`,
`7 ↦ 4`, `11 ↦ 5`, …). This file transports the rule:

* `pos p = #{primes < p} + 1` (the position of a prime), strictly increasing on primes
  (`pos_lt`); `pos 5 = 3`, `pos 7 = 4`, `5 ≤ pos p` for primes `p ≥ 11`.
* `ruleMap f r`: the rule with designated elements mapped by `f`; it keeps the kind
  (`kind_ruleMap`), stays `Distinct` when `f` is injective on the designated elements
  (`distinct_ruleMap`), and permits the image of every support it permitted when `f` is injective on
  that support (`permits_ruleMap`).
* `labelOf k`: the label `(kind, pivot)` of the certificate for a list key of `Assembly`
  (`rank4, triple, pair, fork, triangle` with pivot `3`; the star split by its centre: `5 ↦ star3`,
  `7 ↦ star4`, `≥ 11 ↦ star5`). `label_ruleMap`: for a rule `r` with `StarOK r` and prime designated
  elements, the transported rule `ruleMap pos r` has kind and pivot (`pivotOf`, `NDCS/ListInstAdm.lean`)
  equal to `labelOf (keyOf r)`, and its centre is at a position `≥ 3` (`centres_ruleMap_ge`).

The hypothesis that the designated elements are primes is not implied by `Assembly.Free` (which only
asserts the existence of some rule); it can be arranged by replacing a designated element that lies
in no support by a fresh prime, which does not change the permitted supports among sets of primes.
That replacement is not formalized here.
-/
import NDCS.ListInstAdm
import NDCS.AssemblyDefs
import Mathlib.Data.Nat.Count

namespace NDCS

namespace ListInst

open Finset

/-! ### Positions of primes -/

/-- The position of a prime: `#{primes < p} + 1`. -/
def pos (p : ℕ) : ℕ := Nat.count Nat.Prime p + 1

theorem pos_lt {p q : ℕ} (hp : p.Prime) (h : p < q) : pos p < pos q := by
  unfold pos
  have := Nat.count_strict_mono hp h
  omega

theorem pos_injOn : Set.InjOn pos {p | p.Prime} := by
  intro p hp q hq h
  rcases lt_trichotomy p q with hl | he | hg
  · exact absurd h (pos_lt hp hl).ne
  · exact he
  · exact absurd h (pos_lt hq hg).ne'

theorem pos_five : pos 5 = 3 := by
  unfold pos; decide

theorem pos_seven : pos 7 = 4 := by
  unfold pos; decide

theorem pos_eleven : pos 11 = 5 := by
  unfold pos; decide

theorem five_le_pos {p : ℕ} (_hp : p.Prime) (h : 11 ≤ p) : 5 ≤ pos p := by
  rcases h.lt_or_eq with h | h
  · have := pos_lt (by norm_num : (11 : ℕ).Prime) h
    rw [pos_eleven] at this; omega
  · rw [← h, pos_eleven]

theorem three_le_pos {p : ℕ} (_hp : p.Prime) (h : 5 ≤ p) : 3 ≤ pos p := by
  rcases h.lt_or_eq with h | h
  · have := pos_lt (by norm_num : (5 : ℕ).Prime) h
    rw [pos_five] at this; omega
  · rw [← h, pos_five]

/-! ### Transporting a rule -/

/-- The rule with designated elements mapped by `f`. -/
def ruleMap (f : ℕ → ℕ) : Rule ℕ → Rule ℕ
  | .rank4 => .rank4
  | .triple x y z => .triple (f x) (f y) (f z)
  | .pair x y => .pair (f x) (f y)
  | .fork c x y => .fork (f c) (f x) (f y)
  | .triangle x y z => .triangle (f x) (f y) (f z)
  | .star c x y z => .star (f c) (f x) (f y) (f z)

/-- The designated elements of a rule. -/
def elems : Rule ℕ → Finset ℕ
  | .rank4 => ∅
  | .triple x y z => {x, y, z}
  | .pair x y => {x, y}
  | .fork c x y => {c, x, y}
  | .triangle x y z => {x, y, z}
  | .star c x y z => {c, x, y, z}

theorem kind_ruleMap (f : ℕ → ℕ) (r : Rule ℕ) : (ruleMap f r).kind = r.kind := by
  cases r <;> rfl

theorem distinct_ruleMap (f : ℕ → ℕ) (r : Rule ℕ) (hinj : Set.InjOn f (elems r))
    (hr : r.Distinct) : (ruleMap f r).Distinct := by
  have ne : ∀ a b, a ∈ elems r → b ∈ elems r → a ≠ b → f a ≠ f b :=
    fun a b ha hb hab e => hab (hinj (mem_coe.2 ha) (mem_coe.2 hb) e)
  cases r with
  | rank4 => trivial
  | triple x y z =>
    simp only [Rule.Distinct, ruleMap] at hr ⊢
    exact ⟨ne _ _ (by simp [elems]) (by simp [elems]) hr.1, ne _ _ (by simp [elems]) (by simp [elems]) hr.2.1,
      ne _ _ (by simp [elems]) (by simp [elems]) hr.2.2⟩
  | pair x y =>
    simp only [Rule.Distinct, ruleMap] at hr ⊢
    exact ne _ _ (by simp [elems]) (by simp [elems]) hr
  | fork c x y =>
    simp only [Rule.Distinct, ruleMap] at hr ⊢
    exact ⟨ne _ _ (by simp [elems]) (by simp [elems]) hr.1, ne _ _ (by simp [elems]) (by simp [elems]) hr.2.1,
      ne _ _ (by simp [elems]) (by simp [elems]) hr.2.2⟩
  | triangle x y z =>
    simp only [Rule.Distinct, ruleMap] at hr ⊢
    exact ⟨ne _ _ (by simp [elems]) (by simp [elems]) hr.1, ne _ _ (by simp [elems]) (by simp [elems]) hr.2.1,
      ne _ _ (by simp [elems]) (by simp [elems]) hr.2.2⟩
  | star c x y z =>
    simp only [Rule.Distinct, ruleMap] at hr ⊢
    exact ⟨ne _ _ (by simp [elems]) (by simp [elems]) hr.1, ne _ _ (by simp [elems]) (by simp [elems]) hr.2.1,
      ne _ _ (by simp [elems]) (by simp [elems]) hr.2.2.1, ne _ _ (by simp [elems]) (by simp [elems]) hr.2.2.2.1,
      ne _ _ (by simp [elems]) (by simp [elems]) hr.2.2.2.2.1, ne _ _ (by simp [elems]) (by simp [elems]) hr.2.2.2.2.2⟩

/-- **Permitted supports are transported** (the map is injective on the support). -/
theorem permits_ruleMap (f : ℕ → ℕ) (r : Rule ℕ) (S : Finset ℕ) (hinj : Set.InjOn f S)
    (h : r.Permits S) : (ruleMap f r).Permits (S.image f) := by
  have hc : (S.image f).card = S.card := card_image_of_injOn hinj
  have hm : ∀ a, a ∈ S → f a ∈ S.image f := fun a ha => mem_image_of_mem f ha
  cases r with
  | rank4 => simp only [Rule.Permits, ruleMap] at h ⊢; omega
  | triple x y z =>
    simp only [Rule.Permits, ruleMap] at h ⊢
    refine ⟨hc ▸ h.1, ?_⟩
    rcases h.2 with h' | h' | h'
    · exact Or.inl (hm _ h')
    · exact Or.inr (Or.inl (hm _ h'))
    · exact Or.inr (Or.inr (hm _ h'))
  | pair x y =>
    simp only [Rule.Permits, ruleMap] at h ⊢
    rcases h with rfl | ⟨h1, h2⟩
    · left; simp [image_insert]
    · right
      refine ⟨hc ▸ h1, ?_⟩
      rcases h2 with h' | h'
      · exact Or.inl (hm _ h')
      · exact Or.inr (hm _ h')
  | fork c x y =>
    simp only [Rule.Permits, ruleMap] at h ⊢
    rcases h with rfl | rfl | ⟨h1, h2⟩
    · left; simp [image_insert]
    · right; left; simp [image_insert]
    · right; right
      refine ⟨hc ▸ h1, ?_⟩
      rcases h2 with h' | ⟨h', h''⟩
      · exact Or.inl (hm _ h')
      · exact Or.inr ⟨hm _ h', hm _ h''⟩
  | triangle x y z =>
    simp only [Rule.Permits, ruleMap] at h ⊢
    refine ⟨hc ▸ h.1, ?_⟩
    rcases h.2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨hm _ a, hm _ b⟩
    · exact Or.inr (Or.inl ⟨hm _ a, hm _ b⟩)
    · exact Or.inr (Or.inr ⟨hm _ a, hm _ b⟩)
  | star c x y z =>
    simp only [Rule.Permits, ruleMap] at h ⊢
    refine ⟨hc ▸ h.1, ?_⟩
    rcases h.2 with h' | ⟨a, b, d⟩
    · exact Or.inl (hm _ h')
    · exact Or.inr ⟨hm _ a, hm _ b, hm _ d⟩

/-! ### The label of a list key -/

/-- The label `(kind, pivot)` of the certificate for a list key. -/
def labelOf : Assembly.ListKey → RuleKind × ℕ
  | .rank4 => (.rank4, 3)
  | .triple => (.triple, 3)
  | .pair => (.pair, 3)
  | .fork => (.fork, 3)
  | .triangle => (.triangle, 3)
  | .star5 => (.star, 3)
  | .star7 => (.star, 4)
  | .starLarge => (.star, 5)

/-- **The transported rule has the label of its key.** -/
theorem label_ruleMap (r : Rule ℕ) (hs : Assembly.StarOK r) :
    ((ruleMap pos r).kind, pivotOf (ruleMap pos r)) = labelOf (Assembly.keyOf r) := by
  cases r with
  | star c x y z =>
    simp only [Assembly.StarOK] at hs
    simp only [ruleMap, Rule.kind, pivotOf, Assembly.keyOf]
    rcases hs with rfl | rfl | ⟨h11, hp⟩
    · simp [pos_five, labelOf]
    · simp [pos_seven, labelOf]
    · have h5 := five_le_pos hp h11
      have h5' : c ≠ 5 := by omega
      have h7' : c ≠ 7 := by omega
      simp [h5', h7', labelOf, show ¬ pos c < 5 by omega]
  | _ => rfl

/-- The centre of the transported rule is at a position `≥ 3` when the designated elements are
primes `≥ 5`. -/
theorem centres_ruleMap_ge (r : Rule ℕ) (hp : ∀ e ∈ elems r, e.Prime ∧ 5 ≤ e) :
    ∀ c ∈ (ruleMap pos r).centres, 3 ≤ c := by
  cases r with
  | fork c x y =>
    intro e he
    simp only [ruleMap, Rule.centres, mem_singleton] at he
    subst he
    have := hp c (by simp [elems])
    exact three_le_pos this.1 this.2
  | star c x y z =>
    intro e he
    simp only [ruleMap, Rule.centres, mem_singleton] at he
    subst he
    have := hp c (by simp [elems])
    exact three_le_pos this.1 this.2
  | _ => intro e he; simp [ruleMap, Rule.centres] at he

/-- The transported rule of a list key is distinct when its designated elements are primes. -/
theorem distinct_pos (r : Rule ℕ) (hr : r.Distinct) (hp : ∀ e ∈ elems r, e.Prime) :
    (ruleMap pos r).Distinct :=
  distinct_ruleMap pos r (pos_injOn.mono fun e he => hp e (mem_coe.1 he)) hr

/-- The support of a modulus at positions: the positions of its prime factors are permitted by the
transported rule. -/
theorem permits_pos (r : Rule ℕ) (n : ℕ) (h : r.Permits n.primeFactors) :
    (ruleMap pos r).Permits (n.primeFactors.image pos) :=
  permits_ruleMap pos r _ (pos_injOn.mono fun _ hp => Nat.prime_of_mem_primeFactors (mem_coe.1 hp)) h

end ListInst

end NDCS
