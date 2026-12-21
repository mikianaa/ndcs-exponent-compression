/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: soundness of the dynamic program for singleton-free lists

This file proves that the value `dpValue` of the program of `NDCS/ListProg.lean` (the dynamic
program of `no_singleton` in `verification/experiments/verify_general.py`, finite part, before the
corrections of Section 6.2) bounds the paper's sum over stages of the expected binary cost, for every
assignment of roles to the primes allowed by the rule.

## The exact quantity

An assignment for the label `(kind, pivot)` up to stage `K` is a role function `ρ` (centre, leaf,
ordinary) and a function `cutF` (`1` = the pair with the centre is absent at this stage), subject to
`Admissible`: at most `RULES` many centres and leaves; for the star with pivot `3, 4` the centre is
exactly at the pivot (prime `5` or `7`), with pivot `5` not before position `5` (prime `11`); the pair
can be absent only after a small centre of a star; at most `p_pivot - 1` stages after a small centre
have the pair present. At stage `k` the paper's cost is

  `stageCost k = E[φ_q(number(kind, C, B, x, y, J) - 4 C cut) ; C + B + J < L]`,

where `C, B, J` are the numbers of successful centres, leaves and ordinary primes among the positions
`3, …, k - 1` (independent indicators with `Pr(I_i = 1) = 2P_i/(q_i d_i)`), `(x, y)` is the role of
stage `k`, and `φ_q(F) = (2F - t)₊ / d` (the cost `NDCS.phi` of `NDCS/Stage.lean` with `d = 2P - t`).
Only the mass `C + B + J < L` is claimed (the program keeps `L = 45` masses; the rest is the
`8^J / 4^L` tail of Section 8, as in `NDCS/GridCert.lean`).

## The proof

* `payoff_sound`: at every stage `W · stageCost k ≤ payoff …`. First the role exchange of Section 6.1
  (`NDCS.ListProg.canon_le`) moves the centre to the pivot and the leaves to the earliest positions;
  its hypotheses are the exchange inequalities of the count (`gCost_LO`, `gCost_CO`, `gCost_CL`, from
  `NDCS.number_leaf_ge`, `NDCS.number_centre_ge`, `NDCS.number_leafToCentre_ge`; the latter two only
  when the centre must be moved, which never happens with a pair subtraction) and the calculation
  check `probCheck` of the probabilities. Then the canonical positions are split into the slots and the
  ordinary positions (`bexp_append`, `bexp_ord`), the ordinary law is dominated by the stored binary
  upper law (`StoreInv`, from `CertStep.step_one_dominates`), and `payRec` enumerates the slots exactly.
* `dp_sound`: the dynamic program carries, for the state reached by the assignment, a value at least
  `W` times the sum of the stage costs so far. Hence

  `W · ∑_{3 ≤ k ≤ K} stageCost k ≤ dpValue kind pivot qs0 T W L`.

**Hypotheses.** Besides the admissibility of the assignment, the theorem uses `probCheck qs0 T K`
(the "calculation checks that the first four probabilities decrease and dominate all later ones" of
Section 6.1, i.e. the asserts `2*P*b <= q*d*a` of `no_singleton`), proved by kernel computation
for the first 100 stages only in `NDCS/ListProgEvalData.lean` (`probCheck_100`). The role exchange
needs no further hypothesis, but it needs the feasibility bounds `c + x ≤ C`, `b + y ≤ A` on the totals (the counts are not monotone beyond the rule's
designated elements, see `NDCS/ListCount.lean`), which the Python loop enforces.
-/
import NDCS.ListProg

namespace NDCS

namespace ListProg

open Finset CertStep GridCert

/-! ### Structural lemmas about the program -/

theorem dotGo_eq (s t : ℕ) : ∀ (zs hs : List ℕ) (acc : ℕ), zs.length = hs.length →
    dotGo s t zs hs acc =
      acc + ∑ j ∈ range zs.length, zs.getD j 0 * (2 * (hs.getD j 0 - s) - t)
  | [], _, acc, _ => by simp [dotGo]
  | _ :: _, [], acc, h => by simp at h
  | z :: zs, h :: hs, acc, hl => by
    simp only [dotGo, force_eq, List.length_cons] at hl ⊢
    rw [dotGo_eq s t zs hs _ (by omega), sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem uGet_eq (f : ℕ → ℕ → ℕ) (c b ac ab : ℕ) : uGet f (uMemo f c b) c b ac ab = f ac ab := by
  unfold uGet
  split_ifs with h
  · unfold uMemo
    have hb : 0 < b + 1 := by omega
    have hlt : ac * (b + 1) + ab < (c + 1) * (b + 1) := by nlinarith
    rw [getD_eq_get _ _ _ (by simpa using hlt)]
    simp only [List.getElem_map, List.getElem_range]
    have h1 : (ac * (b + 1) + ab) / (b + 1) = ac := by
      rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (by omega), zero_add]
    have h2 : (ac * (b + 1) + ab) % (b + 1) = ab := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
  · rfl

/-- The memo is correct: every entry is the payoff of its key. -/
def MemoOK (pay : ℕ → ℕ → ℕ → ℕ → ℕ) (m : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) : Prop :=
  ∀ e ∈ m, e.2 = pay e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2

theorem memoOpts_ok (pay : ℕ → ℕ → ℕ → ℕ → ℕ) (ok : ℕ → ℕ → ℕ → ℕ → Bool) (c b : ℕ) :
    ∀ (os : List (ℕ × ℕ)) (tail : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)), MemoOK pay tail →
      MemoOK pay (memoOpts pay ok c b os tail)
  | [], _, h => h
  | (r, cut) :: os, tail, h => by
    unfold memoOpts
    split_ifs
    · rw [force_eq]
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact memoOpts_ok pay ok c b os tail h e he
    · exact memoOpts_ok pay ok c b os tail h

theorem buildMemo_ok (pay : ℕ → ℕ → ℕ → ℕ → ℕ) (ok : ℕ → ℕ → ℕ → ℕ → Bool) :
    ∀ cbs, MemoOK pay (buildMemo pay ok cbs)
  | [] => fun _ h => absurd h List.not_mem_nil
  | (c, b) :: cbs => memoOpts_ok pay ok c b opts _ (buildMemo_ok pay ok cbs)

theorem memoGet_eq (pay : ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∀ (m : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)), MemoOK pay m →
      ∀ c b r cut, memoGet pay m c b r cut = pay c b r cut
  | [], _, _, _, _, _ => rfl
  | (key, w) :: m, h, c, b, r, cut => by
    unfold memoGet
    split_ifs with hk
    · have := h (key, w) (List.mem_cons_self ..)
      subst hk; exact this
    · exact memoGet_eq pay m (fun e he => h e (List.mem_cons_of_mem _ he)) c b r cut

theorem findLaw_mem : ∀ (store : Store) (S : List ℕ), S ∈ store.map Prod.fst →
    (S, findLaw store S) ∈ store
  | [], _, h => by simp at h
  | (S', u) :: rest, S, h => by
    unfold findLaw
    split_ifs with hs
    · subst hs; exact List.mem_cons_self ..
    · have : S ∈ rest.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h.symm hs
        · exact h
      exact List.mem_cons_of_mem _ (findLaw_mem rest S this)

/-- `l'` keeps every key of `l` with at least the same value. -/
def Dom (l l' : States) : Prop := ∀ key v, (key, v) ∈ l → ∃ v', v ≤ v' ∧ (key, v') ∈ l'

theorem Dom.refl (l : States) : Dom l l := fun _ v h => ⟨v, le_rfl, h⟩

theorem Dom.trans {l₁ l₂ l₃ : States} (h₁ : Dom l₁ l₂) (h₂ : Dom l₂ l₃) : Dom l₁ l₃ := by
  intro key v h
  obtain ⟨v', hv', h'⟩ := h₁ key v h
  obtain ⟨v'', hv'', h''⟩ := h₂ key v' h'
  exact ⟨v'', le_trans hv' hv'', h''⟩

theorem insMax_dom (key : ℕ × ℕ × ℕ) (v : ℕ) : ∀ l, Dom l (insMax key v l)
  | [] => fun _ _ h => absurd h List.not_mem_nil
  | (k', v') :: rest => by
    intro key' w h
    unfold insMax
    split_ifs with hk
    · rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨max v w, le_max_right _ _, List.mem_cons_self ..⟩
      · exact ⟨w, le_rfl, List.mem_cons_of_mem _ h⟩
    · rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨w, le_rfl, List.mem_cons_self ..⟩
      · obtain ⟨v'', hv, hm⟩ := insMax_dom key v rest key' w h
        exact ⟨v'', hv, List.mem_cons_of_mem _ hm⟩

theorem insMax_ge (key : ℕ × ℕ × ℕ) (v : ℕ) : ∀ l, ∃ v', v ≤ v' ∧ (key, v') ∈ insMax key v l
  | [] => ⟨v, le_rfl, List.mem_singleton_self _⟩
  | (k', v') :: rest => by
    unfold insMax
    split_ifs with hk
    · subst hk; exact ⟨max v v', le_max_left _ _, List.mem_cons_self ..⟩
    · obtain ⟨w, hw, hm⟩ := insMax_ge key v rest
      exact ⟨w, hw, List.mem_cons_of_mem _ hm⟩

theorem transOne_dom (kind : RuleKind) (pivot k : ℕ) (pay : ℕ → ℕ → ℕ → ℕ → ℕ) (c b u v : ℕ) :
    ∀ (os : List (ℕ × ℕ)) (acc : States), Dom acc (transOne kind pivot k pay c b u v os acc)
  | [], acc => Dom.refl acc
  | (r, cut) :: os, acc => by
    unfold transOne
    refine Dom.trans ?_ (transOne_dom kind pivot k pay c b u v os _)
    split_ifs
    · rw [force_eq]; exact insMax_dom _ _ acc
    · exact Dom.refl acc

theorem transOne_ge (kind : RuleKind) (pivot k : ℕ) (pay : ℕ → ℕ → ℕ → ℕ → ℕ) (c b u v r cut : ℕ)
    (hA : Allowed kind pivot k c b u r cut) :
    ∀ (os : List (ℕ × ℕ)) (acc : States), (r, cut) ∈ os →
      ∃ w, v + pay c b r cut ≤ w ∧
        ((c + xOf r, b + yOf r, nextU kind pivot c u cut), w) ∈
          transOne kind pivot k pay c b u v os acc
  | [], _, h => absurd h List.not_mem_nil
  | (r', cut') :: os, acc, h => by
    unfold transOne
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [if_pos hA, force_eq]
      obtain ⟨w, hw, hm⟩ := insMax_ge (c + xOf r, b + yOf r, nextU kind pivot c u cut)
        (v + pay c b r cut) acc
      obtain ⟨w', hw', hm'⟩ := transOne_dom kind pivot k pay c b u v os _ _ w hm
      exact ⟨w', le_trans hw hw', hm'⟩
    · exact transOne_ge kind pivot k pay c b u v r cut hA os _ h

theorem transAll_dom (kind : RuleKind) (pivot k : ℕ) (pay : ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∀ (st acc : States), Dom acc (transAll kind pivot k pay st acc)
  | [], acc => Dom.refl acc
  | ((c, b, u), v) :: st, acc =>
    Dom.trans (transOne_dom kind pivot k pay c b u v opts acc) (transAll_dom kind pivot k pay st _)

theorem transAll_ge (kind : RuleKind) (pivot k : ℕ) (pay : ℕ → ℕ → ℕ → ℕ → ℕ) (c b u v r cut : ℕ)
    (hA : Allowed kind pivot k c b u r cut) (hr : (r, cut) ∈ opts) :
    ∀ (st acc : States), ((c, b, u), v) ∈ st →
      ∃ w, v + pay c b r cut ≤ w ∧
        ((c + xOf r, b + yOf r, nextU kind pivot c u cut), w) ∈ transAll kind pivot k pay st acc
  | [], _, h => absurd h List.not_mem_nil
  | ((c', b', u'), v') :: st, acc, h => by
    unfold transAll
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨h1, rfl⟩ := Prod.mk.inj h
      obtain ⟨rfl, rfl, rfl⟩ := (show c = c' ∧ b = b' ∧ u = u' by
        simp only [Prod.mk.injEq] at h1; exact h1)
      obtain ⟨w, hw, hm⟩ := transOne_ge kind pivot k pay c b u v r cut hA opts acc hr
      obtain ⟨w', hw', hm'⟩ := transAll_dom kind pivot k pay st _ _ w hm
      exact ⟨w', le_trans hw hw', hm'⟩
    · exact transAll_ge kind pivot k pay c b u v r cut hA hr st _ h

theorem le_maxV : ∀ (st : States) (key : ℕ × ℕ × ℕ) (v : ℕ), (key, v) ∈ st → v ≤ maxV st
  | [], _, _, h => absurd h List.not_mem_nil
  | (k', v') :: st, key, v, h => by
    unfold maxV
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact le_max_left _ _
    · exact le_trans (le_maxV st key v h) (le_max_right _ _)

theorem stepStore_keys (k q P d : ℕ) : ∀ store : Store,
    (stepStore k q P d store).map Prod.fst = store.map Prod.fst
  | [] => rfl
  | (S, u) :: rest => by
    unfold stepStore
    split_ifs <;> simp [forceList_eq, stepStore_keys k q P d rest]

theorem mem_stepStore (k q P d : ℕ) : ∀ (store : Store) (e : List ℕ × List ℕ),
    e ∈ stepStore k q P d store →
      ∃ u, (e.1, u) ∈ store ∧ e.2 = if k ∈ e.1 then u else step u q P d 1
  | [], _, h => absurd h List.not_mem_nil
  | (S, u) :: rest, e, h => by
    unfold stepStore at h
    split_ifs at h with hk <;> rw [forceList_eq] at h <;> rcases List.mem_cons.mp h with h | h
    · subst h; exact ⟨u, List.mem_cons_self .., by simp [hk]⟩
    · obtain ⟨u', hu, he⟩ := mem_stepStore k q P d rest e h
      exact ⟨u', List.mem_cons_of_mem _ hu, he⟩
    · subst h; exact ⟨u, List.mem_cons_self .., by simp [hk]⟩
    · obtain ⟨u', hu, he⟩ := mem_stepStore k q P d rest e h
      exact ⟨u', List.mem_cons_of_mem _ hu, he⟩

/-! ### Positions, probabilities and the calculation check -/

/-- The success probability `a_i = 2 P_i / (q_i d_i)` at position `i`. -/
noncomputable def probAt (qs0 T : List ℕ) (i : ℕ) : ℝ :=
  (2 * (PAt qs0 i : ℝ)) / ((qAt qs0 i : ℝ) * (dAt qs0 T i : ℝ))

/-- All stages are primes `≥ 2`. -/
def Good (qs0 : List ℕ) : Prop := ∀ q ∈ qs0, 2 ≤ q

theorem qAt_ge (qs0 : List ℕ) (hq : Good qs0) (i : ℕ) (hi : i - 3 < qs0.length) :
    2 ≤ qAt qs0 i := by
  unfold qAt
  rw [getD_eq_get _ _ _ hi]
  exact hq _ (List.getElem_mem _)

theorem stage_ok_at (qs0 T : List ℕ) (hq : Good qs0) (i : ℕ) (hi : i - 3 < qs0.length) :
    0 < dAt qs0 T i ∧ 2 * PAt qs0 i ≤ qAt qs0 i * dAt qs0 T i ∧ 2 ≤ qAt qs0 i := by
  have h2 := qAt_ge qs0 hq i hi
  have := GridCert.stage_ok T i (qAt qs0 i) h2
  exact ⟨this.1, this.2, h2⟩

theorem probAt_mem (qs0 T : List ℕ) (hq : Good qs0) (i : ℕ) :
    0 ≤ probAt qs0 T i ∧ probAt qs0 T i ≤ 1 := by
  unfold probAt
  rcases Nat.lt_or_ge (i - 3) qs0.length with hi | hi
  · obtain ⟨hd, hx, h2⟩ := stage_ok_at qs0 T hq i hi
    have hy : (0 : ℝ) < (qAt qs0 i : ℝ) * (dAt qs0 T i : ℝ) := by
      have : (0 : ℝ) < qAt qs0 i := by exact_mod_cast (show 0 < qAt qs0 i by omega)
      have : (0 : ℝ) < dAt qs0 T i := by exact_mod_cast hd
      positivity
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hy]
    exact_mod_cast hx
  · have : qAt qs0 i = 0 := by unfold qAt; simp [List.getD_eq_getElem?_getD, hi]
    simp [this]

/-- **The calculation check of Section 6.1** (the asserts `2*P*b <= q*d*a` of `no_singleton`):
for every stage `s ≤ K` and every position `m ∈ {3, 4, 5, 6}` before it, `a_s ≤ a_m`. -/
def probCheck (qs0 T : List ℕ) (K : ℕ) : Bool :=
  (List.range' 4 (K - 3)).all fun s => [3, 4, 5, 6].all fun m =>
    !decide (m < s) ||
      decide (2 * PAt qs0 s * (qAt qs0 m * dAt qs0 T m) ≤ qAt qs0 s * dAt qs0 T s * (2 * PAt qs0 m))

theorem probCheck_spec (qs0 T : List ℕ) (hq : Good qs0) (K : ℕ) (hK : K ≤ 2 + qs0.length)
    (h : probCheck qs0 T K = true) :
    ∀ m s, 3 ≤ m → m ≤ 6 → m < s → s ≤ K → probAt qs0 T s ≤ probAt qs0 T m := by
  intro m s hm3 hm6 hms hsK
  unfold probCheck at h
  rw [List.all_eq_true] at h
  have hs := h s (by rw [List.mem_range'_1]; omega)
  rw [List.all_eq_true] at hs
  have hm := hs m (by simp; omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    decide_eq_true_eq] at hm
  rcases hm with hm | hm
  · omega
  obtain ⟨hdm, -, hqm⟩ := stage_ok_at qs0 T hq m (by omega)
  obtain ⟨hds, -, hqs⟩ := stage_ok_at qs0 T hq s (by omega)
  unfold probAt
  have h1 : (0 : ℝ) < (qAt qs0 s : ℝ) * (dAt qs0 T s : ℝ) := by
    have : (0 : ℝ) < qAt qs0 s := by exact_mod_cast (show 0 < qAt qs0 s by omega)
    have : (0 : ℝ) < dAt qs0 T s := by exact_mod_cast hds
    positivity
  have h2 : (0 : ℝ) < (qAt qs0 m : ℝ) * (dAt qs0 T m : ℝ) := by
    have : (0 : ℝ) < qAt qs0 m := by exact_mod_cast (show 0 < qAt qs0 m by omega)
    have : (0 : ℝ) < dAt qs0 T m := by exact_mod_cast hdm
    positivity
  rw [div_le_div_iff₀ h1 h2]
  have : ((2 * PAt qs0 s * (qAt qs0 m * dAt qs0 T m) : ℕ) : ℝ) ≤
      ((qAt qs0 s * dAt qs0 T s * (2 * PAt qs0 m) : ℕ) : ℝ) := by exact_mod_cast hm
  push_cast at this
  linarith

/-! ### The canonical positions: slots and ordinary positions -/

/-- The ordinary positions before `k` outside the slots `S`, the latest first. -/
def ordPos (S : List ℕ) (k : ℕ) : List ℕ := ((before k).filter fun i => decide (i ∉ S)).reverse

/-- Their probabilities. -/
noncomputable def ordProbs (qs0 T : List ℕ) (S : List ℕ) (k : ℕ) : List ℝ :=
  (ordPos S k).map (probAt qs0 T)

theorem before_succ (k : ℕ) (hk : 3 ≤ k) : before (k + 1) = before k ++ [k] := by
  unfold before
  rw [show k + 1 - 3 = (k - 3) + 1 by omega, List.range'_concat]
  congr 2; omega

theorem ordPos_succ (S : List ℕ) (k : ℕ) (hk : 3 ≤ k) :
    ordPos S (k + 1) = if k ∈ S then ordPos S k else k :: ordPos S k := by
  unfold ordPos
  rw [before_succ k hk, List.filter_append]
  split_ifs with h <;> simp [h]

theorem canon_perm (P S : List ℕ) (prob : ℕ → ℝ) (ρ : ℕ → Role) (hP : P.Nodup) (hS : S.Nodup)
    (hsub : ∀ i ∈ S, i ∈ P) (hord : ∀ i ∈ P, i ∉ S → ρ i = .ord) :
    (posList P prob ρ).Perm
      (posList S prob ρ ++ ordList (((P.filter fun i => decide (i ∉ S)).reverse).map prob)) := by
  have h1 := (List.filter_append_perm (fun i => decide (i ∈ S)) P).symm
  have h2 : (P.filter fun i => decide (i ∈ S)).Perm S := by
    refine (List.perm_ext_iff_of_nodup (List.Nodup.filter _ hP) hS).mpr ?_
    intro a
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩
  have h3 : (P.filter fun i => !decide (i ∈ S)) = P.filter fun i => decide (i ∉ S) := by
    congr 1; funext i; simp
  rw [h3] at h1
  unfold posList
  refine (h1.map (fun i => (prob i, ρ i))).trans ?_
  rw [List.map_append]
  refine List.Perm.append (h2.map _) ?_
  have e : ((P.filter fun i => decide (i ∉ S)).map fun i => (prob i, ρ i)) =
      ((P.filter fun i => decide (i ∉ S)).map fun i => (prob i, Role.ord)) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_filter] at hi
    rw [hord i hi.1 (by simpa using hi.2)]
  rw [e]
  unfold ordList
  rw [List.map_reverse, List.map_reverse, List.map_map]
  exact (List.reverse_perm _).symm

/-! ### The store of laws -/

/-- Every stored law dominates `W` times the law of the number of successes at the ordinary
positions before `k` outside its slot set, at every index below `L`. -/
def StoreInv (qs0 T : List ℕ) (W L k : ℕ) (store : Store) : Prop :=
  store.map Prod.fst = storeKeys ∧ ∀ e ∈ store, e.2.length = L ∧
    ∀ j < L, (W : ℝ) * lawR (ordProbs qs0 T e.1 k) j ≤ (e.2.getD j 0 : ℝ)

theorem storeInv_init (qs0 T : List ℕ) (W L : ℕ) (hL : 1 ≤ L) :
    StoreInv qs0 T W L 3 (initStore W L) := by
  refine ⟨by simp [initStore, storeKeys], ?_⟩
  intro e he
  simp only [initStore, List.mem_map] at he
  obtain ⟨S, -, rfl⟩ := he
  refine ⟨initial_length W L hL, ?_⟩
  intro j _
  have : ordProbs qs0 T S 3 = [] := by simp [ordProbs, ordPos, before]
  rw [this]
  simp only [lawR, delta0]
  cases j with
  | zero => simp [initial]
  | succ j => simp

theorem conv_smul' (p v : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    c * conv p v j = conv p (fun i => c * v i) j := by
  unfold conv; rw [mul_sum]; apply sum_congr rfl; intro i _; ring

theorem storeInv_step (qs0 T : List ℕ) (hq : Good qs0) (W L k : ℕ) (hk : 3 ≤ k)
    (hkl : k - 3 < qs0.length) (store : Store) (h : StoreInv qs0 T W L k store) :
    StoreInv qs0 T W L (k + 1)
      (stepStore k (qAt qs0 k) (PAt qs0 k) (dAt qs0 T k) store) := by
  obtain ⟨hkeys, hinv⟩ := h
  obtain ⟨hd, hx, h2⟩ := stage_ok_at qs0 T hq k hkl
  refine ⟨by rw [stepStore_keys]; exact hkeys, ?_⟩
  intro e he
  obtain ⟨u, hu, he2⟩ := mem_stepStore _ _ _ _ store e he
  obtain ⟨hlen, hdom⟩ := hinv _ hu
  have hord : ordProbs qs0 T e.1 (k + 1) =
      if k ∈ e.1 then ordProbs qs0 T e.1 k else probAt qs0 T k :: ordProbs qs0 T e.1 k := by
    unfold ordProbs; rw [ordPos_succ _ _ hk]; split_ifs <;> simp
  rw [he2, hord]
  split_ifs with hkS
  · exact ⟨hlen, hdom⟩
  · refine ⟨by rw [step_length]; exact hlen, ?_⟩
    intro j hj
    simp only [lawR]
    rw [conv_smul']
    exact step_one_dominates (qAt qs0 k) (PAt qs0 k) (dAt qs0 T k)
      (Nat.mul_pos (by omega) hd) hx u _ (fun i hi => hdom i (hlen ▸ hi)) j (hlen ▸ hj)

/-! ### The stage cost and the exchange inequalities -/

/-- The cost `φ_q(number(kind, c, b, x, y, j) - 4 c cut)` on `c + b + j < L`, and `0` beyond. -/
noncomputable def gCost (kind : RuleKind) (x y cut t d L : ℕ) : Cost3 := fun c b j =>
  if c + b + j < L then ((2 * (numberNat kind c b x y j - 4 * c * cut) - t : ℕ) : ℝ) / d else 0

theorem gCost_nonneg (kind : RuleKind) (x y cut t d L c b j : ℕ) :
    0 ≤ gCost kind x y cut t d L c b j := by
  unfold gCost; split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem cost_mono {N N' s t : ℕ} (d : ℕ) (h : N ≤ N') :
    ((2 * (N - s) - t : ℕ) : ℝ) / d ≤ ((2 * (N' - s) - t : ℕ) : ℝ) / d := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right h _)) _

/-- Ordinary success to leaf success (`NDCS.number_leaf_ge`). -/
theorem gCost_LO (kind : RuleKind) (x y cut t d L c b j : ℕ) (hxy : x + y ≤ 1)
    (hc : c + x ≤ kind.nC) (hb : b + 1 + y ≤ kind.nL) :
    gCost kind x y cut t d L c b (j + 1) ≤ gCost kind x y cut t d L c (b + 1) j := by
  unfold gCost
  rw [show c + b + (j + 1) = c + (b + 1) + j by ring]
  split_ifs
  · exact cost_mono d (number_leaf_ge hxy hc hb)
  · exact le_rfl

/-- Ordinary success to centre success (`NDCS.number_centre_ge`), without pair subtraction. -/
theorem gCost_CO (kind : RuleKind) (x y t d L c b j : ℕ)
    (hc : c + 1 + x ≤ kind.nC) (hb : b + y ≤ kind.nL) :
    gCost kind x y 0 t d L c b (j + 1) ≤ gCost kind x y 0 t d L (c + 1) b j := by
  unfold gCost
  rw [show c + b + (j + 1) = c + 1 + b + j by ring]
  split_ifs
  · simp only [mul_zero, Nat.sub_zero]
    have := cost_mono (s := 0) (t := t) d (number_centre_ge (j := j) hc hb)
    simpa using this
  · exact le_rfl

/-- Leaf success to centre success (`NDCS.number_leafToCentre_ge`), without pair subtraction. -/
theorem gCost_CL (kind : RuleKind) (x y t d L c b j : ℕ)
    (hc : c + 1 + x ≤ kind.nC) (hb : b + 1 + y ≤ kind.nL) :
    gCost kind x y 0 t d L c (b + 1) j ≤ gCost kind x y 0 t d L (c + 1) b j := by
  unfold gCost
  rw [show c + (b + 1) + j = c + 1 + b + j by ring]
  split_ifs
  · simp only [mul_zero, Nat.sub_zero]
    have := cost_mono (s := 0) (t := t) d (number_leafToCentre_ge (j := j) hc hb)
    simpa using this
  · exact le_rfl

/-! ### The enumeration of the slots -/

theorem payRec_sound (qs0 T : List ℕ) (hq : Good qs0) (ρ : ℕ → Role) (ug : ℕ → ℕ → ℕ) (W d : ℕ) :
    ∀ (S : List ℕ) (G : Cost3) (ac0 ab0 : ℕ), (∀ i ∈ S, ρ i ≠ .ord ∧ i - 3 < qs0.length) →
      (∀ ac ab, ac ≤ cntR .centre (posList S (probAt qs0 T) ρ) →
        ab ≤ cntR .leaf (posList S (probAt qs0 T) ρ) →
        (W * d : ℝ) * G ac ab 0 ≤ ug (ac0 + ac) (ab0 + ab)) →
      (W * d : ℝ) * den qs0 T S * bexp (posList S (probAt qs0 T) ρ) G ≤
        payRec qs0 T ρ ug S ac0 ab0
  | [], G, ac0, ab0, _, hG => by
    have := hG 0 0 (Nat.zero_le _) (Nat.zero_le _)
    simp only [den, List.map_nil, List.prod_nil, posList, bexp_nil, payRec, add_zero] at this ⊢
    simpa using this
  | i :: S, G, ac0, ab0, hS, hG => by
    obtain ⟨hio, hil⟩ := hS i (List.mem_cons_self ..)
    obtain ⟨hd, hx, h2⟩ := stage_ok_at qs0 T hq i hil
    have hS' : ∀ i' ∈ S, ρ i' ≠ .ord ∧ i' - 3 < qs0.length :=
      fun i' h => hS i' (List.mem_cons_of_mem _ h)
    have hcons : posList (i :: S) (probAt qs0 T) ρ = (probAt qs0 T i, ρ i) :: posList S (probAt qs0 T) ρ :=
      rfl
    have hcc := cntR_cons .centre (probAt qs0 T i, ρ i) (posList S (probAt qs0 T) ρ)
    have hcl := cntR_cons .leaf (probAt qs0 T i, ρ i) (posList S (probAt qs0 T) ρ)
    rw [← hcons] at hcc hcl
    have IH0 := payRec_sound qs0 T hq ρ ug W d S G ac0 ab0 hS' (fun ac ab ha hb =>
      hG ac ab (by omega) (by omega))
    have IH1 := payRec_sound qs0 T hq ρ ug W d S ((ρ i).shift G)
      (ac0 + if ρ i = .centre then 1 else 0) (ab0 + if ρ i = .leaf then 1 else 0) hS' (by
        intro ac ab ha hb
        cases hr : ρ i
        · rw [hr] at hcc hcl
          simp only [Role.shift, if_true, if_neg (show Role.centre ≠ Role.leaf by decide)] at hcc hcl ⊢
          have := hG (ac + 1) ab (by omega) (by omega)
          rw [show ac0 + 1 + ac = ac0 + (ac + 1) by ring, show ab0 + 0 + ab = ab0 + ab by ring]
          exact this
        · rw [hr] at hcc hcl
          simp only [Role.shift, if_true, if_neg (show Role.leaf ≠ Role.centre by decide)] at hcc hcl ⊢
          have := hG ac (ab + 1) (by omega) (by omega)
          rw [show ab0 + 1 + ab = ab0 + (ab + 1) by ring, show ac0 + 0 + ac = ac0 + ac by ring]
          exact this
        · exact absurd hr hio)
    rw [hcons, bexp_cons]
    simp only [payRec, force_eq, den, List.map_cons, List.prod_cons]
    simp only [den] at IH0 IH1
    set B0 := bexp (posList S (probAt qs0 T) ρ) G
    set B1 := bexp (posList S (probAt qs0 T) ρ) ((ρ i).shift G)
    set D := ((S.map fun i => qAt qs0 i * dAt qs0 T i).prod : ℕ)
    set p0 := payRec qs0 T ρ ug S ac0 ab0
    set p1 := payRec qs0 T ρ ug S (ac0 + if ρ i = .centre then 1 else 0)
      (ab0 + if ρ i = .leaf then 1 else 0)
    have hy : (0 : ℝ) < (qAt qs0 i : ℝ) * (dAt qs0 T i : ℝ) := by
      have : (0 : ℝ) < qAt qs0 i := by exact_mod_cast (show 0 < qAt qs0 i by omega)
      have : (0 : ℝ) < dAt qs0 T i := by exact_mod_cast hd
      positivity
    have hxR : (2 * (PAt qs0 i : ℝ)) ≤ (qAt qs0 i : ℝ) * (dAt qs0 T i : ℝ) := by
      exact_mod_cast hx
    have key : (W * d : ℝ) * ((qAt qs0 i * dAt qs0 T i * D : ℕ) : ℝ) *
        ((1 - probAt qs0 T i) * B0 + probAt qs0 T i * B1) =
        ((qAt qs0 i : ℝ) * (dAt qs0 T i : ℝ) - 2 * (PAt qs0 i : ℝ)) * ((W * d : ℝ) * D * B0) +
          (2 * (PAt qs0 i : ℝ)) * ((W * d : ℝ) * D * B1) := by
      unfold probAt
      push_cast
      field_simp
    rw [key]
    push_cast
    rw [Nat.cast_sub hx]
    push_cast
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left IH0 (by linarith)
    · exact mul_le_mul_of_nonneg_left IH1 (by positivity)

/-! ### Assignments of roles -/

/-- The code of a role in the program. -/
def codeOf : Role → ℕ
  | .ord => 0
  | .centre => 1
  | .leaf => 2

theorem xOf_codeOf (r : Role) : xOf (codeOf r) = if r = .centre then 1 else 0 := by
  cases r <;> rfl

theorem yOf_codeOf (r : Role) : yOf (codeOf r) = if r = .leaf then 1 else 0 := by
  cases r <;> rfl

/-- **The paper's cost at stage `k`** for the roles `ρ` and the pair indicator `cutF`:
`E[φ_q(number(kind, C, B, x, y, J) - 4 C cut) ; C + B + J < L]` over independent successes of the
positions `3, …, k - 1` with probabilities `a_i = 2P_i/(q_i d_i)`. -/
noncomputable def stageCost (kind : RuleKind) (qs0 T : List ℕ) (L : ℕ) (ρ : ℕ → Role)
    (cutF : ℕ → ℕ) (k : ℕ) : ℝ :=
  bexp (posList (before k) (probAt qs0 T) ρ)
    (gCost kind (xOf (codeOf (ρ k))) (yOf (codeOf (ρ k))) (cutF k) (tAt qs0 T k) (dAt qs0 T k) L)

/-- Centres assigned before stage `k`. -/
def stC (ρ : ℕ → Role) (k : ℕ) : ℕ := (before k).countP fun i => decide (ρ i = .centre)

/-- Leaves assigned before stage `k`. -/
def stB (ρ : ℕ → Role) (k : ℕ) : ℕ := (before k).countP fun i => decide (ρ i = .leaf)

/-- Pair slots used before stage `k` (stages after a small centre of a star with the pair present). -/
def stU (kind : RuleKind) (pivot : ℕ) (cutF : ℕ → ℕ) (k : ℕ) : ℕ :=
  (before k).countP fun i => decide (kind = .star ∧ pivot < 5 ∧ pivot < i ∧ cutF i = 0)

/-- **Admissible assignments** of roles for the label `(kind, pivot)` on the stages `3, …, K`. -/
structure Admissible (kind : RuleKind) (pivot K : ℕ) (ρ : ℕ → Role) (cutF : ℕ → ℕ) : Prop where
  piv : 3 ≤ pivot ∧ pivot ≤ 5
  piv3 : kind ≠ .star → pivot = 3
  centres : stC ρ (K + 1) ≤ kind.nC
  leaves : stB ρ (K + 1) ≤ kind.nL
  small : kind = .star → pivot < 5 → ∀ i ∈ before (K + 1), ρ i = .centre ↔ i = pivot
  large : kind = .star → pivot = 5 → ∀ i ∈ before (K + 1), ρ i = .centre → 5 ≤ i
  cut : ∀ i ∈ before (K + 1), cutF i = 0 ∨ (cutF i = 1 ∧ kind = .star ∧ pivot < 5 ∧ pivot < i)
  cap : kind = .star → pivot < 5 → stU kind pivot cutF (K + 1) ≤ capOf pivot

theorem rk_nL_le (k : RuleKind) : k.nL ≤ 3 := by cases k <;> simp [RuleKind.nL]


theorem before_length (k : ℕ) : (before k).length = k - 3 := by simp [before]

theorem count_disjoint (f g : ℕ → Bool) (h : ∀ i, ¬ (f i = true ∧ g i = true)) :
    ∀ P : List ℕ, P.countP f + P.countP g ≤ P.length
  | [] => by simp
  | a :: P => by
    have := count_disjoint f g h P
    have ha := h a
    simp only [List.countP_cons, List.length_cons]
    split_ifs <;> simp_all <;> omega

theorem countP_ne (P : List ℕ) (hnd : P.Nodup) {a : ℕ} (ha : a ∈ P) :
    P.countP (fun i => decide (i ≠ a)) = P.length - 1 := by
  have h1 := List.length_eq_countP_add_countP (fun i => decide (i = a)) (l := P)
  have h2 : P.countP (fun i => decide (i = a)) = 1 := by
    rw [← List.count_eq_one_of_mem hnd ha, List.count_eq_countP]
    exact List.countP_congr fun i _ => by simp
  have h3 : P.countP (fun i => decide ¬(decide (i = a) = true)) =
      P.countP (fun i => decide (i ≠ a)) := List.countP_congr fun i _ => by simp
  omega

theorem leafSlots_mem {pivot c b i : ℕ} (h : i ∈ leafSlots pivot c b) : 3 ≤ i ∧ i ≤ 8 := by
  unfold leafSlots at h
  have := List.mem_filter.mp (List.mem_of_mem_take h)
  simp at this; omega

theorem canonRole_ne_ord {pivot c b i : ℕ} (hp : 3 ≤ pivot ∧ pivot ≤ 5)
    (h : canonRole pivot c b i ≠ .ord) : i ∈ before 9 := by
  rw [mem_before]
  unfold canonRole at h
  split_ifs at h with h1 h2
  · omega
  · exact (by have := leafSlots_mem h2; omega)
  · exact absurd rfl h

theorem slotSet_nodup (pivot c b : ℕ) : (slotSet pivot c b).Nodup :=
  List.Nodup.filter _ (before_nodup 9)

theorem mem_slotSet {pivot c b i : ℕ} (hp : 3 ≤ pivot ∧ pivot ≤ 5) :
    i ∈ slotSet pivot c b ↔ canonRole pivot c b i ≠ .ord := by
  unfold slotSet
  rw [List.mem_filter]
  constructor
  · intro h; simpa using h.2
  · intro h; exact ⟨canonRole_ne_ord hp h, by simpa using h⟩

set_option synthInstance.maxSize 2000 in
theorem slotSet_keys : ∀ pivot < 6, 3 ≤ pivot → ∀ c < 2, ∀ b < 4, slotSet pivot c b ∈ storeKeys := by
  decide

set_option synthInstance.maxSize 2000 in
theorem slotSet_counts : ∀ pivot < 6, 3 ≤ pivot → ∀ c < 2, ∀ b < 4,
    (slotSet pivot c b).countP (fun i => decide (canonRole pivot c b i = .centre)) = c ∧
    (slotSet pivot c b).countP (fun i => decide (canonRole pivot c b i = .leaf)) = b := by
  decide

theorem bexp_congr (l : List (ℝ × Role)) {g₁ g₂ : Cost3} (h : g₁ = g₂) : bexp l g₁ = bexp l g₂ := by
  rw [h]

/-! ### One transition -/

theorem prod_pos_nat : ∀ l : List ℕ, (∀ a ∈ l, 0 < a) → 0 < l.prod
  | [], _ => by simp
  | a :: l, h => by
    rw [List.prod_cons]
    exact Nat.mul_pos (h a (List.mem_cons_self ..)) (prod_pos_nat l fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **Soundness of the payoff.** At a stage `k ≤ K` with the state `(stC ρ k, stB ρ k)` of an
admissible assignment, `W` times the paper's stage cost is at most the payoff of the transition with
the actual role and pair indicator. -/
theorem payoff_sound (kind : RuleKind) (pivot : ℕ) (qs0 T : List ℕ) (hq : Good qs0) (W L k K : ℕ)
    (hk3 : 3 ≤ k) (hkK : k ≤ K) (hK : K ≤ 2 + qs0.length) (hpc : probCheck qs0 T K = true)
    (ρ : ℕ → Role) (cutF : ℕ → ℕ) (hA : Admissible kind pivot K ρ cutF) (store : Store)
    (hS : StoreInv qs0 T W L k store)
    (hcx : stC ρ k + xOf (codeOf (ρ k)) ≤ kind.nC) (hby : stB ρ k + yOf (codeOf (ρ k)) ≤ kind.nL)
    (hcut : cutF k = 0 ∨ (kind = .star ∧ pivot < 5)) :
    (W : ℝ) * stageCost kind qs0 T L ρ cutF k ≤
      payoff pivot (numTab kind L) qs0 T store (tAt qs0 T k) (dAt qs0 T k) (stC ρ k) (stB ρ k)
        (codeOf (ρ k)) (cutF k) := by
  set c := stC ρ k with hc_def
  set b := stB ρ k with hb_def
  set r := codeOf (ρ k) with hr_def
  set x := xOf r
  set y := yOf r
  set cut := cutF k
  set t := tAt qs0 T k
  set d := dAt qs0 T k
  set prob := probAt qs0 T
  set g := gCost kind x y cut t d L with hg
  have hnd := before_nodup k
  have hkl : k - 3 < qs0.length := by omega
  obtain ⟨hd, -, -⟩ := stage_ok_at qs0 T hq k hkl
  have hpiv := hA.piv
  have hc1 : c ≤ 1 := le_trans (Nat.le_add_right _ _) (hcx.trans kind.nC_le_one)
  have hb3 : b ≤ 3 := le_trans (Nat.le_add_right _ _) (hby.trans (rk_nL_le kind))
  have hxy : x + y ≤ 1 := by
    simp only [x, y, r]; cases ρ k <;> simp [codeOf, xOf, yOf]
  have hbefK : ∀ i ∈ before k, i ∈ before (K + 1) := fun i hi => by
    rw [mem_before] at hi ⊢; omega
  -- centres are not before the pivot
  have hcpos : ∀ i ∈ before k, ρ i = .centre → pivot ≤ i := by
    intro i hi hic
    by_cases hs : kind = .star
    · rcases Nat.lt_or_ge pivot 5 with h5 | h5
      · exact le_of_eq ((hA.small hs h5 i (hbefK i hi)).mp hic).symm
      · have := hA.large hs (by omega) i (hbefK i hi) hic; omega
    · rw [hA.piv3 hs]; exact (mem_before.mp hi).1
  -- Step 1: the role exchange
  have hcanon : bexp (posList (before k) prob ρ) g ≤
      bexp (posList (before k) prob (canonRole pivot c b)) g := by
    refine canon_le k pivot c b prob g hpiv hc1 hb3 (probAt_mem qs0 T hq)
      (fun m s h3 h6 hms hsk => probCheck_spec qs0 T hq K hK hpc m s h3 h6 hms (by omega))
      ρ rfl rfl hcpos ?_ ?_
    · intro c' b' j hc' hb'
      exact gCost_LO kind x y cut t d L c' b' j hxy (by omega) (by omega)
    · by_cases hsm : kind = .star ∧ pivot < 5
      · left
        intro i hi hic
        exact (hA.small hsm.1 hsm.2 i (hbefK i hi)).mp hic
      · right
        have hc0 : cut = 0 := by
          rcases hcut with h | h
          · exact h
          · exact absurd h hsm
        rw [hg, hc0]
        exact ⟨fun c' b' j hc' hb' => gCost_CO kind x y t d L c' b' j (by omega) (by omega),
          fun c' b' j hc' hb' => gCost_CL kind x y t d L c' b' j (by omega) (by omega)⟩
  -- Step 2: the slots lie before `k`
  set S := slotSet pivot c b with hS_def
  have hpk : c = 1 → pivot < k := by
    intro h1
    obtain ⟨i0, hi0, hic⟩ := List.countP_pos_iff.mp (show 0 < c by omega)
    have := hcpos i0 hi0 (by simpa using hic)
    have := (mem_before.mp hi0).2
    omega
  have hcount : b ≤ (before k).countP (fun i => decide (c = 0 ∨ i ≠ pivot)) := by
    have hbB : b = (before k).countP (fun i => decide (ρ i = .leaf)) := rfl
    have hcC : c = (before k).countP (fun i => decide (ρ i = .centre)) := rfl
    have hdis := count_disjoint (fun i => decide (ρ i = .centre)) (fun i => decide (ρ i = .leaf))
      (fun i h => by
        obtain ⟨h1, h2⟩ := h
        simp only [decide_eq_true_eq] at h1 h2
        rw [h1] at h2; exact Role.noConfusion h2) (before k)
    rcases Nat.lt_or_ge c 1 with h0 | h1
    · have : c = 0 := by omega
      rw [List.countP_congr (q := fun _ => true) (fun i _ => by simp [this]), List.countP_true]
      omega
    · have h1' : c = 1 := by omega
      have hpb : pivot ∈ before k := mem_before.mpr ⟨hpiv.1, hpk h1'⟩
      rw [List.countP_congr (q := fun i => decide (i ≠ pivot)) (fun i _ => by simp [h1']),
        countP_ne _ hnd hpb]
      omega
  have hsub : ∀ i ∈ S, i ∈ before k := by
    intro i hi
    rw [hS_def, mem_slotSet hpiv] at hi
    unfold canonRole at hi
    split_ifs at hi with h1 h2
    · rw [h1.2]; exact mem_before.mpr ⟨hpiv.1, hpk h1.1⟩
    · exact leafSlots_fit (by omega) (by omega) (by omega) hcount h2
    · exact absurd rfl hi
  have hord : ∀ i ∈ before k, i ∉ S → canonRole pivot c b i = .ord := by
    intro i _ hi
    by_contra h
    exact hi ((mem_slotSet hpiv).mpr h)
  -- Step 3: split into slots and ordinary positions
  set O := ordProbs qs0 T S k with hO
  have hperm := canon_perm (before k) S prob (canonRole pivot c b) hnd (slotSet_nodup _ _ _) hsub
    hord
  set G : Cost3 := fun c' b' j => ∑ j' ∈ range L, lawR O j' * g (c' + 0) (b' + 0) (j + j') with hG
  have hsplit : bexp (posList (before k) prob (canonRole pivot c b)) g =
      bexp (posList S prob (canonRole pivot c b)) G := by
    rw [bexp_perm hperm, bexp_append]
    apply bexp_congr
    funext c' b' j
    have := bexp_ord O (fun c'' b'' j'' => g (c' + c'') (b' + b'') (j + j'')) L (by
      intro j'' hj''
      simp only [hg, gCost]
      rw [if_neg (by omega)])
    exact this
  -- Step 4: the payoff
  have hkeys : S ∈ store.map Prod.fst := by
    rw [hS.1]; exact slotSet_keys pivot (by omega) hpiv.1 c (by omega) b (by omega)
  set law := findLaw store S
  have hlaw := hS.2 _ (findLaw_mem store S hkeys)
  simp only at hlaw
  obtain ⟨hlawlen, hlawdom⟩ := hlaw
  set f := uFun (numTab kind L) law r cut t
  have hcounts := slotSet_counts pivot (by omega) hpiv.1 c (by omega) b (by omega)
  have hpay := payRec_sound qs0 T hq (canonRole pivot c b) (uGet f (uMemo f c b) c b) W d S G 0 0
    (fun i hi => ⟨(mem_slotSet hpiv).mp hi, by have := mem_before.mp (hsub i hi); omega⟩) (by
      intro ac ab hac hab
      rw [cntR_posList] at hac hab
      rw [hcounts.1] at hac
      rw [hcounts.2] at hab
      rw [uGet_eq, zero_add, zero_add]
      have hr3 : r < 3 := by simp only [r]; cases ρ k <;> simp [codeOf]
      have hrowlen := numTab_length kind L ac ab r (by omega) (by omega) hr3
      simp only [f, uFun]
      rw [dotGo_eq _ _ _ _ _ (by rw [hlawlen, hrowlen]), zero_add, hlawlen]
      simp only [hG]
      rw [mul_sum]
      push_cast
      apply sum_le_sum
      intro j hj
      have hjL := mem_range.mp hj
      rw [numTab_spec kind L ac ab r j (by omega) (by omega) hr3 hjL]
      have hgj : (d : ℝ) * g (ac + 0) (ab + 0) (0 + j) ≤
          ((2 * (numberNat kind ac ab x y j - 4 * ac * cut) - t : ℕ) : ℝ) := by
        simp only [hg, gCost, add_zero, zero_add]
        split_ifs
        · rw [mul_div_cancel₀ _ (by exact_mod_cast hd.ne')]
        · simp
      have hg0 : 0 ≤ (d : ℝ) * g (ac + 0) (ab + 0) (0 + j) :=
        mul_nonneg (Nat.cast_nonneg _) (gCost_nonneg _ _ _ _ _ _ _ _ _ _)
      have hl := hlawdom j hjL
      calc (W : ℝ) * d * (lawR O j * g (ac + 0) (ab + 0) (0 + j))
          = ((W : ℝ) * lawR O j) * ((d : ℝ) * g (ac + 0) (ab + 0) (0 + j)) := by ring
        _ ≤ (law.getD j 0 : ℝ) * ((d : ℝ) * g (ac + 0) (ab + 0) (0 + j)) :=
          mul_le_mul_of_nonneg_right hl hg0
        _ ≤ (law.getD j 0 : ℝ) *
            ((2 * (numberNat kind ac ab x y j - 4 * ac * cut) - t : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hgj (Nat.cast_nonneg _)
        _ = _ := rfl)
  -- Step 5: rounding
  have hden : 0 < den qs0 T S * d := by
    refine Nat.mul_pos ?_ hd
    unfold den
    apply prod_pos_nat
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    have hil : i - 3 < qs0.length := by have := mem_before.mp (hsub i hi); omega
    obtain ⟨hdi, -, hqi⟩ := stage_ok_at qs0 T hq i hil
    exact Nat.mul_pos (by omega) hdi
  unfold payoff
  simp only [forceList_eq]
  refine le_trans ?_ (le_cdiv _ _ hden)
  have hdenR : (0 : ℝ) < ((den qs0 T S * d : ℕ) : ℝ) := by exact_mod_cast hden
  rw [le_div_iff₀ hdenR]
  unfold stageCost
  have e1 : (W : ℝ) * bexp (posList (before k) (probAt qs0 T) ρ)
      (gCost kind (xOf (codeOf (ρ k))) (yOf (codeOf (ρ k))) (cutF k) (tAt qs0 T k)
        (dAt qs0 T k) L) = (W : ℝ) * bexp (posList (before k) prob ρ) g := rfl
  rw [e1]
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hcan := mul_le_mul_of_nonneg_left hcanon hW
  rw [hsplit] at hcan
  push_cast
  nlinarith [hcan, hpay, (by positivity : (0 : ℝ) ≤ (den qs0 T S : ℝ) * d)]

/-! ### The states of an assignment -/

theorem countP_before_succ (f : ℕ → Bool) (k : ℕ) (hk : 3 ≤ k) :
    (before (k + 1)).countP f = (before k).countP f + if f k then 1 else 0 := by
  rw [before_succ k hk, List.countP_append]
  simp [List.countP_cons]

theorem countP_before_mono (f : ℕ → Bool) (k : ℕ) : ∀ n, (before k).countP f ≤ (before (k + n)).countP f
  | 0 => le_rfl
  | n + 1 => by
    have ih := countP_before_mono f k n
    rcases Nat.lt_or_ge (k + n) 3 with h | h
    · have : before k = [] := by
        unfold before; rw [show k - 3 = 0 by omega]; rfl
      rw [this]; simp
    · rw [show k + (n + 1) = (k + n) + 1 by ring, countP_before_succ f _ h]
      omega

theorem countP_before_le (f : ℕ → Bool) {k m : ℕ} (h : k ≤ m) :
    (before k).countP f ≤ (before m).countP f := by
  have := countP_before_mono f k (m - k)
  rwa [show k + (m - k) = m by omega] at this

theorem stC_small (kind : RuleKind) (pivot K : ℕ) (ρ : ℕ → Role) (cutF : ℕ → ℕ)
    (hA : Admissible kind pivot K ρ cutF) (hs : kind = .star) (h5 : pivot < 5) (k : ℕ)
    (hk : k ≤ K + 1) : stC ρ k = if pivot < k then 1 else 0 := by
  unfold stC
  rw [List.countP_congr (q := fun i => decide (i = pivot)) (fun i hi => by
    have hi' : i ∈ before (K + 1) := by rw [mem_before] at hi ⊢; omega
    simp [hA.small hs h5 i hi'])]
  have e : (before k).countP (fun i => decide (i = pivot)) = (before k).count pivot := by
    rw [List.count_eq_countP]; exact List.countP_congr fun i _ => by simp
  rw [e]
  split_ifs with h
  · exact List.count_eq_one_of_mem (before_nodup k) (mem_before.mpr ⟨hA.piv.1, h⟩)
  · exact List.count_eq_zero_of_not_mem (fun hm => h (mem_before.mp hm).2)

theorem stC_succ (ρ : ℕ → Role) (k : ℕ) (hk : 3 ≤ k) :
    stC ρ (k + 1) = stC ρ k + xOf (codeOf (ρ k)) := by
  unfold stC; rw [countP_before_succ _ _ hk, xOf_codeOf]; simp

theorem stB_succ (ρ : ℕ → Role) (k : ℕ) (hk : 3 ≤ k) :
    stB ρ (k + 1) = stB ρ k + yOf (codeOf (ρ k)) := by
  unfold stB; rw [countP_before_succ _ _ hk, yOf_codeOf]; simp

theorem nextU_eq (kind : RuleKind) (pivot K : ℕ) (ρ : ℕ → Role) (cutF : ℕ → ℕ)
    (hA : Admissible kind pivot K ρ cutF) (k : ℕ) (hk : 3 ≤ k) (hkK : k ≤ K) :
    nextU kind pivot (stC ρ k) (stU kind pivot cutF k) (cutF k) = stU kind pivot cutF (k + 1) := by
  unfold nextU
  conv_rhs => unfold stU
  rw [countP_before_succ _ _ hk]
  unfold stU
  congr 1
  by_cases hs : kind = .star ∧ pivot < 5
  · rw [stC_small kind pivot K ρ cutF hA hs.1 hs.2 k (by omega)]
    by_cases hp : pivot < k <;> simp [hs.1, hs.2, hp]
  · have : ¬ (kind = .star ∧ pivot < 5 ∧ pivot < k ∧ cutF k = 0) := fun h => hs ⟨h.1, h.2.1⟩
    rw [if_neg (fun h => hs ⟨h.1, h.2.2.1⟩)]
    simp only [decide_eq_true_eq]
    rw [if_neg this]

theorem allowed_of_admissible (kind : RuleKind) (pivot K : ℕ) (ρ : ℕ → Role) (cutF : ℕ → ℕ)
    (hA : Admissible kind pivot K ρ cutF) (k : ℕ) (hk : 3 ≤ k) (hkK : k ≤ K) :
    Allowed kind pivot k (stC ρ k) (stB ρ k) (stU kind pivot cutF k) (codeOf (ρ k)) (cutF k) := by
  have hkb : k ∈ before (K + 1) := mem_before.mpr ⟨hk, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← stC_succ ρ k hk]
    exact le_trans (countP_before_le _ (by omega)) hA.centres
  · rw [← stB_succ ρ k hk]
    exact le_trans (countP_before_le _ (by omega)) hA.leaves
  · intro hs
    refine ⟨fun h5 => ?_, fun h5 hx => ?_⟩
    · rw [xOf_codeOf]
      have := hA.small hs h5 k hkb
      by_cases hkp : k = pivot
      · rw [if_pos (this.mpr hkp), if_pos hkp]
      · rw [if_neg (fun h => hkp (this.mp h)), if_neg hkp]
    · rw [xOf_codeOf] at hx
      split_ifs at hx with hc
      exact hA.large hs h5 k hkb hc
  · rcases hA.cut k hkb with h | ⟨h1, hs, h5, hpk⟩
    · exact Or.inl h
    · right
      refine ⟨h1, hs, ?_, h5⟩
      rw [stC_small kind pivot K ρ cutF hA hs h5 k (by omega), if_pos hpk]
  · rw [nextU_eq kind pivot K ρ cutF hA k hk hkK]
    by_cases hs : kind = .star ∧ pivot < 5
    · exact le_trans (countP_before_le _ (by omega)) (hA.cap hs.1 hs.2)
    · have : stU kind pivot cutF (k + 1) = 0 := by
        unfold stU
        rw [List.countP_eq_zero]
        intro i _ h
        simp only [decide_eq_true_eq] at h
        exact hs ⟨h.1, h.2.1⟩
      rw [this]; exact Nat.zero_le _

/-! ### The dynamic program -/

theorem drop_cons_qAt {qs0 qs : List ℕ} {q n : ℕ} (h : qs0.drop n = q :: qs) :
    qs0.getD n 0 = q ∧ n < qs0.length ∧ qs0.drop (n + 1) = qs := by
  have h1 : qs0[n]? = some q := by
    have := congrArg (fun l => l[0]?) h
    simpa [List.getElem?_drop] using this
  refine ⟨by simp [List.getD_eq_getElem?_getD, h1], ?_, ?_⟩
  · exact (List.getElem?_eq_some_iff.mp h1).1
  · rw [← List.drop_drop, h]; rfl

theorem dpGo_sound (kind : RuleKind) (pivot : ℕ) (qs0 T : List ℕ) (hq : Good qs0) (W L K : ℕ)
    (hK : K = 2 + qs0.length) (hpc : probCheck qs0 T K = true) (ρ : ℕ → Role) (cutF : ℕ → ℕ)
    (hA : Admissible kind pivot K ρ cutF) :
    ∀ (qs : List ℕ) (k : ℕ) (store : Store) (st : States), 3 ≤ k → qs0.drop (k - 3) = qs →
      k + qs.length = K + 1 → StoreInv qs0 T W L k store →
      (∃ v, ((stC ρ k, stB ρ k, stU kind pivot cutF k), v) ∈ st ∧
        (W : ℝ) * ∑ i ∈ Ico 3 k, stageCost kind qs0 T L ρ cutF i ≤ v) →
      (W : ℝ) * ∑ i ∈ Ico 3 (K + 1), stageCost kind qs0 T L ρ cutF i ≤
        maxV (dpGo kind pivot (numTab kind L) qs0 T qs k store st)
  | [], k, store, st, _, _, hlen, _, ⟨v, hv, hb⟩ => by
    simp only [List.length_nil, add_zero] at hlen
    subst hlen
    simp only [dpGo]
    exact le_trans hb (by exact_mod_cast le_maxV st _ v hv)
  | q :: qs, k, store, st, hk, hdrop, hlen, hS, ⟨v, hv, hb⟩ => by
    obtain ⟨hqk, hkl, hdrop'⟩ := drop_cons_qAt hdrop
    have hqk' : qAt qs0 k = q := hqk
    simp only [List.length_cons] at hlen
    have hkK : k ≤ K := by omega
    simp only [dpGo, force_eq]
    have hP : stageP q = PAt qs0 k := by rw [← hqk']; rfl
    have ht : stageT T k (PAt qs0 k) = tAt qs0 T k := rfl
    have hd : 2 * PAt qs0 k - tAt qs0 T k = dAt qs0 T k := rfl
    rw [hP, ht, hd]
    have hstep := storeInv_step qs0 T hq W L k hk hkl store hS
    rw [hqk'] at hstep
    apply dpGo_sound kind pivot qs0 T hq W L K hK hpc ρ cutF hA qs (k + 1) _ _ (by omega)
      (by rw [show k + 1 - 3 = k - 3 + 1 by omega]; exact hdrop') (by omega) hstep
    -- the transition with the actual role
    have hAl := allowed_of_admissible kind pivot K ρ cutF hA k hk hkK
    have hr : (codeOf (ρ k), cutF k) ∈ opts := by
      have hc := hA.cut k (mem_before.mpr ⟨hk, by omega⟩)
      have hc' : cutF k = 0 ∨ cutF k = 1 := by rcases hc with h | h; exact Or.inl h; exact Or.inr h.1
      unfold opts
      cases ρ k <;> rcases hc' with h | h <;> simp [codeOf, h]
    set pay := payoff pivot (numTab kind L) qs0 T store (tAt qs0 T k) (dAt qs0 T k)
    obtain ⟨w, hw, hm⟩ := transAll_ge kind pivot k
      (memoGet pay (buildMemo pay (fun c b r cut => decide (Allowed kind pivot k c b 0 r cut))
        (cbsOf st))) _ _ _ v _ _ hAl hr st [] hv
    rw [memoGet_eq pay _ (buildMemo_ok _ _ _)] at hw
    refine ⟨w, ?_, ?_⟩
    · unfold stageDP
      rw [← stC_succ ρ k hk, ← stB_succ ρ k hk, nextU_eq kind pivot K ρ cutF hA k hk hkK] at hm
      exact hm
    · have hcut : cutF k = 0 ∨ (kind = .star ∧ pivot < 5) := by
        rcases hA.cut k (mem_before.mpr ⟨hk, by omega⟩) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.2.1, h.2.2.1⟩
      have hpay := payoff_sound kind pivot qs0 T hq W L k K hk hkK (by omega) hpc ρ cutF hA store hS
        hAl.1 hAl.2.1 hcut
      rw [Finset.sum_Ico_succ_top hk, mul_add]
      have : ((v + pay (stC ρ k) (stB ρ k) (codeOf (ρ k)) (cutF k) : ℕ) : ℝ) ≤ w := by
        exact_mod_cast hw
      push_cast at this
      linarith

/-- **Soundness of the dynamic program (Section 6.1).** For every admissible assignment of roles
(and of absent pairs) on the stages `3, …, K = 2 + |qs0|`, `W` times the sum of the paper's binary
stage costs (truncated at `C + B + J < L`) is at most the value of the program, provided the
calculation check `probCheck` holds. -/
theorem dp_sound (kind : RuleKind) (pivot : ℕ) (qs0 T : List ℕ) (hq : Good qs0) (W L : ℕ)
    (hL : 1 ≤ L) (hpc : probCheck qs0 T (2 + qs0.length) = true) (ρ : ℕ → Role) (cutF : ℕ → ℕ)
    (hA : Admissible kind pivot (2 + qs0.length) ρ cutF) :
    (W : ℝ) * ∑ k ∈ Ico 3 (3 + qs0.length), stageCost kind qs0 T L ρ cutF k ≤
      dpValue kind pivot qs0 T W L := by
  have h := dpGo_sound kind pivot qs0 T hq W L (2 + qs0.length) rfl hpc ρ cutF hA qs0 3
    (initStore W L) [((0, 0, 0), 0)] le_rfl rfl (by omega) (storeInv_init qs0 T W L hL)
    ⟨0, by simp [stC, stB, stU, before], by simp⟩
  rw [show 2 + qs0.length + 1 = 3 + qs0.length by ring] at h
  exact h

end ListProg

end NDCS
