/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the dynamic program for singleton-free lists (finite part)

This file writes the dynamic program of `no_singleton` in
`verification/experiments/verify_general.py` (Section 6 of the paper, "Intersecting lists without
singletons") as a kernel-evaluable `ℕ`-valued Lean program. Its soundness is proved in
`NDCS/ListProgSound.lean`, the higher-exponent corrections and the savings are in
`NDCS/ListProgCorr.lean`, and the kernel evaluation on the first 100 stages is in
`NDCS/ListProgEvalData.lean` and the per-label files `NDCS/ListProgEval*.lean`.

## Labels, roles and states

A label is a rule kind (`NDCS.RuleKind`: rank4, triple, pair, fork, triangle, star) and a pivot:
`3` for every kind except the star, which is run with the pivots `3, 4, 5` (centre `5`, centre `7`,
centre at least `11`). Roles are coded `0` (ordinary), `1` (centre), `2` (leaf); `xOf`, `yOf` give the
pair `(x, y)` of the paper. A state is `(c, b, u)`: centres and leaves assigned so far (successful or
not) and pair slots used, with the maximal cumulative cost.

At stage `k` a transition with current role `r` and `cut ∈ {0, 1}` (pair absent) is `allowed` exactly as
in the Python loop: `c + x ≤ C`, `b + y ≤ A` (`RULES`), for the star with pivot `3, 4` the centre is
exactly at the pivot, with pivot `5` not before stage `5`; `cut = 1` only for a star with a small centre
already placed; the pair slots `nextU` stay within `capOf pivot = p_pivot - 1` (`4` for the centre `5`,
`6` for the centre `7`).

## The payoff of a transition (`profiles` / `payoff`)

The slots are `slotSet pivot c b`: the centre at the pivot and the leaves at the earliest positions
(`NDCS.ListProg.canonRole`). With `law` the binary upper law (`CertStep.step … 1`) of the successes at
the other previous positions (kept in a store of eight laws, one per possible slot set, `storeKeys`),
the payoff is `⌈payRec / (∏_{slots} q d · d)⌉`, where `payRec` enumerates the successes of the slots
(weights `2P` and `qd - 2P`) and, for `ac` successful centres and `ab` successful leaves, adds
`U(ac, ab) = ∑_j law_j (2 (number(kind, ac, ab, x, y, j) - 4 ac cut) - t)₊`. The values of `number`
come from the table `numTab` of `NDCS/ListProgNum.lean`. This is the same integer as in Python
(`ceil(sum(a*z for a,z in zip(u, laws[slots])), den*d)`, the sum is only regrouped).

## Kernel strategy

Numbers are forced with `CertStep.force`, lists with `forceList`, the payoffs of a stage are memoised
(`buildMemo`) over the distinct `(c, b)` of the states, and `U` over `(ac, ab)`.
-/
import NDCS.ListProgExp
import NDCS.ListProgNum
import NDCS.GridCert

namespace NDCS

namespace ListProg

open CertStep GridCert

/-! ### Stage parameters by position -/

/-- The prime at position `i` (`qs0` starts at position `3`). -/
def qAt (qs0 : List ℕ) (i : ℕ) : ℕ := qs0.getD (i - 3) 0

def PAt (qs0 : List ℕ) (i : ℕ) : ℕ := stageP (qAt qs0 i)

def tAt (qs0 T : List ℕ) (i : ℕ) : ℕ := stageT T i (PAt qs0 i)

def dAt (qs0 T : List ℕ) (i : ℕ) : ℕ := 2 * PAt qs0 i - tAt qs0 T i

/-! ### Labels and transitions -/

/-- `PS[pivot] - 1`: the cap on pair slots for a star centred at `5` or `7`. -/
def capOf (pivot : ℕ) : ℕ := if pivot = 3 then 4 else if pivot = 4 then 6 else 10

/-- Pair slots after the transition: one more when the star has a small centre placed and the pair
is present. -/
def nextU (kind : RuleKind) (pivot c u cut : ℕ) : ℕ :=
  u + if kind = .star ∧ c = 1 ∧ pivot < 5 ∧ cut = 0 then 1 else 0

/-- The constraints of the Python loop on a transition. -/
def Allowed (kind : RuleKind) (pivot k c b u r cut : ℕ) : Prop :=
  c + xOf r ≤ kind.nC ∧ b + yOf r ≤ kind.nL ∧
  (kind = .star → (pivot < 5 → xOf r = if k = pivot then 1 else 0) ∧
    (pivot = 5 → xOf r = 1 → 5 ≤ k)) ∧
  (cut = 0 ∨ (cut = 1 ∧ kind = .star ∧ c = 1 ∧ pivot < 5)) ∧
  nextU kind pivot c u cut ≤ capOf pivot

instance (kind : RuleKind) (pivot k c b u r cut : ℕ) :
    Decidable (Allowed kind pivot k c b u r cut) := by
  unfold Allowed; infer_instance

/-- The options `(r, cut)`, in the Python order of roles `(0,0), (1,0), (0,1)`. -/
def opts : List (ℕ × ℕ) := [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)]

/-- The slots: the canonical designated positions, in increasing order. -/
def slotSet (pivot c b : ℕ) : List ℕ := (before 9).filter fun i => canonRole pivot c b i ≠ .ord

/-- The possible slot sets (sorted tuples of `laws` in Python). -/
def storeKeys : List (List ℕ) := [[], [3], [3, 4], [3, 4, 5], [3, 4, 5, 6], [3, 5], [4], [5]]

/-! ### The store of laws -/

abbrev Store := List (List ℕ × List ℕ)

/-- The law kept for a slot set (the empty list if absent, which does not happen). -/
def findLaw : Store → List ℕ → List ℕ
  | [], _ => []
  | (S, u) :: rest, S' => if S = S' then u else findLaw rest S'

/-- Each law is stepped (binary, upper) at every position outside its slot set. -/
def stepStore (k q P d : ℕ) : Store → Store
  | [] => []
  | (S, u) :: rest =>
    (if k ∈ S then forceList u fun u' => (S, u') :: stepStore k q P d rest
      else forceList (step u q P d 1) fun u' => (S, u') :: stepStore k q P d rest)

def initStore (W L : ℕ) : Store := storeKeys.map fun S => (S, initial W L)

/-! ### The payoff -/

/-- `acc + ∑_j law_j (2 (row_j - s) - t)` (truncated subtractions). -/
def dotGo (s t : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | z :: zs, h :: hs, acc => force (acc + z * (2 * (h - s) - t)) fun acc' => dotGo s t zs hs acc'
  | _, _, acc => acc

/-- `U(ac, ab)`. -/
def uFun (tab : List (List ℕ)) (law : List ℕ) (r cut t ac ab : ℕ) : ℕ :=
  dotGo (4 * ac * cut) t law (tab.getD (idx ac ab r) []) 0

/-- Memoised `U` for `ac ≤ c`, `ab ≤ b`. -/
def uMemo (f : ℕ → ℕ → ℕ) (c b : ℕ) : List ℕ :=
  (List.range ((c + 1) * (b + 1))).map fun i => f (i / (b + 1)) (i % (b + 1))

def uGet (f : ℕ → ℕ → ℕ) (m : List ℕ) (c b ac ab : ℕ) : ℕ :=
  if ac ≤ c ∧ ab ≤ b then m.getD (ac * (b + 1) + ab) (f ac ab) else f ac ab

/-- Enumeration of the successes of the slots: weight `2P` for a success, `qd - 2P` for a failure. -/
def payRec (qs0 T : List ℕ) (ρ : ℕ → Role) (ug : ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], ac, ab => ug ac ab
  | i :: S, ac, ab =>
    force (2 * PAt qs0 i) fun x => force (qAt qs0 i * dAt qs0 T i) fun y =>
    force (payRec qs0 T ρ ug S ac ab) fun p0 =>
    force (payRec qs0 T ρ ug S (ac + if ρ i = .centre then 1 else 0)
      (ab + if ρ i = .leaf then 1 else 0)) fun p1 =>
    (y - x) * p0 + x * p1

/-- `∏ q d` over the slots. -/
def den (qs0 T : List ℕ) (S : List ℕ) : ℕ := (S.map fun i => qAt qs0 i * dAt qs0 T i).prod

/-- **The payoff** of the transition from `(c, b)` with role `r` and `cut` at a stage with `t`, `d`. -/
def payoff (pivot : ℕ) (tab : List (List ℕ)) (qs0 T : List ℕ) (store : Store)
    (t d c b r cut : ℕ) : ℕ :=
  let S := slotSet pivot c b
  let f := uFun tab (findLaw store S) r cut t
  forceList (uMemo f c b) fun m =>
    cdiv (payRec qs0 T (canonRole pivot c b) (uGet f m c b) S 0 0) (den qs0 T S * d)

/-! ### States -/

abbrev States := List ((ℕ × ℕ × ℕ) × ℕ)

/-- Keep the larger value per key. -/
def insMax (key : ℕ × ℕ × ℕ) (v : ℕ) : States → States
  | [] => [(key, v)]
  | (k', v') :: rest => if k' = key then (k', max v v') :: rest else (k', v') :: insMax key v rest

/-- The transitions of one state over the options. -/
def transOne (kind : RuleKind) (pivot k : ℕ) (pay : ℕ → ℕ → ℕ → ℕ → ℕ) (c b u v : ℕ) :
    List (ℕ × ℕ) → States → States
  | [], acc => acc
  | (r, cut) :: os, acc =>
    transOne kind pivot k pay c b u v os
      (if Allowed kind pivot k c b u r cut then
        force (v + pay c b r cut) fun w =>
          insMax (c + xOf r, b + yOf r, nextU kind pivot c u cut) w acc
      else acc)

/-- The transitions of all states. -/
def transAll (kind : RuleKind) (pivot k : ℕ) (pay : ℕ → ℕ → ℕ → ℕ → ℕ) : States → States → States
  | [], acc => acc
  | ((c, b, u), v) :: st, acc => transAll kind pivot k pay st (transOne kind pivot k pay c b u v opts acc)

/-! ### Memo of the payoffs -/

/-- Adds an element if new. -/
def addNew (a : ℕ × ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := if a ∈ l then l else a :: l

/-- The distinct `(c, b)` of the states. -/
def cbsOf : States → List (ℕ × ℕ)
  | [] => []
  | ((c, b, _), _) :: st => addNew (c, b) (cbsOf st)

/-- The memo entries of one `(c, b)` over the options accepted by `ok`, in front of `tail`. -/
def memoOpts (pay : ℕ → ℕ → ℕ → ℕ → ℕ) (ok : ℕ → ℕ → ℕ → ℕ → Bool) (c b : ℕ) :
    List (ℕ × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ)
  | [], tail => tail
  | (r, cut) :: os, tail =>
    if ok c b r cut then
      force (pay c b r cut) fun w => ((c, b, r, cut), w) :: memoOpts pay ok c b os tail
    else memoOpts pay ok c b os tail

/-- The memo of the payoffs over the distinct `(c, b)` and the options accepted by `ok`. -/
def buildMemo (pay : ℕ → ℕ → ℕ → ℕ → ℕ) (ok : ℕ → ℕ → ℕ → ℕ → Bool) :
    List (ℕ × ℕ) → List ((ℕ × ℕ × ℕ × ℕ) × ℕ)
  | [] => []
  | (c, b) :: cbs => memoOpts pay ok c b opts (buildMemo pay ok cbs)

/-- Look up the memo, falling back to the computation. -/
def memoGet (pay : ℕ → ℕ → ℕ → ℕ → ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], c, b, r, cut => pay c b r cut
  | (key, w) :: m, c, b, r, cut => if key = (c, b, r, cut) then w else memoGet pay m c b r cut

/-- One stage of the dynamic program for one label. -/
def stageDP (kind : RuleKind) (pivot : ℕ) (tab : List (List ℕ)) (qs0 T : List ℕ) (store : Store)
    (k t d : ℕ) (st : States) : States :=
  let pay := payoff pivot tab qs0 T store t d
  transAll kind pivot k
    (memoGet pay (buildMemo pay (fun c b r cut => decide (Allowed kind pivot k c b 0 r cut))
      (cbsOf st))) st []

/-- **The dynamic program** for one label over the primes `qs` from stage `k`. -/
def dpGo (kind : RuleKind) (pivot : ℕ) (tab : List (List ℕ)) (qs0 T : List ℕ) :
    List ℕ → ℕ → Store → States → States
  | [], _, _, st => st
  | q :: qs, k, store, st =>
    force (stageP q) fun P =>
    force (stageT T k P) fun t =>
    force (2 * P - t) fun d =>
    dpGo kind pivot tab qs0 T qs (k + 1) (stepStore k q P d store)
      (stageDP kind pivot tab qs0 T store k t d st)

/-- The same run, returning the store and the states (used to cut the kernel evaluation into
chunks of stages with explicit intermediate values). -/
def dpRun (kind : RuleKind) (pivot : ℕ) (tab : List (List ℕ)) (qs0 T : List ℕ) :
    List ℕ → ℕ → Store → States → Store × States
  | [], _, store, st => (store, st)
  | q :: qs, k, store, st =>
    force (stageP q) fun P =>
    force (stageT T k P) fun t =>
    force (2 * P - t) fun d =>
    dpRun kind pivot tab qs0 T qs (k + 1) (stepStore k q P d store)
      (stageDP kind pivot tab qs0 T store k t d st)

theorem dpGo_eq_run (kind : RuleKind) (pivot : ℕ) (tab : List (List ℕ)) (qs0 T : List ℕ) :
    ∀ (qs : List ℕ) (k : ℕ) (store : Store) (st : States),
      dpGo kind pivot tab qs0 T qs k store st = (dpRun kind pivot tab qs0 T qs k store st).2
  | [], _, _, _ => rfl
  | q :: qs, k, store, st => by
    simp only [dpGo, dpRun, force_eq]
    exact dpGo_eq_run kind pivot tab qs0 T qs _ _ _

theorem dpRun_append (kind : RuleKind) (pivot : ℕ) (tab : List (List ℕ)) (qs0 T : List ℕ) :
    ∀ (qs₁ qs₂ : List ℕ) (k : ℕ) (store : Store) (st : States),
      dpRun kind pivot tab qs0 T (qs₁ ++ qs₂) k store st =
        dpRun kind pivot tab qs0 T qs₂ (k + qs₁.length)
          (dpRun kind pivot tab qs0 T qs₁ k store st).1 (dpRun kind pivot tab qs0 T qs₁ k store st).2
  | [], _, _, _, _ => rfl
  | q :: qs, qs₂, k, store, st => by
    simp only [List.cons_append, dpRun, force_eq, List.length_cons]
    rw [dpRun_append kind pivot tab qs0 T qs qs₂ (k + 1)]
    congr 1; omega

/-- The largest value. -/
def maxV : States → ℕ
  | [] => 0
  | (_, v) :: st => max v (maxV st)

/-- **The value of the dynamic program** for a label: the primes `qs0` are the stages `3, 4, …`,
schedule `T`, scale `W`, truncation `L`. -/
def dpValue (kind : RuleKind) (pivot : ℕ) (qs0 T : List ℕ) (W L : ℕ) : ℕ :=
  maxV (dpGo kind pivot (numTab kind L) qs0 T qs0 3 (initStore W L) [((0, 0, 0), 0)])

end ListProg

end NDCS
