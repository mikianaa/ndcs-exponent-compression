/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, assembly (part 1): the routing cases as Lean propositions, and `CaseBounds`

This file fixes the *interface* between the structural part of the proof of Theorem 4 (Section 3
and 3.1 of the paper) and the numerical part (Sections 4 to 8 and the certificate
`general17_certificate.json`).

* `Counter D a` is a **normalized hypothetical counterexample** to Theorem 4: an NDCS in which no
  modulus is divisible by `p ^ 2` for `p ∈ {2, 3, 5, 7, 11, 13}`, and in which every prime up to
  `5` and up to the largest modulus is itself a modulus (Section 3, first paragraph: "insert any
  class modulo that prime and delete all classes contained in it").
* `SliceCtx D a b v` is a ternary slice of such a counterexample (Section 3): `b` are the residues
  after the parity restriction, `v` is a ternary digit avoiding the classes of projected modulus `3`
  (the moduli `3` and `6`), and `SliceFacts` collects the conclusions of `ternary_slice` on that
  slice (the slice family is ND and covers; each list has distinct moduli; `A` is intersecting,
  `B ∪ C` is intersecting, `C` meets `A`).
* The case predicates `ListsCase`, `T5Case`, `F5Case`, `F7Case`, `TwoCase`, `LargeCase`,
  `Mixed7Case` (on a slice), `C35a`, `C35b`, `C35c` (Section 3.2, on the whole odd side) and, for
  `C35b`, `Lists35`, `Centre35` on the slice `Slice35` (digits `w`, `u`) state what the routing of
  Sections 3.1 and 3.2 establishes: the presence of `6`, of the copies `3p`, `6p`, the centre(s),
  which of the extra lists `A`, `B`, `C` are centred and which are singleton-free together with
  the rule of Section 6 they obey, the saturation flag of Section 5, and the counts `a, b, c` of
  Section 3.2.
* `CaseBounds` is the conjunction of the per-case contradictions, one field per key (or group of
  keys) of the certificate: "a slice in case `X` with these hypotheses does not exist", which the
  paper proves as `1 ≤ core + cost ≤ upper[X] / W < 1`.

`Assembly.lean` proves that the routing is exhaustive (`routing`, with `split35b` from
`AssemblyC35.lean`) and derives `SixPrimeTheorem` (Theorem 4, as stated in `Squarefree.lean`) from
`CaseBounds` (`sixPrimeTheorem_of_caseBounds`).

**What the case predicates do not record.** Multiplicities `m`, normalized copy numbers `n` and
remaining digit counts `r` of the tables in Section 5 are not stated as numbers: they follow from
the list structure recorded here (which lists exist and which are centred), and deriving them is
part of proving the corresponding field. `Saturated D b v p r` is the paper's saturation
(`|Q| ≥ r`); that `|Q| ≤ r` and the caps `(b, c)` of Section 3.2 hold is likewise left to the
fields (e.g. `k35a0` is stated for `c ≥ 6`, `k35c2` for `b ≥ 2`).

**Caveat on the strength of the interface.** Every case predicate is stated together with the full
context (`SliceCtx` contains the whole counterexample). Hence each field of `CaseBounds` is itself
a consequence of Theorem 4; the content of the reduction is that each field only has to be proved
under the structural hypotheses of its case, which are exactly those the paper's bound for that key
uses. The fields are not proved here.
-/
import NDCS.Routing
import NDCS.Rules
import NDCS.Squarefree

namespace NDCS
namespace Assembly

open Finset

/-! ## Normalized counterexamples and slices -/

/-- A **normalized hypothetical counterexample** to Theorem 4 (Section 3, first paragraph). -/
structure Counter (D : Finset ℕ) (a : ℕ → ℤ) : Prop where
  /-- an NDCS -/
  ndcs : IsNDCS D a
  /-- exponent at most one at the six small primes, for every modulus -/
  sq : ∀ p ∈ sixPrimes, ∀ d ∈ D, ¬ p ^ 2 ∣ d
  /-- every prime up to `5`, and up to some modulus, is itself a modulus -/
  primes : ∀ p, p.Prime → (p ≤ 5 ∨ ∃ d ∈ D, p ≤ d) → p ∈ D

/-- The parity residues `b`: the class of `d` on the odd side (the parity not used by the class
modulo `2`), written as a class modulo `half d` in the variable `t` with `x = a 2 + 1 + 2 t`. -/
def ParityRes (D : Finset ℕ) (a b : ℕ → ℤ) : Prop :=
  ∀ d ∈ D.erase 2, ∀ t : ℤ, InClass (b d) (half d) t ↔ InClass (a d) d (a 2 + 1 + 2 * t)

/-- The odd side of a normalized counterexample, with its parity residues. -/
structure ParityCtx (D : Finset ℕ) (a b : ℕ → ℤ) : Prop where
  counter : Counter D a
  parity : ParityRes D a b

/-- The projected modulus of a class on a ternary slice. -/
def proj (d : ℕ) : ℕ := red 3 (half d)

/-- The conclusions of `ternary_slice` on the slice `v` (verbatim). -/
def SliceFacts (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) : Prop :=
  ∃ b' : ℕ → ℤ,
    (∀ d ∈ slice D b v, ∀ s : ℤ,
      InClass (b' d) (red 3 (half d)) s ↔ InClass (b d) (half d) (v + 3 * s)) ∧
    IsNDFam (slice D b v) (fun d => red 3 (half d)) b' ∧
    CoversFam (slice D b v) (fun d => red 3 (half d)) b' ∧
    (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e →
      ((InBase D d ∧ InBase D e) ∨ (InA D d ∧ InA D e) ∨ (InB D b v d ∧ InB D b v e) ∨
        (InC D b v d ∧ InC D b v e)) → red 3 (half d) ≠ red 3 (half e)) ∧
    (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e → InA D d → InA D e →
      1 < Nat.gcd (red 3 (half d)) (red 3 (half e))) ∧
    (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, d ≠ e → (InB D b v d ∨ InC D b v d) →
      (InB D b v e ∨ InC D b v e) → 1 < Nat.gcd (red 3 (half d)) (red 3 (half e))) ∧
    (∀ d ∈ slice D b v, ∀ e ∈ slice D b v, InC D b v d → InA D e →
      1 < Nat.gcd (red 3 (half d)) (red 3 (half e)))

/-- A **ternary slice** of a normalized counterexample (Section 3). -/
structure SliceCtx (D : Finset ℕ) (a b : ℕ → ℤ) (v : ℤ) : Prop where
  counter : Counter D a
  parity : ParityRes D a b
  /-- the slice avoids the classes with projected modulus `3` (from the moduli `3` and `6`) -/
  avoid : ∀ d ∈ D.erase 2, half d = 3 → ¬ b d ≡ v [ZMOD 3]
  facts : SliceFacts D b v

/-! ## Lists, singletons, centres, rules -/

/-- A class of the slice lies in one of the extra lists `A`, `B`, `C`. -/
def Extra (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (d : ℕ) : Prop :=
  InA D d ∨ InB D b v d ∨ InC D b v d

/-- `n` is a singleton (a positive power of one prime). -/
def IsSing (n : ℕ) : Prop := ∃ p, SingletonAt p n

/-- The list `X` (a predicate on moduli) is centred at `p` on the slice. -/
def Centred (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (X : ℕ → Prop) (p : ℕ) : Prop :=
  ∀ d ∈ slice D b v, X d → p ∣ proj d

/-- All extras on the slice contain `p`. -/
def AllCentred (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (p : ℕ) : Prop :=
  ∀ d ∈ slice D b v, Extra D b v d → p ∣ proj d

/-- Some extra on the slice is a singleton at `p`. -/
def HasSing (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (p : ℕ) : Prop :=
  ∃ d ∈ slice D b v, Extra D b v d ∧ SingletonAt p (proj d)

/-- The list keys of the certificate (`list_<key>`): the rules of Section 6, the star split by its
centre (`star3`: centre `5`, `star4`: centre `7`, `star5`: centre a prime `≥ 11`). -/
inductive ListKey
  | rank4 | triple | pair | fork | triangle | star5 | star7 | starLarge
  deriving DecidableEq

/-- The key of a rule. -/
def keyOf : Rule ℕ → ListKey
  | .rank4 => .rank4
  | .triple _ _ _ => .triple
  | .pair _ _ => .pair
  | .fork _ _ _ => .fork
  | .triangle _ _ _ => .triangle
  | .star c _ _ _ => if c = 5 then .star5 else if c = 7 then .star7 else .starLarge

/-- A star's centre is `5`, `7`, or a prime at least `11` (other rules: no condition). -/
def StarOK : Rule ℕ → Prop
  | .star c _ _ _ => c = 5 ∨ c = 7 ∨ (11 ≤ c ∧ c.Prime)
  | _ => True

/-- The list `X` on the slice is **singleton-free** and obeys a rule of Section 6 with key `k`
(the supports are the prime-factor sets of the projected moduli). -/
def Free (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (X : ℕ → Prop) (k : ListKey) : Prop :=
  (∀ d ∈ slice D b v, X d → ¬ IsSing (proj d)) ∧
  ∃ r : Rule ℕ, r.Distinct ∧ StarOK r ∧ keyOf r = k ∧
    ∀ d ∈ slice D b v, X d → r.Permits (proj d).primeFactors

/-- Status of an extra list in a large-centre case: centred at the large centre, or
singleton-free with a rule key. -/
inductive Status
  | centred
  | free (k : ListKey)

/-- The list `X` has the status `s` (centre `p`). -/
def StatusOK (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (X : ℕ → Prop) (p : ℕ) : Status → Prop
  | .centred => Centred D b v X p
  | .free k => Free D b v X k

/-- `n = p q^e` with an outside prime `q ≠ p` and `e ≥ 1`. -/
def IsPairWith (p n : ℕ) : Prop := ∃ q e, q.Prime ∧ q ≠ p ∧ 1 ≤ e ∧ n = p * q ^ e

/-- The outside primes `q` using a pair `p q^e` on the slice (Section 5, saturation). -/
noncomputable def pairPrimes (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (p : ℕ) : Finset ℕ :=
  open Classical in
  ((slice D b v).filter (fun d => IsPairWith p (proj d))).image (fun d => (proj d / p).minFac)

/-- **Saturation** with `r` remaining digits of the centre `p` (Section 5): the outside primes
using a pair `p q^e` fill all `r` available digits. -/
def Saturated (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (p r : ℕ) : Prop :=
  r ≤ (pairPrimes D b v p).card

/-! ## The case predicates on a slice -/

/-- **Lists** (Section 6): the three extra lists are singleton-free, with rule keys. -/
def ListsCase (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (kA kB kC : ListKey) : Prop :=
  Free D b v (InA D) kA ∧ Free D b v (InB D b v) kB ∧ Free D b v (InC D b v) kC

/-- **`5t`** (Section 3.1, case 1): `3` doubled, all extras centred at `5`, one a singleton. -/
def T5Case (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) : Prop :=
  6 ∈ D ∧ AllCentred D b v 5 ∧ HasSing D b v 5

/-- **`5f`** (Section 3.1, case 2, coinciding primes `5`): `3` single, `15` doubled, all extras
centred at `5`, one a singleton. -/
def F5Case (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) : Prop :=
  6 ∉ D ∧ 15 ∈ D ∧ 30 ∈ D ∧ AllCentred D b v 5 ∧ HasSing D b v 5 ∧
    ((slice D b v).filter (fun l => proj l = 5)).card ≤ 2

/-- **`7f`** (Section 3.1, cases 1, 2 and 3): `3` doubled, or `3` single and `21` doubled; all
extras centred at `7`, one a singleton. -/
def F7Case (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) : Prop :=
  (6 ∈ D ∨ (6 ∉ D ∧ 21 ∈ D ∧ 42 ∈ D)) ∧ AllCentred D b v 7 ∧ HasSing D b v 7 ∧
    ((slice D b v).filter (fun l => proj l = 7)).card ≤ 3

/-- **Two different centres** (Sections 3.1 case 3 and 5.2): `A` has a singleton at `p ≥ 7`, `B`
on the slice a singleton at `r ≠ p`; every doubled modulus contains `p`, `B ∪ C` is centred at
`r`, and `C` contains `p` as well. -/
def TwoCase (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (p r : ℕ) : Prop :=
  6 ∉ D ∧ p.Prime ∧ r.Prime ∧ p ≠ r ∧ 7 ≤ p ∧ 5 ≤ r ∧
  (∃ d ∈ D.erase 2, InA D d ∧ SingletonAt p (half d)) ∧
  (∃ d ∈ slice D b v, InB D b v d ∧ SingletonAt r (proj d)) ∧
  (∀ d ∈ D.erase 2, 2 ∣ d → p ∣ half d) ∧
  (∀ d ∈ slice D b v, (InB D b v d ∨ InC D b v d) → r ∣ proj d) ∧
  (∀ d ∈ slice D b v, InC D b v d → p ∣ proj d)

/-- **Large centre** (Section 7): a prime centre `p ≥ 11` with a singleton among the extras; each
extra list is centred at `p` or singleton-free with a rule key (a mixture). -/
def LargeCase (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (p : ℕ) (sA sB sC : Status) : Prop :=
  p.Prime ∧ 11 ≤ p ∧ HasSing D b v p ∧
  StatusOK D b v (InA D) p sA ∧ StatusOK D b v (InB D b v) p sB ∧ StatusOK D b v (InC D b v) p sC

/-- **`mixed7`** (Section 7): `3` single; exactly one extra class modulo `7` (the only singleton
among the extras); two lists centred at `7`, the third singleton-free with a rule key. -/
def Mixed7Case (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) : Prop :=
  6 ∉ D ∧
  (∃ d₀ ∈ slice D b v, Extra D b v d₀ ∧ proj d₀ = 7 ∧
    ∀ d ∈ slice D b v, Extra D b v d → IsSing (proj d) → d = d₀) ∧
  (((∃ k, Free D b v (InA D) k) ∧ Centred D b v (InB D b v) 7 ∧ Centred D b v (InC D b v) 7) ∨
   (Centred D b v (InA D) 7 ∧ (∃ k, Free D b v (InB D b v) k) ∧ Centred D b v (InC D b v) 7))

/-! ## The cases of Section 3.2 (a single `3` and a doubled `5`) -/

/-- Common hypotheses of Section 3.2: `3` single, `5` doubled, every doubled modulus contains `5`. -/
def C35Base (D : Finset ℕ) : Prop :=
  6 ∉ D ∧ 5 ∈ D ∧ 10 ∈ D ∧ ∀ d ∈ D.erase 2, 2 ∣ d → 5 ∣ half d

/-- The outside primes `q ≥ 7` occurring alone with the core part `k` (a projected modulus
`k q^e`, `e ≥ 1`), Section 3.2. -/
noncomputable def alone (D : Finset ℕ) (k : ℕ) : Finset ℕ :=
  @Finset.filter _ (fun q => 7 ≤ q ∧ ∃ d ∈ D.erase 2, ∃ e, 1 ≤ e ∧ half d = k * q ^ e)
    (Classical.decPred _) ((D.erase 2).biUnion (fun d => (half d).primeFactors))

/-- **No class modulo 15** (`35a0` … `35a4`, split by `c = (alone D 15).card`). -/
def C35a (D : Finset ℕ) : Prop := C35Base D ∧ 15 ∉ D ∧ 30 ∉ D

/-- **Exactly one class modulo 15 at some quinary digit** (lists with a dummy `5`, `7n`, or a
large centre). -/
def C35b (D : Finset ℕ) (b : ℕ → ℤ) : Prop :=
  C35Base D ∧ (15 ∈ D ∨ 30 ∈ D) ∧ ¬ (15 ∈ D ∧ 30 ∈ D ∧ b 15 ≡ b 30 [ZMOD 5])

/-- **Two classes modulo 15 at the same quinary digit** (`35c0` … `35c2`, split by
`b = (alone D 5).card`). -/
def C35c (D : Finset ℕ) (b : ℕ → ℤ) : Prop :=
  C35Base D ∧ 15 ∈ D ∧ 30 ∈ D ∧ b 15 ≡ b 30 [ZMOD 5]

/-! ### The slice of `35b`: one class modulo `15` at the quinary digit `u`, ternary digit `w` -/

/-- The list from classes `3 d` (`5 ∤ d`) at the ternary digit `w`. -/
def L3 (b : ℕ → ℤ) (w : ℤ) (d : ℕ) : Prop := 3 ∣ half d ∧ ¬ 5 ∣ half d ∧ b d ≡ w [ZMOD 3]

/-- The classes `15 d` at the digits `(w, u)` (first copies: `d` odd; second copies: `d` even). -/
def L15 (b : ℕ → ℤ) (w u : ℤ) (d : ℕ) : Prop :=
  15 ∣ half d ∧ b d ≡ w [ZMOD 3] ∧ b d ≡ u [ZMOD 5]

/-- An extra class of the `35b` slice. -/
def Extra35 (b : ℕ → ℤ) (w u : ℤ) (d : ℕ) : Prop := L3 b w d ∨ L15 b w u d

/-- The modulus of a class of the `35b` slice after removing the core primes `3` and `5`. -/
def red35 (d : ℕ) : ℕ := if 5 ∣ half d then half d / 15 else half d / 3

/-- **The slice of `35b`** (Section 3.2, "Exactly one class modulo 15 at some quinary digit"): the
unique class `d₁` with projected modulus `15` at the quinary digit `u`, and the ternary digit `w`
used neither by the class modulo `3` nor by `d₁`. -/
structure Slice35 (D : Finset ℕ) (a b : ℕ → ℤ) (w u : ℤ) : Prop where
  parity : ParityCtx D a b
  base : C35Base D
  hw3 : ∀ d ∈ D.erase 2, half d = 3 → ¬ b d ≡ w [ZMOD 3]
  hu : ∃ d₁ ∈ D.erase 2, half d₁ = 15 ∧ b d₁ ≡ u [ZMOD 5] ∧ ¬ b d₁ ≡ w [ZMOD 3] ∧
    ∀ e ∈ D.erase 2, half e = 15 → b e ≡ u [ZMOD 5] → e = d₁

/-- A list `X` of the `35b` slice is singleton-free and obeys a rule with key `k`. -/
def Free35 (D : Finset ℕ) (X : ℕ → Prop) (k : ListKey) : Prop :=
  (∀ d ∈ D.erase 2, X d → ¬ IsSing (red35 d)) ∧
  ∃ r : Rule ℕ, r.Distinct ∧ StarOK r ∧ keyOf r = k ∧
    ∀ d ∈ D.erase 2, X d → r.Permits (red35 d).primeFactors

/-- `35b`, no singleton: lists with a dummy `5` (Section 6), with the keys of the three lists
(`3 d`, first and second copies of `15 d`). -/
def Lists35 (D : Finset ℕ) (b : ℕ → ℤ) (w u : ℤ) (k3 kF kS : ListKey) : Prop :=
  Free35 D (L3 b w) k3 ∧ Free35 D (fun d => L15 b w u d ∧ ¬ 2 ∣ d) kF ∧
  Free35 D (fun d => L15 b w u d ∧ 2 ∣ d) kS

/-- `35b` with a singleton at `p` (**`7n`** for `p = 7`, a large centre for `p ≥ 11`): all extras
contain `p`, and one of them is a singleton at `p`. -/
def Centre35 (D : Finset ℕ) (b : ℕ → ℤ) (w u : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ 7 ≤ p ∧ (∀ d ∈ D.erase 2, Extra35 b w u d → p ∣ red35 d) ∧
  ∃ d ∈ D.erase 2, Extra35 b w u d ∧ SingletonAt p (red35 d)

/-! ## The routing outcome and the per-case bounds -/

/-- The outcome of the routing on a slice. -/
def SliceCase (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) : Prop :=
  (∃ kA kB kC, ListsCase D b v kA kB kC) ∨ T5Case D b v ∨ F5Case D b v ∨ F7Case D b v ∨
  (∃ p r, TwoCase D b v p r) ∨ (∃ p sA sB sC, LargeCase D b v p sA sB sC) ∨ Mixed7Case D b v

/-- The outcome of the routing on the odd side (Section 3.2). -/
def C35Case (D : Finset ℕ) (b : ℕ → ℤ) : Prop := C35a D ∨ C35b D b ∨ C35c D b

/-- **Per-case contradictions**, one field per certificate key or group of keys. Each field says
that a slice (or, for `35*`, an odd side) of a normalized counterexample in the given case does not
exist; the paper proves it as `1 ≤ core + cost ≤ upper[key] / W < 1`. For the list and mixture
fields the paper's bound is the convex average of Section 6 over the three extra lists, i.e. at
most the maximum of the keys involved. -/
structure CaseBounds : Prop where
  /-- `list_rank43`, `list_triple3`, `list_pair3`, `list_fork3`, `list_triangle3`,
  `list_star3`, `list_star4`, `list_star5` (convex average over the three lists) -/
  lists : ∀ D a b v kA kB kC, SliceCtx D a b v → ListsCase D b v kA kB kC → False
  /-- `5t` -/
  k5t : ∀ D a b v, SliceCtx D a b v → T5Case D b v → False
  /-- `5f` (unsaturated: at most `2` outside primes in pairs `5q^e`, cap `2`) -/
  k5f : ∀ D a b v, SliceCtx D a b v → F5Case D b v → ¬ Saturated D b v 5 3 → False
  /-- `5f_saturated` -/
  k5f_sat : ∀ D a b v, SliceCtx D a b v → F5Case D b v → Saturated D b v 5 3 → False
  /-- `7f` (unsaturated: at most `3` outside primes in pairs `7q^e`, cap `3`) -/
  k7f : ∀ D a b v, SliceCtx D a b v → F7Case D b v → ¬ Saturated D b v 7 4 → False
  /-- `7f_saturated` -/
  k7f_sat : ∀ D a b v, SliceCtx D a b v → F7Case D b v → Saturated D b v 7 4 → False
  /-- `57` -/
  k57 : ∀ D a b v, SliceCtx D a b v → TwoCase D b v 7 5 → False
  /-- `511` -/
  k511 : ∀ D a b v, SliceCtx D a b v → TwoCase D b v 11 5 → False
  /-- `5g` -/
  k5g : ∀ D a b v, SliceCtx D a b v → TwoCase D b v 13 5 → False
  /-- `7g` (centres `7, 11` or `7, 13`) -/
  k7g : ∀ D a b v p r, SliceCtx D a b v →
    ((p = 7 ∧ (r = 11 ∨ r = 13)) ∨ (r = 7 ∧ (p = 11 ∨ p = 13))) → TwoCase D b v p r → False
  /-- `gg` (centres `11, 13`) -/
  kgg : ∀ D a b v p r, SliceCtx D a b v → (p = 11 ∨ p = 13) → (r = 11 ∨ r = 13) →
    TwoCase D b v p r → False
  /-- `5big` (centres `5` and `p ≥ 17`) -/
  k5big : ∀ D a b v p, SliceCtx D a b v → 17 ≤ p → TwoCase D b v p 5 → False
  /-- `7big` (centres `7` and a prime `≥ 17`) -/
  k7big : ∀ D a b v p r, SliceCtx D a b v → ((p = 7 ∧ 17 ≤ r) ∨ (r = 7 ∧ 17 ≤ p)) →
    TwoCase D b v p r → False
  /-- `11big` (centres `11` or `13`, and a prime `≥ 17`) -/
  k11big : ∀ D a b v p r, SliceCtx D a b v →
    (((p = 11 ∨ p = 13) ∧ 17 ≤ r) ∨ ((r = 11 ∨ r = 13) ∧ 17 ≤ p)) → TwoCase D b v p r → False
  /-- `bigbig` (two centres `≥ 17`) -/
  kbigbig : ∀ D a b v p r, SliceCtx D a b v → 17 ≤ p → 17 ≤ r → TwoCase D b v p r → False
  /-- `star_small` (large centre `11` or `13`, possibly mixed with singleton-free lists) -/
  star_small : ∀ D a b v p sA sB sC, SliceCtx D a b v → (p = 11 ∨ p = 13) →
    LargeCase D b v p sA sB sC → False
  /-- `star_large` (large centre `≥ 17`, possibly mixed with singleton-free lists) -/
  star_large : ∀ D a b v p sA sB sC, SliceCtx D a b v → 17 ≤ p →
    LargeCase D b v p sA sB sC → False
  /-- `mixed7` -/
  mixed7 : ∀ D a b v, SliceCtx D a b v → Mixed7Case D b v → False
  /-- `35a0` (`c ≥ 6`; the bound proves `c ≤ 6` and caps `(0, 0, 6)`) -/
  k35a0 : ∀ D a b, ParityCtx D a b → C35a D → 6 ≤ (alone D 15).card → False
  /-- `35a1` (`c = 5`) -/
  k35a1 : ∀ D a b, ParityCtx D a b → C35a D → (alone D 15).card = 5 → False
  /-- `35a2` (`c = 4`) -/
  k35a2 : ∀ D a b, ParityCtx D a b → C35a D → (alone D 15).card = 4 → False
  /-- `35a3` (`c = 3`) -/
  k35a3 : ∀ D a b, ParityCtx D a b → C35a D → (alone D 15).card = 3 → False
  /-- `35a4` (`c ≤ 2`) -/
  k35a4 : ∀ D a b, ParityCtx D a b → C35a D → (alone D 15).card ≤ 2 → False
  /-- Section 3.2, exactly one class modulo `15` at some quinary digit, no singleton: the list
  keys with a dummy `5` (convex average over the three lists) -/
  k35b_lists : ∀ D a b w u k3 kF kS, Slice35 D a b w u → C35b D b → Lists35 D b w u k3 kF kS →
    False
  /-- `7n` -/
  k7n : ∀ D a b w u, Slice35 D a b w u → C35b D b → Centre35 D b w u 7 → False
  /-- `35b` with a large centre `11` or `13` (`star_small`) -/
  k35b_star_small : ∀ D a b w u p, Slice35 D a b w u → C35b D b → (p = 11 ∨ p = 13) →
    Centre35 D b w u p → False
  /-- `35b` with a large centre `≥ 17` (`star_large`) -/
  k35b_star_large : ∀ D a b w u p, Slice35 D a b w u → C35b D b → 17 ≤ p →
    Centre35 D b w u p → False
  /-- `35c0` (`b = 0`) -/
  k35c0 : ∀ D a b, ParityCtx D a b → C35c D b → (alone D 5).card = 0 → False
  /-- `35c1` (`b = 1`) -/
  k35c1 : ∀ D a b, ParityCtx D a b → C35c D b → (alone D 5).card = 1 → False
  /-- `35c2` (`b ≥ 2`; the bound proves `b ≤ 2`) -/
  k35c2 : ∀ D a b, ParityCtx D a b → C35c D b → 2 ≤ (alone D 5).card → False

end Assembly
end NDCS
