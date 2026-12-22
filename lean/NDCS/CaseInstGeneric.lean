/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 5: the structural fields of the grid hypotheses, for a concrete family of classes

`NDCS/GridCase.lean` states the grid criterion for an abstract slice satisfying `GridCase.GridHyp`.
This file builds the slice from a concrete family of residue classes `b_l (mod n_l)`, `l ∈ I`,
covering `ℤ` (in the intended use: the slice family of `NDCS.ternary_slice`, with moduli
`red 3 (half d)`, after the normalisations of Section 5), and proves **every field of `GridHyp`
except the count** from elementary hypotheses on the moduli. The count (`GridHyp.count`, the envelope
`H ∏ (1 + X_i)`) is the case-specific content of Section 5 and stays a hypothesis here.

## The construction (paper, Sections 4 and 5)

* **Core.** `nC` core positions with primes `pc i` (the centres, e.g. `p` for one small centre, `5, 7`
  for `57`, `3, 5` for the `3,5` grids). The remaining digits at position `i` form a finite type
  `Rc i` with a residue map `cres i : Rc i → ℕ` that is injective modulo `pc i` (distinct digits).
  The core space is `Space Unit Rc nC` (as in `GridCase`), and the core residue of a point at the
  prime `pc i` is the residue of its `i`-th digit (`coreRes`).
* **Stages.** Primes `q k`, `k < K`, distinct and different from the core primes; the coordinate at
  stage `k` is `Fin (q k ^ e k)` (`Yq`), read as a residue by `Fin.val`.
* **Classes** (`cls`). Class `l` has core condition `Slice.crtF` and stage conditions `Slice.crtA`
  (the CRT projections of `b_l (mod n_l)`), depths `d i = v_{q_i}(n_l)`, and stage `stg (n l)`: the
  largest index `k < K` with `q k ∣ n_l`, or `none` (a core-only class) if there is none.
* **Core part and key.** `cpart l = {i < nC : pc i ∣ n_l}`, `Acore l i` the digits at position `i`
  compatible with `b_l (mod pc_i^{v_{pc_i}(n_l)})`, and `key l = (tag l, n_l / q_k^{v_{q_k}(n_l)})`
  for a class at stage `k`: the list of the class (`tag`) and its modulus without the stage prime.

## Main results

* `gridHyp_of`: under the hypotheses listed below and the count, `GridHyp` holds for this data.
* `grid_criterion_of`: hence (`GridCase.grid_criterion`) the covering family gives
  `1 ≤ coreMass + ∑_{k<K} stageCost k`.
* `gridCapHyp_of`: from `GridHyp` for this data and the cap data (`capped_sub`, `pres_sub`,
  `pres_card`, `count_cap`, all assumed: they are case-specific, see `NDCS.CapSlice`), `GridCapHyp`
  holds.

## Hypotheses (to be discharged by the assembly)

* `hcov : CoversFam I n b` — from `ternary_slice` (the slice family covers).
* `hn` — moduli are nonzero (`slice_one_lt` gives `> 1`).
* `hpc`, `hpcinj`, `hcres` — the core primes are distinct primes and digits are distinct residues
  (by the choice of the grid).
* `hq2`, `hqP`, `hqinj`, `hcs` — the stage primes are distinct primes `≥ 2`, distinct from the core
  primes.
* `hexp` — `v_{q_k}(n_l) ≤ e_k`: the exponent bound of the coordinate (Theorem 4's exponent
  hypothesis gives `e_k`).
* `htag` — within one list (one value of `tag`) the moduli are distinct (`ternary_slice`: "each list
  has distinct moduli").
* `hP`, `ht`, `hR`, `hexp1` — numerical parameters: `P ∈ {q, q-1}`, `t ≤ P`, `e + 1 ≤ 2^R`, and
  `e ≤ 1` where `P = q` (primes `≤ 13`; `GridCert.stageP`, see `stageP_eq`).
* `hparts` — the parts of `H` are sets of core positions (`CaseInst.wParts_sub`).
* `hcount` — **the count**, i.e. `GridHyp.count` for this `cls`, `key`, `cpart`. This is what
  remains of gap 7 per case: it follows from `NDCS.envelope_lists` with the list structure of
  Section 3 (multiplicities `m_S`). `NDCS/CaseInstCount.lean` (`count_of`, `gridHyp_of_mult`)
  derives it from a list-multiplicity hypothesis `hmult`; `hmult` itself is not proved per case.

None of the hypotheses other than `hcount` mentions the costs; all are satisfiable (e.g. one stage
prime and one core prime with the slice family of any covering system).
-/
import NDCS.GridCaseCap
import NDCS.GridCert
import Mathlib.Data.Nat.Factorization.Basic

namespace NDCS

namespace CaseInst

open Finset Slice GridCase

set_option linter.unusedSectionVars false

/-! ## Residue counting at a stage -/

/-- At most `Q^(E-D)` points of `Fin (Q^E)` lie in one class modulo `Q^D`, `D ≤ E`. -/
theorem card_res_le (Q E D : ℕ) (hQ : 0 < Q) (hDE : D ≤ E) (c : ℤ) (s : Finset (Fin (Q ^ E)))
    (hs : ∀ y ∈ s, ((y.val : ℕ) : ℤ) ≡ c [ZMOD ((Q ^ D : ℕ) : ℤ)]) :
    s.card ≤ Q ^ (E - D) := by
  have hpos : 0 < Q ^ D := pow_pos hQ D
  have hsplit : Q ^ E = Q ^ (E - D) * Q ^ D := by rw [← pow_add, Nat.sub_add_cancel hDE]
  calc s.card ≤ (range (Q ^ (E - D))).card := by
        refine card_le_card_of_injOn (fun y => y.val / Q ^ D) ?_ ?_
        · intro y _
          simp only [coe_range, Set.mem_Iio]
          rw [Nat.div_lt_iff_lt_mul hpos, ← hsplit]
          exact y.isLt
        · intro y hy y' hy' hyy
          have h1 := hs y (mem_coe.1 hy)
          have h2 := hs y' (mem_coe.1 hy')
          have h3 : ((y.val : ℕ) : ℤ) ≡ ((y'.val : ℕ) : ℤ) [ZMOD ((Q ^ D : ℕ) : ℤ)] :=
            h1.trans h2.symm
          rw [Int.natCast_modEq_iff] at h3
          simp only at hyy
          apply Fin.ext
          rw [← Nat.div_add_mod y.val (Q ^ D), ← Nat.div_add_mod y'.val (Q ^ D), hyy]
          unfold Nat.ModEq at h3
          rw [h3]
    _ = Q ^ (E - D) := card_range _

/-! ## Factorization facts -/

/-- Equal moduli without the prime `p` have the same exponents away from `p`. -/
theorem fact_eq_of_ordCompl {p n n' : ℕ} (h : n / p ^ n.factorization p = n' / p ^ n'.factorization p)
    {r : ℕ} (hr : r ≠ p) : n.factorization r = n'.factorization r := by
  have := congrArg (fun m => m.factorization r) h
  simp only [Nat.factorization_ordCompl, Finsupp.erase_ne hr] at this
  exact this

/-- Equal moduli without `p` and the same exponent of `p`: equal moduli. -/
theorem eq_of_ordCompl {p n n' : ℕ} (h : n / p ^ n.factorization p = n' / p ^ n'.factorization p)
    (hp : n.factorization p = n'.factorization p) : n = n' := by
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p, ← Nat.ordProj_mul_ordCompl_eq_self n' p, h, hp]

/-! ## The construction -/

section construction

variable (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)] [∀ i, Nonempty (Rc i)]
variable (pc : ℕ → ℕ) (cres : (i : ℕ) → Rc i → ℕ) (nC : ℕ)
variable (q e : ℕ → ℕ) [hne : ∀ k, NeZero (q k ^ e k)] (K : ℕ)

/-- The stage coordinates: residues modulo `q_k ^ e_k`. -/
abbrev Yq (k : ℕ) : Type := Fin (q k ^ e k)

/-- The core residues of a core point: at `pc i` the residue of the `i`-th digit. -/
def coreRes : Space Unit Rc nC → ℕ → ℕ := resVec (fun _ _ => 0) pc cres nC

/-- The core primes. -/
def cprimes : Finset ℕ := (range nC).image pc

/-- The residue of a stage coordinate. -/
def yres : (k : ℕ) → Yq q e k → ℕ := fun _ y => y.val

open Classical in
/-- The stage of a modulus: the largest `k < K` with `q k ∣ n`, `none` if there is none. -/
noncomputable def stg (n : ℕ) : Option ℕ :=
  if ∃ k < K, q k ∣ n then some (Nat.findGreatest (fun k => k < K ∧ q k ∣ n) K) else none

theorem stg_spec {n k : ℕ} (h : stg q K n = some k) : k < K ∧ q k ∣ n := by
  classical
  unfold stg at h
  split_ifs at h with hex
  · obtain ⟨m, hm, hmn⟩ := hex
    cases h
    exact Nat.findGreatest_spec (P := fun k => k < K ∧ q k ∣ n) hm.le ⟨hm, hmn⟩

variable {ι : Type*} {τ : Type*} [DecidableEq τ]

/-- The classes of the slice. -/
noncomputable def cls (n : ι → ℕ) (b : ι → ℤ) (l : ι) : SClass (Space Unit Rc nC) (Yq q e) where
  stage := stg q K (n l)
  F := crtF (coreRes Rc pc cres nC) (cprimes pc nC) (n l) (b l)
  A := crtA q (yres q e) (n l) (b l)
  d := fun i => (n l).factorization (q i)

/-- The digits at position `i` compatible with `b_l`. -/
def Acore (n : ι → ℕ) (b : ι → ℤ) (l : ι) (i : ℕ) : Finset (Rc i) :=
  univ.filter fun r => ((cres i r : ℕ) : ℤ) ≡ b l [ZMOD ((pc i ^ (n l).factorization (pc i) : ℕ) : ℤ)]

open Classical in
/-- The core part of a class: the core positions whose prime divides the modulus. -/
noncomputable def cpart (n : ι → ℕ) (l : ι) : Finset ℕ := (range nC).filter fun i => pc i ∣ n l

/-- The key of a class: its list and its modulus without the stage prime. -/
noncomputable def keyOf (tag : ι → τ) (n : ι → ℕ) (l : ι) : τ × ℕ :=
  (tag l, match stg q K (n l) with
    | some k => n l / q k ^ (n l).factorization (q k)
    | none => n l)

theorem keyOf_of_stage (tag : ι → τ) (n : ι → ℕ) {l : ι} {k : ℕ} (h : stg q K (n l) = some k) :
    keyOf q K tag n l = (tag l, n l / q k ^ (n l).factorization (q k)) := by
  unfold keyOf; rw [h]

/-- The core residue at `pc i` is the residue of the `i`-th digit; the core condition of `crtF` is
the cylinder `Acore`. -/
theorem core_cyl_aux (hpcinj : ∀ i < nC, ∀ j < nC, pc i = pc j → i = j) (N : ℕ) (c : ℤ)
    (A : (i : ℕ) → Finset (Rc i))
    (hA : ∀ i < nC, ∀ r : Rc i, r ∈ A i ↔
      ((cres i r : ℕ) : ℤ) ≡ c [ZMOD ((pc i ^ N.factorization (pc i) : ℕ) : ℤ)]) :
    ∀ k ≤ nC, ∀ ω : Space Unit Rc k,
      (∀ p ∈ (range k).image pc,
        ((resVec (fun _ _ => 0) pc cres k ω p : ℕ) : ℤ) ≡ c [ZMOD ((p ^ N.factorization p : ℕ) : ℤ)]) ↔
      inCyl (univ : Finset Unit) A k ω
  | 0, _, ω => ⟨fun _ => Finset.mem_univ (α := Unit) ω, fun _ p hp => by simp at hp⟩
  | k + 1, hk, ω => by
    have ih := core_cyl_aux hpcinj N c A hA k (by omega) ω.1
    simp only [inCyl]
    rw [← ih, hA k (by omega)]
    have himg : (range (k + 1)).image pc = insert (pc k) ((range k).image pc) := by
      rw [range_add_one, image_insert]
    rw [himg]
    simp only [mem_insert, forall_eq_or_imp, resVec, Function.update_self]
    rw [and_comm]
    apply and_congr_left
    intro _
    apply forall₂_congr
    intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
    have hjk : pc j ≠ pc k := fun h => by
      have := hpcinj j (by simp at hj; omega) k (by omega) h
      simp at hj; omega
    rw [Function.update_of_ne hjk]

variable (n : ι → ℕ) (b : ι → ℤ) (tag : ι → τ) (I : Finset ι)

/-- **The structural fields of `GridHyp`.** For the slice built from a covering family `b_l (mod n_l)`,
every field of `GridCase.GridHyp` holds, given the count `hcount`. -/
theorem gridHyp_of (P t R : ℕ → ℕ) (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ)
    (hcov : CoversFam I n b) (hn : ∀ l ∈ I, n l ≠ 0)
    (hpc : ∀ i < nC, (pc i).Prime) (hpcinj : ∀ i < nC, ∀ j < nC, pc i = pc j → i = j)
    (hcres : ∀ i < nC, ∀ r r' : Rc i, cres i r % pc i = cres i r' % pc i → r = r')
    (hq2 : ∀ k, 2 ≤ q k) (hqP : ∀ k < K, (q k).Prime)
    (hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k) (hcs : ∀ k < K, ∀ i < nC, q k ≠ pc i)
    (hexp : ∀ l ∈ I, ∀ k < K, (n l).factorization (q k) ≤ e k)
    (htag : ∀ l ∈ I, ∀ l' ∈ I, tag l = tag l' → n l = n l' → l = l')
    (hP : ∀ i, P i = q i ∨ P i + 1 = q i) (ht : ∀ i, t i ≤ P i) (hexp1 : ∀ i, q i = P i → e i ≤ 1)
    (hR : ∀ i, e i + 1 ≤ 2 ^ R i) (hparts : ∀ S ∈ parts, S ⊆ range nC)
    (hcount : ∀ k < K, ∀ βc β : ℕ → ℕ, (∀ c, βc c ≤ 1) →
      ((((I.filter fun l => (cls Rc pc cres nC q e K n b l).stage = some k).filter fun l =>
          (∀ i < k, (cls Rc pc cres nC q e K n b l).d i ≤ β i) ∧
            ∀ c ∈ cpart pc nC n l, 1 ≤ βc c).image (keyOf q K tag n)).card : ℝ) ≤
        Hr parts mult (fun c => (βc c : ℝ)) * ∏ i ∈ range k, (1 + (β i : ℝ))) :
    GridHyp Rc (Yq q e) nC K I (cls Rc pc cres nC q e K n b) q e P t R (keyOf q K tag n)
      (Acore Rc pc cres n b) (cpart pc nC n) parts mult where
  q_two := hq2
  card_Y := fun i => by simp
  P_eq := hP
  t_le := ht
  exp_one := hexp1
  R_ge := hR
  stage_lt := fun l _ s hs => (stg_spec q K hs).1
  prefix_ok := by
    intro l hl k hk i hik
    have hkK := (stg_spec q K hk).1
    have hde : (n l).factorization (q i) ≤ e i := hexp l hl i (by omega)
    refine ⟨hde, ?_⟩
    classical
    refine card_res_le (q i) (e i) _ (by have := hq2 i; omega) hde (b l) _ ?_
    intro y hy
    simp only [cls, crtA, mem_filter] at hy
    exact hy.2
  covers := fun x => cover_space (coreRes Rc pc cres nC) (cprimes pc nC) q (yres q e) I n b hcov K
    (fun p hp => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
      exact hpc i (mem_range.1 hi))
    hqP
    (fun k hk hmem => by
      obtain ⟨i, hi, hik⟩ := mem_image.1 hmem
      exact hcs k hk i (mem_range.1 hi) hik.symm)
    hqinj x
  core_cyl := by
    intro l _ k _ ω
    classical
    have := core_cyl_aux Rc pc cres nC hpcinj (n l) (b l) (Acore Rc pc cres n b l)
      (fun i _ r => by simp [Acore]) nC le_rfl ω
    rw [← this]
    simp only [cls, crtF, coreRes, cprimes, mem_filter, mem_univ, true_and]
  core_digit := by
    intro l hl k _ i hi
    classical
    obtain ⟨hir, hdvd⟩ := mem_filter.1 hi
    have hir' := mem_range.1 hir
    have hv : 1 ≤ (n l).factorization (pc i) :=
      ((hpc i hir').dvd_iff_one_le_factorization (hn l hl)).1 hdvd
    rw [card_le_one]
    intro r hr r' hr'
    simp only [Acore, mem_filter, mem_univ, true_and] at hr hr'
    have h3 := hr.trans hr'.symm
    have h4 : ((cres i r : ℕ) : ℤ) ≡ ((cres i r' : ℕ) : ℤ) [ZMOD ((pc i : ℕ) : ℤ)] := by
      refine Int.ModEq.of_dvd ?_ h3
      exact Int.natCast_dvd_natCast.2 (dvd_pow_self (pc i) (by omega))
    rw [Int.natCast_modEq_iff] at h4
    exact hcres i hir' r r' h4
  cpart_sub := fun l _ => filter_subset _ _
  parts_sub := hparts
  key_prev := by
    intro k l hl l' hl' hk hk' hkey
    have hkK := (stg_spec q K hk).1
    rw [keyOf_of_stage q K tag n (show stg q K (n l) = some k from hk),
      keyOf_of_stage q K tag n (show stg q K (n l') = some k from hk')] at hkey
    have hm := (Prod.mk.inj hkey).2
    refine ⟨fun i hi => ?_, ?_⟩
    · exact fact_eq_of_ordCompl hm (fun h => by have := hqinj i (by omega) k hkK h; omega)
    · classical
      unfold cpart
      apply filter_congr
      intro i hi
      have hir := mem_range.1 hi
      have hne : pc i ≠ q k := fun h => hcs k hkK i hir h.symm
      rw [(hpc i hir).dvd_iff_one_le_factorization (hn l hl),
        (hpc i hir).dvd_iff_one_le_factorization (hn l' hl'), fact_eq_of_ordCompl hm hne]
  key_exp := by
    intro k l hl l' hl' hk hk' hkey hd
    rw [keyOf_of_stage q K tag n (show stg q K (n l) = some k from hk),
      keyOf_of_stage q K tag n (show stg q K (n l') = some k from hk')] at hkey
    obtain ⟨htg, hm⟩ := Prod.mk.inj hkey
    exact htag l hl l' hl' htg (eq_of_ordCompl hm hd)
  exp_pos := by
    intro k l hl hk
    obtain ⟨hkK, hdvd⟩ := stg_spec q K (show stg q K (n l) = some k from hk)
    exact ((hqP k hkK).dvd_iff_one_le_factorization (hn l hl)).1 hdvd
  count := hcount

/-- **The grid criterion for the constructed slice.** With the hypotheses of `gridHyp_of`, a
covering family forces `1 ≤ coreMass + ∑_{k<K} stageCost k`. Contrapositively a certified total
below one excludes the covering family. -/
theorem grid_criterion_of (P t R : ℕ → ℕ) (parts : Finset (Finset ℕ)) (mult : Finset ℕ → ℕ)
    (hcov : CoversFam I n b) (hn : ∀ l ∈ I, n l ≠ 0)
    (hpc : ∀ i < nC, (pc i).Prime) (hpcinj : ∀ i < nC, ∀ j < nC, pc i = pc j → i = j)
    (hcres : ∀ i < nC, ∀ r r' : Rc i, cres i r % pc i = cres i r' % pc i → r = r')
    (hq2 : ∀ k, 2 ≤ q k) (hqP : ∀ k < K, (q k).Prime)
    (hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k) (hcs : ∀ k < K, ∀ i < nC, q k ≠ pc i)
    (hexp : ∀ l ∈ I, ∀ k < K, (n l).factorization (q k) ≤ e k)
    (htag : ∀ l ∈ I, ∀ l' ∈ I, tag l = tag l' → n l = n l' → l = l')
    (hP : ∀ i, P i = q i ∨ P i + 1 = q i) (ht : ∀ i, t i ≤ P i) (hexp1 : ∀ i, q i = P i → e i ≤ 1)
    (hR : ∀ i, e i + 1 ≤ 2 ^ R i) (hparts : ∀ S ∈ parts, S ⊆ range nC)
    (hcount : ∀ k < K, ∀ βc β : ℕ → ℕ, (∀ c, βc c ≤ 1) →
      ((((I.filter fun l => (cls Rc pc cres nC q e K n b l).stage = some k).filter fun l =>
          (∀ i < k, (cls Rc pc cres nC q e K n b l).d i ≤ β i) ∧
            ∀ c ∈ cpart pc nC n l, 1 ≤ βc c).image (keyOf q K tag n)).card : ℝ) ≤
        Hr parts mult (fun c => (βc c : ℝ)) * ∏ i ∈ range k, (1 + (β i : ℝ))) :
    1 ≤ coreMass (mCore Rc nC) I (cls Rc pc cres nC q e K n b) +
      ∑ k ∈ range K, stageCost Rc nC q P t R parts mult k :=
  grid_criterion (gridHyp_of Rc pc cres nC q e K n b tag I P t R parts mult hcov hn hpc hpcinj
    hcres hq2 hqP hqinj hcs hexp htag hP ht hexp1 hR hparts hcount)

/-- **The capped hypotheses for the constructed slice.** `GridCapHyp` from `GridHyp` and the cap data
(capped parts are parts, the presence sets, the caps `c_S`, the count with caps). -/
theorem gridCapHyp_of {P t R : ℕ → ℕ} {parts : Finset (Finset ℕ)} {mult : Finset ℕ → ℕ}
    (Kc : Finset (Finset ℕ)) (pres : Finset ℕ → Finset ℕ) (cap : Finset ℕ → ℕ)
    (h : GridHyp Rc (Yq q e) nC K I (cls Rc pc cres nC q e K n b) q e P t R (keyOf q K tag n)
      (Acore Rc pc cres n b) (cpart pc nC n) parts mult)
    (hKc : Kc ⊆ parts) (hpres : ∀ S ∈ Kc, pres S ⊆ range K)
    (hcap : ∀ S ∈ Kc, (pres S).card ≤ cap S)
    (hcount_cap : ∀ k < K, ∀ βc β : ℕ → ℕ, (∀ c, βc c ≤ 1) →
      ((((I.filter fun l => (cls Rc pc cres nC q e K n b l).stage = some k).filter fun l =>
          (∀ i < k, (cls Rc pc cres nC q e K n b l).d i ≤ β i) ∧
            ∀ c ∈ cpart pc nC n l, 1 ≤ βc c).image (keyOf q K tag n)).card : ℝ) ≤
        Hr parts mult (fun c => (βc c : ℝ)) * ∏ i ∈ range k, (1 + (β i : ℝ)) -
          Rcap Kc mult (fun c => (βc c : ℝ)) +
          ∑ S ∈ Kc.filter (fun S => k ∈ pres S), zS mult (fun c => (βc c : ℝ)) S) :
    GridCapHyp Rc (Yq q e) nC K I (cls Rc pc cres nC q e K n b) q e P t R (keyOf q K tag n)
      (Acore Rc pc cres n b) (cpart pc nC n) parts mult Kc pres cap :=
  { h with capped_sub := hKc, pres_sub := hpres, pres_card := hcap, count_cap := hcount_cap }

end construction

/-! ## The numerical parameters of the certificate -/

/-- `P = GridCert.stageP q` satisfies `P ∈ {q, q - 1}` for `q ≥ 2`, and `P = q` only for `q < 17`. -/
theorem stageP_eq (q : ℕ) (hq : 2 ≤ q) :
    (GridCert.stageP q = q ∨ GridCert.stageP q + 1 = q) ∧ (GridCert.stageP q = q → q < 17) := by
  unfold GridCert.stageP
  split_ifs with h <;> omega

end CaseInst

end NDCS
