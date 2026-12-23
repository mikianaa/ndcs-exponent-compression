/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 5.2: the multiplicities `(2, 2, 4)` of two different centres

Paper, Section 5.2 ("Two different centres"): *for the two individual core parts and their union, the
multiplicities are `(2, 2, 4)`*, and (Section 5) *the empty part has multiplicity one*. This is used by
all keys with two centres, the small ones (`57`, `511`, `5g`, `7g`, `gg`) and the large ones
(`5big`, `7big`, `11big`, `bigbig`, end of Section 5.2).

On a slice in the case `Assembly.TwoCase D b v p r` (`A` has a singleton at `p`, `B` a singleton at
`r`, `B ∪ C` centred at `r`, `C` containing `p`), every class of the slice lies in one of the four
lists base, `A`, `B`, `C` (`slice_lists`), and

* `A` is centred at `p` (`twoCase_A_centred`: `A` is intersecting by `ternary_slice` and has a
  singleton at `p`, so `Routing.centred_of_singleton` applies);
* `B` is centred at `r`, `C` at `p` and at `r` (hypotheses of `TwoCase`).

Hence a family of classes of the slice whose moduli contain `p` (resp. `r`) only if `m` does uses at
most `1 + [p ∣ m] + [r ∣ m] + [p ∣ m ∧ r ∣ m]` of the four lists (`twoCase_tags`).

`twoCase_hmult` is this statement in the exact form of the hypothesis `hmult` of
`CaseInst.count_of` / `CaseInst.gridHyp_of_mult` (`NDCS/CaseInstCount.lean`) for the slice family
`I = slice D b v`, moduli `n = proj`, lists `tag = listTag`, core primes `p, r` (positions `0, 1`),
and any multiplicity function with `mult {0} ≥ 2`, `mult {1} ≥ 2`, `mult {0, 1} ≥ 4`; the only
hypotheses on the stages are that the stage primes are primes different from `p` and `r`.

For the large centres (`p ≥ 17` or `r ≥ 17`) the grid framework of `CaseInst` does not apply as such
(its hypothesis `hcore1` asks exponent one at the core primes, which fails at a prime `≥ 17`); the
multiplicity statement `twoCase_tags` is nevertheless the same and is the combinatorial input of the
rows `(w, h, e)` of `multiple()` (`h = 1, 3, 3, 9` = `1 + 2`, `1 + 2`, `1 + 2 + 2 + 4`).
-/
import NDCS.AssemblyDefs
import NDCS.CaseInstCount

namespace NDCS

namespace MixedInst

open Finset Assembly

/-! ### The list of a class -/

open Classical in
/-- The list of a class of the slice: `0` base, `1` list `A`, `2` list `B`, `3` list `C`. -/
noncomputable def listTag (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) (d : ℕ) : ℕ :=
  if InBase D d then 0 else if InA D d then 1 else if InB D b v d then 2 else 3

theorem listTag_cases (D : Finset ℕ) (b : ℕ → ℤ) (v : ℤ) {d : ℕ} (hd : d ∈ slice D b v) :
    listTag D b v d = 0 ∨ (listTag D b v d = 1 ∧ InA D d) ∨ (listTag D b v d = 2 ∧ InB D b v d) ∨
      (listTag D b v d = 3 ∧ InC D b v d) := by
  classical
  unfold listTag
  by_cases h0 : InBase D d
  · left; simp [h0]
  by_cases h1 : InA D d
  · right; left; simp [h0, h1]
  by_cases h2 : InB D b v d
  · right; right; left; simp [h0, h1, h2]
  · right; right; right
    refine ⟨by simp [h0, h1, h2], ?_⟩
    rcases slice_lists D b v d hd with h | h | h | h
    · exact absurd h h0
    · exact absurd h h1
    · exact absurd h h2
    · exact h

/-! ### Centring of `A` -/

theorem red3_of_not_dvd {m : ℕ} (h : ¬ 3 ∣ m) : red 3 m = m := by
  unfold red; simp [h]

/-- **`A` is centred at `p`** in the two-centre case. -/
theorem twoCase_A_centred {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ} {p r : ℕ}
    (hctx : SliceCtx D a b v) (hc : TwoCase D b v p r) :
    ∀ d ∈ slice D b v, InA D d → p ∣ proj d := by
  classical
  obtain ⟨b', -, -, -, -, hA, -, -⟩ := hctx.facts
  obtain ⟨-, -, -, -, -, -, ⟨d₀, hd₀D, hA₀, hs₀⟩, -⟩ := hc
  have hd₀ : d₀ ∈ slice D b v := by
    simp only [slice, mem_filter]
    exact ⟨hd₀D, Or.inl hA₀.1⟩
  have hs₀' : SingletonAt p (proj d₀) := by
    unfold proj; rw [red3_of_not_dvd hA₀.1]; exact hs₀
  intro d hd hAd
  by_cases h : d = d₀
  · subst h
    obtain ⟨-, k, hk, he⟩ := hs₀'
    rw [he]; exact dvd_pow_self p (by omega)
  · exact dvd_of_meets_singleton hs₀' (hA d₀ hd₀ d hd (Ne.symm h) hA₀ hAd)

/-! ### The multiplicities -/

/-- `1 + [p ∣ m] + [r ∣ m] + [p ∣ m ∧ r ∣ m]`: the multiplicities `1, 2, 2, 4`. -/
def twoMult (p r m : ℕ) : ℕ :=
  1 + (if p ∣ m then 1 else 0) + (if r ∣ m then 1 else 0) + (if p ∣ m ∧ r ∣ m then 1 else 0)

/-- **The lists used by a family of classes** with moduli containing `p` (resp. `r`) only if `m`
does: at most `twoMult p r m`. -/
theorem twoCase_tags {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ} {p r : ℕ}
    (hctx : SliceCtx D a b v) (hc : TwoCase D b v p r) (s : Finset ℕ) (hs : s ⊆ slice D b v)
    (m : ℕ) (hp : ∀ d ∈ s, p ∣ proj d → p ∣ m) (hr : ∀ d ∈ s, r ∣ proj d → r ∣ m) :
    (s.image (listTag D b v)).card ≤ twoMult p r m := by
  classical
  have hAc := twoCase_A_centred hctx hc
  obtain ⟨-, -, -, -, -, -, -, -, -, hBC, hC⟩ := hc
  have hsub : s.image (listTag D b v) ⊆ (range 4).filter (fun i => i = 0 ∨ (i = 1 ∧ p ∣ m) ∨
      (i = 2 ∧ r ∣ m) ∨ (i = 3 ∧ p ∣ m ∧ r ∣ m)) := by
    intro i hi
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hi
    have hds := hs hd
    rw [mem_filter, mem_range]
    rcases listTag_cases D b v hds with h | ⟨h, hA⟩ | ⟨h, hB⟩ | ⟨h, hC'⟩
    · rw [h]; simp
    · rw [h]; exact ⟨by norm_num, Or.inr (Or.inl ⟨rfl, hp d hd (hAc d hds hA)⟩)⟩
    · rw [h]; exact ⟨by norm_num, Or.inr (Or.inr (Or.inl ⟨rfl, hr d hd (hBC d hds (Or.inl hB))⟩))⟩
    · rw [h]
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr ⟨rfl, hp d hd (hC d hds hC'),
        hr d hd (hBC d hds (Or.inr hC'))⟩))⟩
  refine le_trans (card_le_card hsub) ?_
  unfold twoMult
  by_cases hpm : p ∣ m <;> by_cases hrm : r ∣ m <;> simp only [hpm, hrm, if_true, if_false,
    and_true, and_false, or_false, and_self] <;> decide

/-! ### The form of `CaseInst.count_of` -/

/-- The two core primes `p, r` at the positions `0, 1`. -/
def pc2 (p r : ℕ) : ℕ → ℕ := fun i => if i = 0 then p else r

theorem cS_pc2 (p r m : ℕ) :
    CaseInst.cS (pc2 p r) 2 m =
      (if p ∣ m then {0} else ∅) ∪ (if r ∣ m then {1} else ∅) := by
  ext i
  simp only [CaseInst.cS, mem_filter, mem_range, mem_union]
  constructor
  · rintro ⟨hi, hd⟩
    rcases i with _ | _ | i
    · left; simp only [pc2, if_true] at hd; simp [hd]
    · right; simp only [pc2, show (0 + 1 : ℕ) ≠ 0 by norm_num, if_false] at hd; simp [hd]
    · omega
  · rintro (h | h)
    · split_ifs at h with hpm
      · rw [mem_singleton] at h; subst h; exact ⟨by norm_num, by simpa [pc2] using hpm⟩
      · simp at h
    · split_ifs at h with hrm
      · rw [mem_singleton] at h; subst h; exact ⟨by norm_num, by simpa [pc2] using hrm⟩
      · simp at h

/-- A prime `p` different from the prime `q` and dividing `n` divides `n` without its `q`-part. -/
theorem dvd_ordCompl_of_dvd {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : q ≠ p)
    (h : p ∣ n) : p ∣ n / q ^ n.factorization q := by
  have e := Nat.ordProj_mul_ordCompl_eq_self n q
  have hcop : Nat.Coprime p (q ^ n.factorization q) := by
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes hp hq).2 (Ne.symm hpq)
  rw [← e] at h
  exact hcop.dvd_of_dvd_mul_left h

/-- **`hmult` of `CaseInst.count_of` for two centres.** On a slice in the case `TwoCase D b v p r`,
for stage primes different from `p` and `r`, the number of lists having a class at the stage `k`
with remaining factor `m` is at most `1` for the empty core part and `mult S` otherwise, for any
`mult` with `mult {0} ≥ 2`, `mult {1} ≥ 2`, `mult {0, 1} ≥ 4` (the paper's `(2, 2, 4)`). -/
theorem twoCase_hmult {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ} {p r : ℕ}
    (hctx : SliceCtx D a b v) (hc : TwoCase D b v p r) (q : ℕ → ℕ) (K : ℕ)
    (hqP : ∀ k < K, (q k).Prime) (hcs : ∀ k < K, q k ≠ p ∧ q k ≠ r)
    (mult : Finset ℕ → ℕ) (h0 : 2 ≤ mult {0}) (h1 : 2 ≤ mult {1}) (h01 : 4 ≤ mult {0, 1}) :
    ∀ k < K, ∀ m : ℕ,
      (((slice D b v).filter fun l => CaseInst.stg q K (proj l) = some k ∧
          proj l / q k ^ (proj l).factorization (q k) = m).image (listTag D b v)).card ≤
        if CaseInst.cS (pc2 p r) 2 m = ∅ then 1 else mult (CaseInst.cS (pc2 p r) 2 m) := by
  classical
  intro k hk m
  have hpP : p.Prime := hc.2.1
  have hrP : r.Prime := hc.2.2.1
  have hpr : p ≠ r := hc.2.2.2.1
  set s := (slice D b v).filter fun l => CaseInst.stg q K (proj l) = some k ∧
    proj l / q k ^ (proj l).factorization (q k) = m
  have hs : s ⊆ slice D b v := filter_subset _ _
  have hdiv : ∀ x, x.Prime → q k ≠ x → ∀ d ∈ s, x ∣ proj d → x ∣ m := by
    intro x hx hqx d hd hxd
    have hm := (mem_filter.1 hd).2.2
    rw [← hm]
    exact dvd_ordCompl_of_dvd hx (hqP k hk) hqx hxd
  have ht := twoCase_tags hctx hc s hs m (hdiv p hpP (hcs k hk).1) (hdiv r hrP (hcs k hk).2)
  refine le_trans ht ?_
  rw [cS_pc2]
  unfold twoMult
  by_cases hpm : p ∣ m <;> by_cases hrm : r ∣ m <;>
    simp only [hpm, hrm, if_true, if_false, and_self, and_true, and_false]
  · rw [show ({0} : Finset ℕ) ∪ {1} = {0, 1} by rfl]
    simp only [insert_ne_empty, if_false]
    omega
  · simp only [union_empty, singleton_ne_empty, if_false]; omega
  · simp only [empty_union, singleton_ne_empty, if_false]; omega
  · simp

end MixedInst

end NDCS
