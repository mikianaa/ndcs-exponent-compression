/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

Concrete one-centre slice instantiation for the routed cases of Theorem 4.
-/
import NDCS.InstOneGrid
import NDCS.AssemblyCopies

namespace NDCS
namespace InstOne

open Finset Assembly GridRun GridCase


theorem slice_small_exp {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) :
    ∀ d ∈ slice D b v, ∀ s, s.Prime → s < 17 → (proj d).factorization s ≤ 1 := by
  intro d hd s hs hs17
  have hs6 : s ∈ sixPrimes := by
    interval_cases s <;> first | decide | (norm_num at hs)
  have hn : proj d ≠ 0 := by have := ctx.one_lt d hd; omega
  by_contra h
  have hdv : s ^ 2 ∣ proj d := (hs.pow_dvd_iff_le_factorization hn).2 (by omega)
  exact ctx.counter.sq s hs6 d (mem_erase.1 (mem_erase_of_slice hd)).2 (hdv.trans (proj_dvd d))

theorem slice_prime_ge {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) :
    ∀ d ∈ slice D b v, ∀ s ∈ (proj d).primeFactors, 5 ≤ s := by
  intro d hd s hs
  obtain ⟨hsP, hsd, _⟩ := Nat.mem_primeFactors.1 hs
  have h2 : s ≠ 2 := fun h => (ctx.cop d hd).1 (h ▸ hsd)
  have h3 : s ≠ 3 := fun h => (ctx.cop d hd).2 (h ▸ hsd)
  have h4 : s ≠ 4 := fun h => by rw [h] at hsP; norm_num at hsP
  have := hsP.two_le
  omega

/-- A sufficiently small number of original prime classes leaves enough digits for the
normalization. -/
theorem choose_digits {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (p r : ℕ) (hp : 0 < p) (hc : (I.filter (fun l => n l = p)).card + r ≤ p) :
    ∃ Rset : Finset ℕ, Rset.card = r ∧ Rset ⊆ range p ∧
      ∀ l ∈ I, n l = p → digit b p l ∉ Rset := by
  classical
  let U := (I.filter (fun l => n l = p)).image (digit b p)
  have hU : U ⊆ range p := by
    intro i hi
    obtain ⟨l, _, rfl⟩ := mem_image.1 hi
    exact mem_range.2 (digit_lt b p hp l)
  have hcard := card_sdiff_add_card_eq_card hU
  have hUC : U.card ≤ (I.filter (fun l => n l = p)).card := card_image_le
  obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq (show r ≤ ((range p) \ U).card from by
    rw [card_range] at hcard; omega)
  refine ⟨R, hRc, hR.trans (sdiff_subset), ?_⟩
  intro l hl hn hmem
  exact (mem_sdiff.1 (hR hmem)).2 (mem_image.2 ⟨l, mem_filter.2 ⟨hl, hn⟩, rfl⟩)



/-- Moduli on the chosen digits whose only outside prime is a prime power. -/
noncomputable def pairOn {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (p : ℕ) (Rset : Finset ℕ) : Finset ι :=
  open Classical in I.filter fun l =>
    (∃ s a : ℕ, s.Prime ∧ s ≠ p ∧ 1 ≤ a ∧ n l = p * s ^ a) ∧ digit b p l ∈ Rset

/-- The unique outside prime and its exponent are read from the remaining factor. -/
def pairOut {ι : Type*} (n : ι → ℕ) (p : ℕ) (l : ι) : ℕ := (n l / p).minFac

theorem pairOut_eq {ι : Type*} (n : ι → ℕ) (p : ℕ) (hp : 0 < p)
    (l : ι) (s a : ℕ) (hs : s.Prime) (ha : 1 ≤ a) (hn : n l = p * s ^ a) :
    pairOut n p l = s := by
  unfold pairOut
  rw [hn, Nat.mul_div_cancel_left _ hp, hs.pow_minFac (by omega : a ≠ 0)]

theorem pair_form {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (p : ℕ) (Rset : Finset ℕ) (hp : p.Prime) (l : ι) (hl : l ∈ pairOn I n b p Rset) :
    (pairOut n p l).Prime ∧ n l = p * pairOut n p l ^ (n l / p).factorization (pairOut n p l) := by
  classical
  obtain ⟨_, ⟨s, a, hs, hne, ha, hn⟩, _⟩ := mem_filter.1 hl
  have hq := pairOut_eq n p hp.pos l s a hs ha hn
  rw [hq, hn, Nat.mul_div_cancel_left _ hp.pos, Nat.factorization_pow_self hs]
  exact ⟨hs, rfl⟩

/-- Distinct outside prime powers on remaining digits consume distinct digits, even
when they lie in different original lists. -/
theorem pairOn_card {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (p : ℕ) (Rset : Finset ℕ) (hp : p.Prime) (hND : IsNDFam I n b) :
    ((pairOn I n b p Rset).image (pairOut n p)).card ≤ Rset.card := by
  classical
  let S : Finset ℕ := {p}
  let R : ℕ → Finset ℤ := fun _ => Rset.image (fun x : ℕ => (x : ℤ))
  let W := pairOn I n b p Rset
  have hS : ∀ s ∈ S, s.Prime := by
    intro s hs; have he : s = p := mem_singleton.1 hs; rw [he]; exact hp
  have hW : W ⊆ I := filter_subset _ _
  have hform : ∀ l ∈ W, n l = (∏ s ∈ S, s) * pairOut n p l ^
      (n l / p).factorization (pairOut n p l) :=
    fun l hl => by simpa [S] using (pair_form I n b p Rset hp l hl).2
  have hdig : ∀ l ∈ W, ∀ s ∈ S, b l % (s : ℤ) ∈ R s := by
    intro l hl s hs
    have he : s = p := mem_singleton.1 hs
    subst s
    have hd := (mem_filter.1 hl).2.2
    exact mem_image.2 ⟨digit b p l, hd, digit_cast b p hp.pos l⟩
  have hh := cap_card I n b hND S hS (by simp [S]) R W hW (pairOut n p)
    (fun l => (n l / p).factorization (pairOut n p l))
    (fun l hl => (pair_form I n b p Rset hp l hl).1) hform hdig
  have hr : (R p).card = Rset.card := card_image_of_injective _ (by
    intro x y h; exact Int.ofNat.inj h)
  simpa [S, hr, W] using hh

theorem pairOn_mem {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (p : ℕ) (Rset : Finset ℕ) (hp : p.Prime)
    (l : ι) (hl : l ∈ I) (s a : ℕ) (hs : s.Prime) (hne : s ≠ p) (ha : 1 ≤ a)
    (hn : n l = p * s ^ a) (hd : digit b p l ∈ Rset) :
    s ∈ (pairOn I n b p Rset).image (pairOut n p) := by
  classical
  exact mem_image.2 ⟨l, mem_filter.2 ⟨hl, ⟨s, a, hs, hne, ha, hn⟩, hd⟩,
    pairOut_eq n p hp.pos l s a hs ha hn⟩

theorem pairOn_subset {D : Finset ℕ} {b : ℕ → ℤ} {v : ℤ}
    (p : ℕ) (b' : ℕ → ℤ) (Rset : Finset ℕ) :
    (pairOn (slice D b v) proj b' p Rset).image (pairOut proj p) ⊆ pairPrimes D b v p := by
  classical
  intro s hs
  obtain ⟨l, hl, rfl⟩ := mem_image.1 hs
  obtain ⟨hI, hform, _⟩ := mem_filter.1 hl
  exact mem_image.2 ⟨l, mem_filter.2 ⟨hI, hform⟩, rfl⟩

/-- Structural slice conditions suffice for the ordinary one-centre contradiction. The
normalization uses an arbitrary set of remaining digits of size `r`; the cap is either
geometric (`r ≤ c`) or the nonsaturation bound for the original pairs. -/
theorem slice_one_contra {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (p r mm c : ℕ) (T : List ℕ)
    (hkey : (p = 5 ∧ r = 2 ∧ mm = 3 ∧ c = 2 ∧ T = GridCert.schedPlain) ∨
      (p = 5 ∧ r = 3 ∧ mm = 4 ∧ c = 2 ∧ T = GridCert.sched5f) ∨
      (p = 7 ∧ r = 4 ∧ mm = 4 ∧ c = 3 ∧ T = GridCert.sched7f))
    (hp : p.Prime) (hp17 : p < 17) (hr : 0 < r)
    (hcen : AllCentred D b v p)
    (S : Finset ℕ) (hS : S.card ≤ mm)
    (htags : ∀ l ∈ slice D b v, sliceTag D b v l ∈ S)
    (hcopy : ((slice D b v).filter (fun l => proj l = p)).card + r ≤ p)
    (hcap : r ≤ c ∨ (pairPrimes D b v p).card ≤ c) : False := by
  classical
  obtain ⟨b', _, hND, hcov, _⟩ := ctx.facts
  obtain ⟨R, hR, hRsub, hcore⟩ := choose_digits (slice D b v) proj b' p r hp.pos hcopy
  have hRn : R.Nonempty := Finset.card_pos.1 (by rw [hR]; exact hr)
  letI : Nonempty {x // x ∈ R} := ⟨⟨hRn.choose, hRn.choose_spec⟩⟩
  let Q := (pairOn (slice D b v) proj b' p R).image (pairOut proj p)
  have hQ : Q.card ≤ c := by
    rcases hcap with hc | hc
    · exact (pairOn_card (slice D b v) proj b' p R hp hND).trans (hR.symm ▸ hc)
    · exact (card_le_card (pairOn_subset p b' R)).trans hc
  exact one_centre_contra (slice D b v) proj b' (sliceTag D b v) p R r mm c T hkey hp hp17
    hR hRsub hcov ctx.one_lt (slice_small_exp ctx) (slice_prime_ge ctx) hcore (sliceTag_inj ctx)
    0 S hS (sliceTag_base hcen) (fun l hl _ => htags l hl) Q hQ
    (pairOn_mem (slice D b v) proj b' p R hp)

theorem case_5t {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (h : T5Case D b v) : False := by
  have ht := sliceTag_three ctx h.1
  have hcopy := slice_copy_card ctx 5 {0, 2, 3} ht
  have hc : ({0, 2, 3} : Finset ℕ).card = 3 := by decide
  rw [hc] at hcopy
  exact slice_one_contra ctx 5 2 3 2 GridCert.schedPlain (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (by decide) (by decide) (by decide) h.2.1 {0, 2, 3} (by decide) ht (by omega) (Or.inl le_rfl)



/-- Nonsaturated 5f, retaining the actual bound on the number of centre copies. -/
theorem case_5f_of_copy {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (hcen : AllCentred D b v 5)
    (hc : ((slice D b v).filter (fun l => proj l = 5)).card ≤ 2)
    (hs : ¬ Saturated D b v 5 3) : False := by
  have hn : (pairPrimes D b v 5).card ≤ 2 := by unfold Saturated at hs; omega
  exact slice_one_contra ctx 5 3 4 2 GridCert.sched5f
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)) (by decide) (by decide) (by decide)
    hcen (range 4) (by decide) (sliceTag_four D b v) (by omega) (Or.inr hn)

/-- Nonsaturated 7f, retaining the actual bound on the number of centre copies. -/
theorem case_7f_of_copy {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (hcen : AllCentred D b v 7)
    (hc : ((slice D b v).filter (fun l => proj l = 7)).card ≤ 3)
    (hs : ¬ Saturated D b v 7 4) : False := by
  have hn : (pairPrimes D b v 7).card ≤ 3 := by unfold Saturated at hs; omega
  exact slice_one_contra ctx 7 4 4 3 GridCert.sched7f
    (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)) (by decide) (by decide) (by decide)
    hcen (range 4) (by decide) (sliceTag_four D b v) (by omega) (Or.inr hn)



/-- The actual routed nonsaturated 5f case, with its strengthened copy witness. -/
theorem case_5f {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (h : F5Case D b v) (hs : ¬ Saturated D b v 5 3) : False :=
  case_5f_of_copy ctx h.2.2.2.1 h.2.2.2.2.2 hs

/-- The actual routed nonsaturated 7f case, with its strengthened copy witness. -/
theorem case_7f {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (h : F7Case D b v) (hs : ¬ Saturated D b v 7 4) : False :=
  case_7f_of_copy ctx h.2.1 h.2.2.2 hs


end InstOne
end NDCS
