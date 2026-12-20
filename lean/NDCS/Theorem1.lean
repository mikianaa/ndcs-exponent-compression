/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 1 from Lemma 3 and Theorem 4

**Theorem 1 (paper).** For an ordering `π₁, …, π₆` of `{2, 3, 5, 7, 11, 13}` put `D₀ = D` and
`D_r = T_{π_r}(D_{r-1})`. If `c_{π_r}(D_{r-1}) < 1` for every `r`, no assignment on `D` is an NDCS.

We prove it, conditional on Theorem 4 (`SixPrimeTheorem`), for any list of primes that contains the
six small primes; an ordering of the six primes is the special case of the paper.
-/
import NDCS.Cost
import NDCS.Squarefree

namespace NDCS

open Finset

/-- `D_r`: apply the compressions along a list of primes. -/
def chain : List ℕ → Finset ℕ → Finset ℕ
  | [], D => D
  | p :: l, D => chain l (D.image (Tp p))

/-- The hypothesis of Theorem 1: every compression step costs less than one. -/
def CostOK : List ℕ → Finset ℕ → Prop
  | [], _ => True
  | p :: l, D => cost p D < 1 ∧ CostOK l (D.image (Tp p))

/-- A marked member of a subset is marked in the larger set. -/
theorem marked_mono {p : ℕ} {E D : Finset ℕ} (hED : E ⊆ D) {d : ℕ} (h : Marked p E d) :
    Marked p D d := by
  obtain ⟨d', hd', h1⟩ := h
  exact ⟨d', hED hd', h1⟩

theorem cost_mono (p : ℕ) {E D : Finset ℕ} (hED : E ⊆ D) : cost p E ≤ cost p D := by
  classical
  unfold cost
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    simp only [mem_filter] at hd ⊢
    exact ⟨hED hd.1, marked_mono hED hd.2⟩
  · intro d _ _
    positivity

theorem chain_mono : ∀ (l : List ℕ) {E D : Finset ℕ}, E ⊆ D → chain l E ⊆ chain l D
  | [], _, _, h => h
  | _ :: l, _, _, h => chain_mono l (image_subset_image h)

theorem costOK_mono : ∀ (l : List ℕ) {E D : Finset ℕ}, E ⊆ D → CostOK l D → CostOK l E
  | [], _, _, _, _ => trivial
  | p :: l, _, _, h, ⟨h1, h2⟩ =>
    ⟨lt_of_le_of_lt (cost_mono p h) h1, costOK_mono l (image_subset_image h) h2⟩

/-- Lemma 3 with the quantitative hypothesis `c_p(D) < 1`. -/
theorem compression_of_cost (p : ℕ) (hp : p.Prime) (D : Finset ℕ) (a : ℕ → ℤ) (hN : IsNDCS D a)
    (hcost : cost p D < 1) :
    ∃ D' : Finset ℕ, ∃ a' : ℕ → ℤ, D' ⊆ D.image (Tp p) ∧ IsNDCS D' a' := by
  choose lift hlift havoid using lifts_of_cost_lt_one p hp D a hcost
  exact compression p hp D a hN lift hlift (fun r d hd hm => havoid r d hd hm)

/-- Iterating Lemma 3 along the list. -/
theorem exists_NDCS_sub_chain : ∀ (l : List ℕ), (∀ q ∈ l, q.Prime) →
    ∀ (D : Finset ℕ) (a : ℕ → ℤ), CostOK l D → IsNDCS D a →
      ∃ E : Finset ℕ, ∃ b : ℕ → ℤ, E ⊆ chain l D ∧ IsNDCS E b
  | [], _, D, a, _, hN => ⟨D, a, subset_refl _, hN⟩
  | p :: l, hl, D, a, ⟨hc, hcl⟩, hN => by
    obtain ⟨D', a', hsub, hN'⟩ :=
      compression_of_cost p (hl p List.mem_cons_self) D a hN hc
    obtain ⟨E, b, hE, hNE⟩ := exists_NDCS_sub_chain l (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      D' a' (costOK_mono l hsub hcl) hN'
    exact ⟨E, b, hE.trans (chain_mono l hsub), hNE⟩

/-! ## Exponents after compression -/

theorem Tp_ne_zero {p d : ℕ} (hd : d ≠ 0) : Tp p d ≠ 0 := by
  intro h
  have := Tp_dvd p d
  rw [h, zero_dvd_iff] at this
  exact hd this

theorem vp_Tp_self_le_one {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) : vp p (Tp p d) ≤ 1 := by
  unfold Tp
  split_ifs with h
  · omega
  · unfold vp
    rw [Nat.factorization_mul (pfree_ne_zero hd) hp.ne_zero, Finsupp.add_apply,
      hp.factorization_self]
    have : (pfree p d).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd
        ((Nat.Prime.coprime_iff_not_dvd hp).1 (coprime_p_pfree hp hd))
    omega

theorem vp_le_of_dvd {q d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) (h : d ∣ n) : vp q d ≤ vp q n :=
  (Nat.factorization_le_iff_dvd hd hn).2 h q

/-- Every member of `D_r` divides a member of `D`. -/
theorem chain_dvd : ∀ (l : List ℕ) (D : Finset ℕ), ∀ d ∈ chain l D, ∃ d0 ∈ D, d ∣ d0
  | [], _, d, hd => ⟨d, hd, dvd_rfl⟩
  | p :: l, D, d, hd => by
    obtain ⟨d1, hd1, hdd1⟩ := chain_dvd l (D.image (Tp p)) d hd
    obtain ⟨d0, hd0, rfl⟩ := mem_image.1 hd1
    exact ⟨d0, hd0, hdd1.trans (Tp_dvd p d0)⟩

theorem chain_ne_zero : ∀ (l : List ℕ) (D : Finset ℕ), (∀ d ∈ D, d ≠ 0) → ∀ d ∈ chain l D, d ≠ 0
  | [], _, h, d, hd => h d hd
  | p :: l, D, h, d, hd => chain_ne_zero l (D.image (Tp p)) (by
      intro e he
      obtain ⟨d0, hd0, rfl⟩ := mem_image.1 he
      exact Tp_ne_zero (h d0 hd0)) d hd

/-- After the compressions, every exponent at a listed prime is at most one. -/
theorem vp_chain_le_one : ∀ (l : List ℕ), (∀ q ∈ l, q.Prime) → ∀ (D : Finset ℕ),
    (∀ d ∈ D, d ≠ 0) → ∀ d ∈ chain l D, ∀ q ∈ l, vp q d ≤ 1
  | [], _, _, _, _, _, q, hq => absurd hq List.not_mem_nil
  | p :: l, hl, D, h0, d, hd, q, hq => by
    have h0' : ∀ e ∈ D.image (Tp p), e ≠ 0 := by
      intro e he
      obtain ⟨d0, hd0, rfl⟩ := mem_image.1 he
      exact Tp_ne_zero (h0 d0 hd0)
    rcases List.mem_cons.1 hq with rfl | hq'
    · obtain ⟨d1, hd1, hdd1⟩ := chain_dvd l (D.image (Tp q)) d hd
      obtain ⟨d0, hd0, rfl⟩ := mem_image.1 hd1
      have hdne := chain_ne_zero l _ h0' d hd
      exact (vp_le_of_dvd hdne (Tp_ne_zero (h0 d0 hd0)) hdd1).trans
        (vp_Tp_self_le_one (hl q List.mem_cons_self) (h0 d0 hd0))
    · exact vp_chain_le_one l (fun r hr => hl r (List.mem_cons_of_mem _ hr)) _ h0' d hd q hq'

/-- **Theorem 1** (conditional on Theorem 4). -/
theorem theorem1 (h4 : SixPrimeTheorem) (l : List ℕ) (hl : ∀ q ∈ l, q.Prime)
    (hsix : ∀ q ∈ sixPrimes, q ∈ l) (D : Finset ℕ) (a : ℕ → ℤ) (hc : CostOK l D) :
    ¬ IsNDCS D a := by
  intro hN
  obtain ⟨E, b, hE, hNE⟩ := exists_NDCS_sub_chain l hl D a hc hN
  have hD0 : ∀ d ∈ D, d ≠ 0 := fun d hd => by have := hN.1 d hd; omega
  have hE0 : ∀ d ∈ E, d ≠ 0 := fun d hd => by have := hNE.1 d hd; omega
  apply h4 E b _ hNE
  intro q hq hdiv
  have hqp : q.Prime := hl q (hsix q hq)
  obtain ⟨d, hd, hd2⟩ := sq_dvd_finset_lcm hqp E hE0 hdiv
  have h2 : 2 ≤ vp q d := (hqp.pow_dvd_iff_le_factorization (hE0 d hd)).1 hd2
  have h1 := vp_chain_le_one l hl D hD0 d (hE hd) q (hsix q hq)
  omega

end NDCS
