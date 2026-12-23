/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

The structural saturation property for normalized one-centre slices, Section 5.1.
-/
import NDCS.InstOneSlice
import NDCS.GridSatDeduction
import NDCS.SatInstStage

namespace NDCS
namespace InstOne

open Finset GridCase CaseInst Slice

/-- Equality of the pair-prime cap makes the digit image exhaust the chosen core digits.
The assertion is about the retained classes, not merely the original pair-prime count. -/
theorem pairOn_digits_eq {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (p : ℕ) (Rset : Finset ℕ) (hp : p.Prime) (hND : IsNDFam I n b)
    (hsat : Rset.card ≤ ((pairOn I n b p Rset).image (pairOut n p)).card) :
    (pairOn I n b p Rset).image (digit b p) = Rset := by
  classical
  let W := pairOn I n b p Rset
  let A := W.image (digit b p)
  have hA : A ⊆ Rset := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hx
    exact (mem_filter.1 hl).2.2
  have hW : pairOn I n b p A = W := by
    ext l
    constructor
    · intro hl
      obtain ⟨hI, hf, hd⟩ := mem_filter.1 hl
      exact mem_filter.2 ⟨hI, hf, hA hd⟩
    · intro hl
      obtain ⟨hI, hf, hd⟩ := mem_filter.1 hl
      exact mem_filter.2 ⟨hI, hf, mem_image.2 ⟨l, hl, rfl⟩⟩
  have hcap := pairOn_card I n b p A hp hND
  rw [hW] at hcap
  exact eq_of_subset_of_card_le hA (hsat.trans hcap)

/-- Every covered core digit has a pair witness as soon as the retained pair count reaches
the number of digits. By ND, any class with this digit and divisible by the centre prime
has a remaining factor divisible by one of the outside primes. -/
theorem pairOn_sat_forces {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (p : ℕ) (Rset : Finset ℕ) (hp : p.Prime) (hND : IsNDFam I n b)
    (hsat : Rset.card ≤ ((pairOn I n b p Rset).image (pairOut n p)).card)
    (l : ι) (hl : l ∈ I) (hdiv : p ∣ n l) (hdig : digit b p l ∈ Rset) :
    ∃ q ∈ (pairOn I n b p Rset).image (pairOut n p), q ∣ n l / p := by
  classical
  let Q := (pairOn I n b p Rset).image (pairOut n p)
  let A : Set ℤ := {x | ∃ d ∈ Rset, (d : ℤ) = x}
  have hQ : ∀ q ∈ Q, q.Prime := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
    exact (pair_form I n b p Rset hp j hj).1
  have hA : ∀ σ ∈ A, ∃ κ ∈ I, ∃ q ∈ Q, ∃ a, 1 ≤ a ∧
      n κ = p * q ^ a ∧ b κ ≡ σ [ZMOD (p : ℤ)] := by
    intro σ hσ
    obtain ⟨x, hx, rfl⟩ := hσ
    rw [← pairOn_digits_eq I n b p Rset hp hND hsat] at hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    obtain ⟨hI, ⟨s, a, hs, hne, ha, hn⟩, hd⟩ := mem_filter.1 hj
    have hmem : s ∈ Q := pairOn_mem I n b p Rset hp j hI s a hs hne ha hn hd
    exact ⟨j, hI, s, hmem, a, ha, hn, modEq_digit b p hp.pos j⟩
  exact GridSat.sat_forces_divisor_fam I n b hND p hp Q hQ A hA l hl (n l / p)
    (Nat.mul_div_cancel' hdiv).symm
    ⟨(digit b p l : ℤ), ⟨digit b p l, hdig, rfl⟩, modEq_digit b p hp.pos l⟩

/-- Ordinary staged normalized classes containing the centre must be original classes with
a retained digit. Thus the structural saturation divisor conclusion survives normalization. -/
theorem norm_sat_forces {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (p : ℕ) (Rset : Finset ℕ) (hp : p.Prime) (hND : IsNDFam I n b)
    (hsat : Rset.card ≤ ((pairOn I n b p Rset).image (pairOut n p)).card)
    (q : ℕ → ℕ) (K : ℕ) (hqP : ∀ k < K, (q k).Prime) (hqcs : ∀ k < K, q k ≠ p)
    (l : ι ⊕ ℕ) (hl : l ∈ nI I n b p Rset)
    (hst : stg q K (nN n p l) ≠ none) (hd : p ∣ nN n p l) :
    ∃ s ∈ (pairOn I n b p Rset).image (pairOut n p), s ∣ nN n p l / p := by
  classical
  obtain ⟨j, hj, rfl⟩ := norm_staged_original I n b p Rset q K hp hqP hqcs hl hst
  have hx := (mem_filter.1 (inl_mem_disjSum.1 hl)).2
  exact pairOn_sat_forces I n b p Rset hp hND hsat j hj hd (hx hd)


/- Saturation at a stage outside the pair-prime set excludes at least the squarefree
products of the successful previous positions outside that set. -/
section sat_count
variable {ι τ : Type*} [DecidableEq τ]
variable (p : ℕ) (q : ℕ → ℕ) (K : ℕ) (n : ι → ℕ) (tag : ι → τ) (I : Finset ι)
theorem count_sat_absent (hp : p.Prime) (hqP : ∀ k < K, (q k).Prime)
    (hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k) (hqcs : ∀ k < K, q k ≠ p)
    (hn : ∀ l ∈ I, n l ≠ 0) (hcore1 : ∀ l ∈ I, (n l).factorization p ≤ 1)
    (hprimes : ∀ l ∈ I, ∀ r ∈ (n l).primeFactors, r = p ∨ ∃ i < K, q i = r)
    (mm : ℕ) (t₀ : τ) (hbase : ∀ l ∈ I, stg q K (n l) ≠ none → ¬ p ∣ n l → tag l = t₀)
    (Tset : Finset τ) (hT : Tset.card ≤ mm) (htags : ∀ l ∈ I, stg q K (n l) ≠ none → p ∣ n l → tag l ∈ Tset)
    {k : ℕ} (hk : k < K) (βc β : ℕ → ℕ) (hβc : ∀ c, βc c ≤ 1)
    (Q : Finset ℕ) (hQ : ∀ u ∈ Q, u.Prime) (hQp : p ∉ Q) (hQk : q k ∉ Q)
    (hsat : ∀ l ∈ I, stg q K (n l) = some k → p ∣ n l → ∃ u ∈ Q, u ∣ n l) :
    ((((I.filter fun l => stg q K (n l) = some k).filter fun l =>
          (∀ i < k, (n l).factorization (q i) ≤ β i) ∧
            ∀ c ∈ cpart (fun _ => p) 1 n l, 1 ≤ βc c).image (keyOf q K tag n)).card : ℝ) ≤
      (1 + (mm : ℝ) * (βc 0 : ℝ)) * ∏ i ∈ range k, (1 + (β i : ℝ)) -
        (mm : ℝ) * (βc 0 : ℝ) * 2 ^ ((range k).filter fun i => q i ∉ Q ∧ 1 ≤ β i).card := by
  classical
  set s := (I.filter fun l => stg q K (n l) = some k).filter fun l =>
    (∀ i < k, (n l).factorization (q i) ≤ β i) ∧ ∀ c ∈ cpart (fun _ => p) 1 n l, 1 ≤ βc c
    with hs_def
  set Pk := s.image (keyOf q K tag n)
  set O := (range k).image q
  set G := ordGrid O (Xq q k β)
  set A := G.filter fun m => ∃ u ∈ Q, u ∣ m
  have hmem : ∀ l ∈ s, l ∈ I ∧ stg q K (n l) = some k ∧
      (∀ i < k, (n l).factorization (q i) ≤ β i) ∧ ∀ c ∈ cpart (fun _ => p) 1 n l, 1 ≤ βc c := by
    intro l hl
    obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
    obtain ⟨hl3, hl4⟩ := mem_filter.1 hl1
    exact ⟨hl3, hl4, hl2⟩
  set mr : ι → ℕ := fun l => n l / q k ^ (n l).factorization (q k)
  have hkey : ∀ l ∈ s, keyOf q K tag n l = (tag l, mr l) :=
    fun l hl => keyOf_of_stage q K tag n (hmem l hl).2.1
  have hpk : p ≠ q k := (hqcs k hk).symm
  have hmem_ne : ∀ l ∈ s, mr l ≠ 0 := fun l hl => (Nat.ordCompl_pos _ (hn l (hmem l hl).1)).ne'
  -- the ordinary part of the remaining factor lies in the grid
  have hG : ∀ l ∈ s, (mr l) / p ^ (mr l).factorization p ∈ G := by
    intro l hl
    obtain ⟨hlI, hst, hβ, -⟩ := hmem l hl
    obtain ⟨hne, hpf, hfac⟩ := stage_facts p q K n I hqP hqcs hn hprimes hk hlI hst
    have hne' : mr l ≠ 0 := hne
    refine mem_ordGrid O (Xq q k β) (Nat.ordCompl_pos _ hne').ne' ?_ ?_
    · intro r hr
      have hrp : r ≠ p := by
        intro h
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, h, Nat.factorization_ordCompl,
          Finsupp.erase_same] at hr
        exact hr rfl
      have hr' : r ∈ (mr l).primeFactors := by
        rw [Nat.mem_primeFactors] at hr ⊢
        exact ⟨hr.1, hr.2.1.trans (Nat.ordCompl_dvd _ _), hne'⟩
      rcases hpf r hr' with h | ⟨i, hi, rfl⟩
      · exact absurd h hrp
      · exact mem_image.2 ⟨i, mem_range.2 hi, rfl⟩
    · intro r
      rw [Nat.factorization_ordCompl]
      by_cases hrp : r = p
      · rw [hrp, Finsupp.erase_same]; exact Nat.zero_le _
      rw [Finsupp.erase_ne hrp]
      by_cases hr : r ∈ (mr l).primeFactors
      · rcases hpf r hr with h | ⟨i, hi, rfl⟩
        · exact absurd h hrp
        · rw [Xq_eq hqinj hk.le β hi]
          have hik : q i ≠ q k := fun h => by have := hqinj i (by omega) k hk h; omega
          show (mr l).factorization (q i) ≤ β i
          rw [hfac (q i) hik]
          exact hβ i hi
      · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hr
        rw [hr]; exact Nat.zero_le _
  -- `p` divides the remaining factor iff it divides the modulus
  have hdiv : ∀ l ∈ s, (p ∣ mr l ↔ p ∣ n l) := by
    intro l hl
    obtain ⟨hlI, -, -, -⟩ := hmem l hl
    show p ∣ n l / q k ^ (n l).factorization (q k) ↔ p ∣ n l
    rw [hp.dvd_iff_one_le_factorization (Nat.ordCompl_pos _ (hn l hlI)).ne',
      fact_ordCompl_ne _ hpk, hp.dvd_iff_one_le_factorization (hn l hlI)]
  have hfp : ∀ l ∈ s, (mr l).factorization p = (n l).factorization p := by
    intro l hl; exact fact_ordCompl_ne _ hpk
  -- split the keys
  set P0 := Pk.filter fun x => ¬ p ∣ x.2
  set P1 := Pk.filter fun x => p ∣ x.2
  have hsplit : Pk.card = P1.card + P0.card := (card_filter_add_card_filter_not _).symm
  have hP0 : P0.card ≤ G.card := by
    refine card_le_card_of_injOn (fun x => x.2 / p ^ x.2.factorization p) ?_ ?_
    · intro x hx
      obtain ⟨hxP, -⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hxP
      rw [hkey l hl]
      exact mem_coe.2 (hG l hl)
    · intro x hx y hy hxy
      obtain ⟨hxP, hxp⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨hyP, hyp⟩ := mem_filter.1 (mem_coe.1 hy)
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hxP
      obtain ⟨l', hl', rfl⟩ := mem_image.1 hyP
      rw [hkey l hl] at hxp hxy ⊢
      rw [hkey l' hl'] at hyp hxy ⊢
      simp only at hxp hyp hxy
      have h0 : (mr l).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hxp
      have h0' : (mr l').factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hyp
      have he : mr l = mr l' := eq_of_ordCompl hxy (by rw [h0, h0'])
      rw [hbase l (hmem l hl).1 (by rw [(hmem l hl).2.1]; simp) (fun h => hxp ((hdiv l hl).2 h)),
        hbase l' (hmem l' hl').1 (by rw [(hmem l' hl').2.1]; simp) (fun h => hyp ((hdiv l' hl').2 h)),
        he]
  have hP1 : P1.card ≤ mm * βc 0 * A.card := by
    rcases P1.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
    · rw [h, card_empty]; exact Nat.zero_le _
    have hb : βc 0 = 1 := by
      obtain ⟨hxP, hxp⟩ := mem_filter.1 hx0
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hxP
      rw [hkey l hl] at hxp
      have h0 : 0 ∈ cpart (fun _ => p) 1 n l := by
        unfold cpart; exact mem_filter.2 ⟨mem_range.2 (by omega), (hdiv l hl).1 hxp⟩
      have := (hmem l hl).2.2.2 0 h0
      have := hβc 0
      omega
    rw [hb, mul_one]
    calc P1.card ≤ (Tset ×ˢ A).card := by
          refine card_le_card_of_injOn (fun x => (x.1, x.2 / p ^ x.2.factorization p)) ?_ ?_
          · intro x hx
            obtain ⟨hxP, hxp⟩ := mem_filter.1 (mem_coe.1 hx)
            obtain ⟨l, hl, rfl⟩ := mem_image.1 hxP
            rw [hkey l hl] at hxp ⊢
            simp only at hxp
            have hpl := (hdiv l hl).1 hxp
            obtain ⟨u, hu, hud⟩ := hsat l (hmem l hl).1 (hmem l hl).2.1 hpl
            refine mem_coe.2 (mem_product.2 ⟨htags l (hmem l hl).1
              (by rw [(hmem l hl).2.1]; simp) hpl, mem_filter.2 ⟨hG l hl, ?_⟩⟩)
            refine ⟨u, hu, ?_⟩
            have hup : u ≠ p := fun he => hQp (he ▸ hu)
            have huk : u ≠ q k := fun he => hQk (he ▸ hu)
            apply ((hQ u hu).dvd_iff_one_le_factorization
              (Nat.ordCompl_pos _ (hmem_ne l hl)).ne').2
            rw [Nat.factorization_ordCompl, Finsupp.erase_ne hup]
            change 1 ≤ (n l / q k ^ (n l).factorization (q k)).factorization u
            rw [fact_ordCompl_ne _ huk]
            exact ((hQ u hu).dvd_iff_one_le_factorization (hn l (hmem l hl).1)).1 hud
          · intro x hx y hy hxy
            obtain ⟨hxP, hxp⟩ := mem_filter.1 (mem_coe.1 hx)
            obtain ⟨hyP, hyp⟩ := mem_filter.1 (mem_coe.1 hy)
            obtain ⟨l, hl, rfl⟩ := mem_image.1 hxP
            obtain ⟨l', hl', rfl⟩ := mem_image.1 hyP
            rw [hkey l hl] at hxp hxy ⊢
            rw [hkey l' hl'] at hyp hxy ⊢
            simp only [Prod.mk.injEq] at hxp hyp hxy
            have h1 : (mr l).factorization p = 1 := by
              have := hcore1 l (hmem l hl).1
              rw [← hfp l hl] at this
              have := (hp.dvd_iff_one_le_factorization (hmem_ne l hl)).1 hxp
              omega
            have h1' : (mr l').factorization p = 1 := by
              have := hcore1 l' (hmem l' hl').1
              rw [← hfp l' hl'] at this
              have := (hp.dvd_iff_one_le_factorization (hmem_ne l' hl')).1 hyp
              omega
            rw [hxy.1, eq_of_ordCompl hxy.2 (by rw [h1, h1'])]
      _ = Tset.card * A.card := card_product _ _
      _ ≤ mm * A.card := Nat.mul_le_mul_right _ hT
  -- count the grid and the forbidden squarefree products
  have hO : ∀ u ∈ O, u.Prime := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
    exact hqP i (lt_trans (mem_range.1 hi) hk)
  have hAG : A ⊆ G := filter_subset _ _
  have hdA : ∀ u ∈ A, ∃ v ∈ Q, v ∣ u := fun u hu => (mem_filter.1 hu).2
  have hcount := GridSat.sat_count O Q hO hQ (Xq q k β) A hAG hdA
  have hJ : ((O \ Q).filter fun u => 1 ≤ Xq q k β u) =
      ((range k).filter fun i => q i ∉ Q ∧ 1 ≤ β i).image q := by
    ext u
    constructor
    · intro hu
      obtain ⟨hu, huX⟩ := mem_filter.1 hu
      obtain ⟨huO, huQ⟩ := mem_sdiff.1 hu
      obtain ⟨i, hi, rfl⟩ := mem_image.1 huO
      exact mem_image.2 ⟨i, mem_filter.2 ⟨hi, huQ, by
        rwa [Xq_eq hqinj hk.le β (mem_range.1 hi)] at huX⟩, rfl⟩
    · intro hu
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
      obtain ⟨hi', hiQ, hiX⟩ := mem_filter.1 hi
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨mem_image.2 ⟨i, hi', rfl⟩, hiQ⟩, by
        rw [Xq_eq hqinj hk.le β (mem_range.1 hi')]; exact hiX⟩
  have hprod : (∏ u ∈ O, (1 + Xq q k β u)) = ∏ i ∈ range k, (1 + β i) := by
    rw [prod_image fun i hi j hj h => hqinj i (by simp at hi; omega) j (by simp at hj; omega) h]
    exact prod_congr rfl fun i hi => by rw [Xq_eq hqinj hk.le β (mem_range.1 hi)]
  rw [hprod, hJ, card_image_of_injOn] at hcount
  · have hGle : G.card ≤ ∏ i ∈ range k, (1 + β i) := (card_ordGrid_le O (Xq q k β)).trans (le_of_eq hprod)
    have hGr : (G.card : ℝ) ≤ ∏ i ∈ range k, (1 + (β i : ℝ)) := by
      have h : ((G.card : ℕ) : ℝ) ≤ ((∏ i ∈ range k, (1 + β i) : ℕ) : ℝ) := by exact_mod_cast hGle
      push_cast at h
      exact h
    have hAr : (A.card : ℝ) ≤ ∏ i ∈ range k, (1 + (β i : ℝ)) -
        2 ^ ((range k).filter fun i => q i ∉ Q ∧ 1 ≤ β i).card := by
      have h : (↑(A.card + 2 ^ ((range k).filter fun i => q i ∉ Q ∧ 1 ≤ β i).card) : ℝ) ≤
          ((∏ i ∈ range k, (1 + β i) : ℕ) : ℝ) := by exact_mod_cast hcount
      push_cast at h
      linarith
    have hN : Pk.card ≤ G.card + mm * βc 0 * A.card := by
      rw [hsplit, add_comm]
      exact Nat.add_le_add hP0 hP1
    have hNr : (Pk.card : ℝ) ≤ G.card + (mm : ℝ) * βc 0 * A.card := by exact_mod_cast hN
    calc (Pk.card : ℝ) ≤ G.card + (mm : ℝ) * βc 0 * A.card := hNr
      _ ≤ (∏ i ∈ range k, (1 + (β i : ℝ))) + (mm : ℝ) * βc 0 *
          ((∏ i ∈ range k, (1 + (β i : ℝ))) -
            2 ^ ((range k).filter fun i => q i ∉ Q ∧ 1 ≤ β i).card) :=
        add_le_add hGr (mul_le_mul_of_nonneg_left hAr (by positivity))
      _ = _ := by ring
  · intro i hi j hj he
    exact hqinj i (lt_trans (mem_range.1 (mem_filter.1 (mem_coe.1 hi)).1) hk)
      j (lt_trans (mem_range.1 (mem_filter.1 (mem_coe.1 hj)).1) hk) he

end sat_count



/-- Normalized saturated stage bound in the exact form required by `SatInst.sat_criterion`. -/
theorem norm_sat_count {ι τ : Type*} [DecidableEq τ]
    (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (tag : ι → τ)
    (p : ℕ) (Rset : Finset ℕ) [Nonempty {x // x ∈ Rset}]
    (q e : ℕ → ℕ) [∀ k, NeZero (q k ^ e k)] (K : ℕ)
    (P t R : ℕ → ℕ) (mult : Finset ℕ → ℕ)
    (hp : p.Prime) (hn : ∀ l ∈ I, 1 < n l)
    (hsmall : ∀ l ∈ I, (n l).factorization p ≤ 1)
    (hprimes : ∀ l ∈ I, ∀ s ∈ (n l).primeFactors, s = p ∨ ∃ i < K, q i = s)
    (hqP : ∀ k < K, (q k).Prime)
    (hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k)
    (hqcs : ∀ k < K, q k ≠ p)
    (mm : ℕ) (hmm : mult {0} = mm) (t₀ : τ) (Tset : Finset τ)
    (hT : Tset.card ≤ mm)
    (hbase : ∀ l ∈ I, stg q K (n l) ≠ none → ¬ p ∣ n l → tag l = t₀)
    (htags : ∀ l ∈ I, stg q K (n l) ≠ none → p ∣ n l → tag l ∈ Tset)
    (hND : IsNDFam I n b)
    (hsat : Rset.card ≤ ((pairOn I n b p Rset).image (pairOut n p)).card)
    (h : GridHyp (RcT Rset) (Yq q e) 1 K (nI I n b p Rset)
      (cls (RcT Rset) (fun _ => p) (cresT Rset) 1 q e K (nN n p) (nB b))
      q e P t R (keyOf q K (nTag tag) (nN n p))
      (Acore (RcT Rset) (fun _ => p) (cresT Rset) (nN n p) (nB b))
      (cpart (fun _ => p) 1 (nN n p)) ((range 1).powerset.erase ∅) mult)
    (k : ℕ) (hk : k < K) (βc β : ℕ → ℕ) (hβc : ∀ c, βc c ≤ 1) :
    let Q := (pairOn I n b p Rset).image (pairOut n p)
    let inQ : ℕ → Bool := fun i => decide (q i ∈ Q)
    phi (P k) (t k) (((((nI I n b p Rset).filter fun l => stg q K (nN n p l) = some k).filter fun l =>
      (∀ i < k, (nN n p l).factorization (q i) ≤ β i) ∧
        ∀ c ∈ cpart (fun _ => p) 1 (nN n p) l, 1 ≤ βc c).image
            (keyOf q K (nTag tag) (nN n p))).card : ℝ) ≤
      phi (P k) (t k) ((1 + (mm : ℝ) * βc 0) * ∏ i ∈ range k, (1 + (β i : ℝ))) -
        (βc 0 : ℝ) * (if inQ k then 0 else
          GridSat.cmin (t k) mm (SatInst.nSucc inQ true k β) (SatInst.nSucc inQ false k β) /
            (2 * (P k : ℝ) - t k)) := by
  classical
  dsimp only
  set Q := (pairOn I n b p Rset).image (pairOut n p) with hQdef
  let inQ : ℕ → Bool := fun i => decide (q i ∈ Q)
  have hβ0 : βc 0 = 0 ∨ βc 0 = 1 := by have := hβc 0; omega
  have hI : (βc 0 : ℝ) = 0 ∨ (βc 0 : ℝ) = 1 := by rcases hβ0 with h | h <;> simp [h]
  have hQ : ∀ u ∈ Q, u.Prime := by
    intro u hu
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hu
    exact (pair_form I n b p Rset hp l hl).1
  have hQp : p ∉ Q := by
    intro hu
    obtain ⟨l, hl, he⟩ := mem_image.1 hu
    obtain ⟨_, ⟨s, a, hs, hne, ha, hn⟩, _⟩ := mem_filter.1 hl
    exact hne ((pairOut_eq n p hp.pos l s a hs ha hn).symm.trans he)
  have hparts : (range 1).powerset.erase ∅ = ({{0}} : Finset (Finset ℕ)) := by decide
  have hcount :
      (((((nI I n b p Rset).filter fun l => stg q K (nN n p l) = some k).filter fun l =>
        (∀ i < k, (nN n p l).factorization (q i) ≤ β i) ∧
          ∀ c ∈ cpart (fun _ => p) 1 (nN n p) l, 1 ≤ βc c).image
            (keyOf q K (nTag tag) (nN n p))).card : ℝ) ≤
      (1 + (mm : ℝ) * βc 0) * ∏ i ∈ range k, (1 + (β i : ℝ)) -
        (βc 0 : ℝ) * (if inQ k then 0 else (mm : ℝ) * 2 ^ SatInst.nSucc inQ false k β) := by
    by_cases hkQ : q k ∈ Q
    · have hc := h.count k hk βc β hβc
      rw [hparts] at hc
      simpa [inQ, hkQ, Hr, hmm, cls] using hc
    · obtain ⟨hb, ht⟩ := norm_stage_tags I n b tag p Rset q K hp hqP hqcs t₀ Tset hbase htags
      have hc := count_sat_absent p q K (nN n p) (nTag tag) (nI I n b p Rset)
        hp hqP hqinj hqcs
        (fun l hl => by have := norm_moduli_gt I n b p Rset hp hn l hl; omega)
        (norm_core_exp I n b p Rset hp hsmall) (norm_prime_factors I n b p Rset q K hp hprimes)
        mm (Sum.inl t₀) hb (Tset.map ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩)
        (by simpa using hT) ht hk βc β hβc Q hQ hQp hkQ (by
          intro l hl hs hd
          obtain ⟨s, hS, hsd⟩ := norm_sat_forces I n b p Rset hp hND hsat q K
            hqP hqcs l hl (by rw [hs]; simp) hd
          exact ⟨s, hS, hsd.trans (Nat.div_dvd_of_dvd hd)⟩)
      have hsucc : SatInst.nSucc inQ false k β =
          ((range k).filter fun i => q i ∉ Q ∧ 1 ≤ β i).card := by
        unfold SatInst.nSucc
        simp only [inQ, decide_eq_false_iff_not]
        rw [← sum_filter]
        simp
      simp only [inQ, decide_eq_false hkQ, Bool.false_eq_true, if_false]
      rw [hsucc]
      convert hc using 1 <;> ring
  have hh := SatInst.phi_count_sat (P k) (t k) (h.d_pos k) mm inQ k β
    (βc 0) (1 + (mm : ℝ) * βc 0) _ hI
    (fun hi => by rw [hi, mul_one]) (by positivity) hcount
  exact hh



/-- Saturated criterion for one centre, in the aligned expectation form (full row cost
minus the binary deduction). The next bridge evaluates this finite sum against the
kernel certificates. -/
theorem satCriterion_one
    {ι κ : Type*} [DecidableEq κ]
    {Rc : ℕ → Type} [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)] [∀ i, Nonempty (Rc i)]
    {Y : ℕ → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]
    {K : ℕ} {I : Finset ι} {cl : ι → Slice.SClass (Space Unit Rc 1) Y}
    {q e P t R : ℕ → ℕ} {key : ι → κ} {Ac : ι → (i : ℕ) → Finset (Rc i)}
    {cp : ι → Finset ℕ} {parts : Finset (Finset ℕ)} {mult : Finset ℕ → ℕ}
    (h : GridHyp Rc Y 1 K I cl q e P t R key Ac cp parts mult)
    (he : ∀ i, 1 ≤ e i) (m : ℕ) (Q : ℕ → Bool)
    (hcnt : ∀ k < K, ∀ βc β : ℕ → ℕ, (∀ c, βc c ≤ 1) →
        phi (P k) (t k) ((((I.filter fun l => (cl l).stage = some k).filter fun l =>
          (∀ i < k, (cl l).d i ≤ β i) ∧ ∀ c ∈ cp l, 1 ≤ βc c).image key).card : ℝ) ≤
        phi (P k) (t k) ((1 + (m : ℝ) * βc 0) * ∏ i ∈ range k, (1 + (β i : ℝ))) -
          (βc 0 : ℝ) * (if Q k then 0 else
            GridSat.cmin (t k) m (SatInst.nSucc Q true k β) (SatInst.nSucc Q false k β) /
              (2 * (P k : ℝ) - t k))) :
    1 ≤ coreMass (mCore Rc 1) I cl + ∑ k ∈ range K,
      Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) 1
        (fun U => Ex (lawY q P t R) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y) k
          (fun v => phi (P k) (t k) ((1 + (m : ℝ) * U 0) * (∏ i ∈ range k, v i))) (fun _ => 1) -
          SatInst.pexp (fun i j => U 0 * (if Q k then 0 else
            GridSat.cmin (t k) m i j / (2 * (P k : ℝ) - t k)))
            (SatInst.satList q (deltaS P t) Q k)) (fun _ => 0) := by
  refine SatInst.sat_criterion h he Q
    (fun k U x => phi (P k) (t k) ((1 + (m : ℝ) * U 0) * x))
    (fun k U i j => U 0 * (if Q k then 0 else
      GridSat.cmin (t k) m i j / (2 * (P k : ℝ) - t k))) ?_ ?_ ?_ hcnt
  · intro k hk U V heq
    simp only [heq 0 (by decide)]
  · intro k hk U V heq
    simp only [heq 0 (by decide)]
  · intro k hk U hU a ha hi
    have hU0 := hU 0
    have hpos : 0 ≤ (1 + (m : ℝ) * U 0) * a := by positivity
    simpa only [mul_assoc] using chordMono_phi_mul (P k) (t k)
      ((1 + (m : ℝ) * U 0) * a) (h.d_pos k) hpos 1 hi


end InstOne
end NDCS
