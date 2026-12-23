/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Structural multiplicity of two different centres, Section 5.2.
-/
import NDCS.InstOneSlice
import NDCS.Inst35Grid

namespace NDCS
namespace InstTwo

open Finset Assembly CaseInst GridCase GridBridge InstOne

/-- For a two-centre routed slice, tags 1 and 3 contain the first prime,
and tags 2 and 3 contain the second. -/
theorem two_tag_div {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ} {p r : ℕ}
    (ctx : SliceCtx D a b v) (h : TwoCase D b v p r) :
    ∀ l ∈ slice D b v,
      (sliceTag D b v l = 1 ∨ sliceTag D b v l = 3 → p ∣ proj l) ∧
      (sliceTag D b v l = 2 ∨ sliceTag D b v l = 3 → r ∣ proj l) := by
  obtain ⟨h6,hp,hr,hne,hp7,hr5,⟨d₀,hd₀,hA,hs₀⟩,⟨d₁,hd₁,hB,hs₁⟩,hdiv,hBC,hC⟩ := h
  have hAc := ctx.A_centred hd₀ hA hs₀
  intro l hl
  rcases sliceTag_cases D b v l hl with ⟨ht,hb⟩ | ⟨ht,ha⟩ | ⟨ht,hb⟩ | ⟨ht,hc⟩
  · rw [ht]; simp
  · rw [ht]
    constructor
    · intro _; exact hAc l hl ha
    · norm_num
  · rw [ht]
    constructor
    · norm_num
    · intro _; exact hBC l hl (Or.inl hb)
  · rw [ht]
    exact ⟨fun _ => hC l hl hc, fun _ => hBC l hl (Or.inr hc)⟩

theorem two_copy_bounds {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ} {p r : ℕ}
    (ctx : SliceCtx D a b v) (h : TwoCase D b v p r) :
    ((slice D b v).filter (fun l => proj l = p)).card ≤ 2 ∧
      ((slice D b v).filter (fun l => proj l = r)).card ≤ 2 := by
  have hp := h.2.1
  have hr := h.2.2.1
  have hne := h.2.2.2.1
  have ht := two_tag_div ctx h
  constructor
  · have hc := slice_copy_card_restricted ctx p {0,1} (by
      intro l hl hn
      rcases sliceTag_cases D b v l hl with ⟨he,_⟩ | ⟨he,_⟩ | ⟨he,_⟩ | ⟨he,_⟩
      · rw [he]; decide
      · rw [he]; decide
      · have hd := (ht l hl).2 (Or.inl he)
        rw [hn] at hd
        exact (hne ((Nat.prime_dvd_prime_iff_eq hr hp).1 hd).symm).elim
      · have hd := (ht l hl).2 (Or.inr he)
        rw [hn] at hd
        exact (hne ((Nat.prime_dvd_prime_iff_eq hr hp).1 hd).symm).elim)
    exact hc.trans (by decide)
  · have hc := slice_copy_card_restricted ctx r {0,2} (by
      intro l hl hn
      rcases sliceTag_cases D b v l hl with ⟨he,_⟩ | ⟨he,_⟩ | ⟨he,_⟩ | ⟨he,_⟩
      · rw [he]; decide
      · have hd := (ht l hl).1 (Or.inl he)
        rw [hn] at hd
        exact (hne ((Nat.prime_dvd_prime_iff_eq hp hr).1 hd)).elim
      · rw [he]; decide
      · have hd := (ht l hl).1 (Or.inr he)
        rw [hn] at hd
        exact (hne ((Nat.prime_dvd_prime_iff_eq hp hr).1 hd)).elim)
    exact hc.trans (by decide)

/-- Generic two-coordinate core prime map. -/
def pcTwo (p r : ℕ) (i : ℕ) : ℕ := if i=0 then p else r

theorem cSTwo_eq (p r m : ℕ) : cS (pcTwo p r) 2 m =
    (if p ∣ m then {0} else ∅) ∪ (if r ∣ m then {1} else ∅) := by
  ext i
  simp only [cS, mem_filter, mem_range, mem_union]
  constructor
  · rintro ⟨hi,hd⟩
    interval_cases i
    · left; have hp : p ∣ m := hd; simp [hp]
    · right; have hr : r ∣ m := hd; simp [hr]
  · rintro (h | h)
    · split_ifs at h with hp
      · simp only [mem_singleton] at h; subst i; exact ⟨by decide, by simpa [pcTwo] using hp⟩
      · simp at h
    · split_ifs at h with hr
      · simp only [mem_singleton] at h; subst i; exact ⟨by decide, by simpa [pcTwo] using hr⟩
      · simp at h

theorem dvd_ordCompl_ne {n s q : ℕ} (hn : n ≠ 0) (hs : s.Prime) (hne : s ≠ q)
    (hd : s ∣ n) : s ∣ n / q ^ n.factorization q := by
  rw [hs.dvd_iff_one_le_factorization (Nat.ordCompl_pos _ hn).ne',
    fact_ordCompl_ne (q := fun _ => q) (k := 0) n hne]
  exact (hs.dvd_iff_one_le_factorization hn).1 hd

theorem hmultTwo {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ} {p r : ℕ}
    (ctx : SliceCtx D a b v) (h : TwoCase D b v p r)
    (q : ℕ → ℕ) (K : ℕ) (hq : ∀ k < K, q k ≠ p ∧ q k ≠ r) :
    ∀ k < K, ∀ m : ℕ,
      ((((slice D b v).filter fun l => stg q K (proj l) = some k ∧
        proj l / q k ^ (proj l).factorization (q k) = m).image (sliceTag D b v))).card ≤
        if cS (pcTwo p r) 2 m = ∅ then 1 else multOf 2 [2,2,4] (cS (pcTwo p r) 2 m) := by
  classical
  intro k hk m
  have hp := h.2.1
  have hr := h.2.2.1
  have htag := two_tag_div ctx h
  set F := (((slice D b v).filter fun l => stg q K (proj l) = some k ∧
    proj l / q k ^ (proj l).factorization (q k) = m).image (sliceTag D b v))
  have hF : ∀ s ∈ F, s ∈ range 4 ∧
    (s=1 ∨ s=3 → p ∣ m) ∧ (s=2 ∨ s=3 → r ∣ m) := by
    intro s hs
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hs
    obtain ⟨hlI,_,hm⟩ := mem_filter.mp hl
    have hn : proj l ≠ 0 := by have := ctx.one_lt l hlI; omega
    exact ⟨sliceTag_four D b v l hlI, fun ht => hm ▸ dvd_ordCompl_ne hn hp (hq k hk).1.symm ((htag l hlI).1 ht),
      fun ht => hm ▸ dvd_ordCompl_ne hn hr (hq k hk).2.symm ((htag l hlI).2 ht)⟩
  rw [cSTwo_eq]
  by_cases hp' : p ∣ m <;> by_cases hr' : r ∣ m
  · rw [if_pos hp', if_pos hr']
    exact (card_le_card (show F ⊆ range 4 from fun s hs => (hF s hs).1)).trans (by decide)
  · rw [if_pos hp', if_neg hr']
    have hsub : F ⊆ {0,1} := by
      intro s hs
      obtain ⟨hh,_,hr''⟩ := hF s hs
      have hlt := mem_range.mp hh
      have h2 : s ≠ 2 := fun he => hr' (hr'' (Or.inl he))
      have h3 : s ≠ 3 := fun he => hr' (hr'' (Or.inr he))
      simp only [mem_insert, mem_singleton]; omega
    exact (card_le_card hsub).trans (by decide)
  · rw [if_neg hp', if_pos hr']
    have hsub : F ⊆ {0,2} := by
      intro s hs
      obtain ⟨hh,hp'',_⟩ := hF s hs
      have hlt := mem_range.mp hh
      have h1 : s ≠ 1 := fun he => hp' (hp'' (Or.inl he))
      have h3 : s ≠ 3 := fun he => hp' (hp'' (Or.inr he))
      simp only [mem_insert, mem_singleton]; omega
    exact (card_le_card hsub).trans (by decide)
  · rw [if_neg hp', if_neg hr']
    have hsub : F ⊆ {0} := by
      intro s hs
      obtain ⟨hh,hp'',hr''⟩ := hF s hs
      have hlt := mem_range.mp hh
      have h1 : s ≠ 1 := fun he => hp' (hp'' (Or.inl he))
      have h2 : s ≠ 2 := fun he => hr' (hr'' (Or.inl he))
      have h3 : s ≠ 3 := fun he => hp' (hp'' (Or.inr he))
      simp only [mem_singleton]; omega
    exact (card_le_card hsub).trans (by decide)

end InstTwo
end NDCS


