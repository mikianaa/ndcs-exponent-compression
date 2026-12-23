/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
The actual restricted family on the odd-side 35b slice.
-/
import NDCS.Inst35All
import NDCS.Grid35

namespace NDCS
namespace Inst35

open Finset Assembly

def proj35 (d : ℕ) : ℕ := red 5 (red 3 (half d))

noncomputable def tag35b (d : ℕ) : ℕ :=
  open Classical in
  if ¬ 3∣half d then 0 else if ¬5∣half d then 1 else if ¬2∣d then 2 else 3

theorem proj35_dvd (d : ℕ) : proj35 d ∣ d := (red_dvd 5 _).trans ((red_dvd 3 _).trans (half_dvd d))

theorem proj35_base {d : ℕ} (h3 : ¬3∣half d) (h5 : ¬5∣half d) : proj35 d=half d := by
  simp [proj35, red,h3,h5]

theorem proj35_L3 {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ}
    (hS : Slice35 D a b w u) {d : ℕ} (hd : d∈D.erase 2) (h : L3 b w d) :
    proj35 d=red35 d ∧ half d=3*red35 d := by
  obtain ⟨hs,hgt,h2,h3,h5⟩ := hS.shape hd (Or.inl h)
  have he : half d=3*red35 d := by
    rcases hs with he|he
    · exact he
    · exact False.elim (h.2.1 (he ▸ dvd_mul_of_dvd_left (by decide : 5∣15) _))
  have hred : red 3 (half d)=red35 d := by simp [red,he,Nat.mul_div_cancel_left]
  exact ⟨by unfold proj35; rw [hred]; simp [red,h5],he⟩

theorem proj35_L15 {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ}
    (hS : Slice35 D a b w u) {d : ℕ} (hd : d∈D.erase 2) (h : L15 b w u d) :
    proj35 d=red35 d ∧ half d=15*red35 d := by
  obtain ⟨hs,hgt,h2,h3,h5⟩ := hS.shape hd (Or.inr h)
  have he : half d=15*red35 d := by
    rcases hs with he|he
    · have h5' : 5∣half d := (by decide : 5∣15).trans h.1
      rw [he] at h5'
      have hh := Nat.prime_five.dvd_mul.mp h5'
      exact False.elim (hh.elim (by decide : ¬5∣3) h5)
    · exact he
  have hred : red 3 (half d)=5*red35 d := by
    rw [he,show 15*red35 d=3*(5*red35 d) by ring]
    simp [red,Nat.mul_div_cancel_left]
  exact ⟨by unfold proj35; rw [hred]; simp [red],he⟩

/-- Two successive fibre restrictions, using the residue w + 3t₀ = u mod 5.
Its survivors either use neither core prime or belong to one of the three extra lists. -/
theorem family35b {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ}
    (hS : Slice35 D a b w u) :
    ∃ I : Finset ℕ, ∃ c : ℕ→ℤ,
      I ⊆ D.erase 2 ∧ IsNDFam I proj35 c ∧ CoversFam I proj35 c ∧
      ∀ d∈I, (¬3∣half d ∧ ¬5∣half d) ∨ Extra35 b w u d := by
  classical
  obtain ⟨hND,hcov⟩ := parity_family D a hS.parity.counter.ndcs b hS.parity.parity
  have hp : ∀ d∈D.erase 2, 0<half d := fun d hd => by have := (half_pos_of hS.parity hd).2; omega
  obtain ⟨b',_,hb',hND',hcov',_⟩ := fibre_restriction (D.erase 2) half b hND hcov hp 3 Nat.prime_three w
  let J := (D.erase 2).filter (fun d=>¬3∣half d ∨ b d≡w [ZMOD 3])
  have hpos : ∀ d∈J, 0<red 3 (half d) := by
    intro d hd
    have hn := hp d (mem_filter.mp hd).1
    unfold red
    split_ifs with h
    · exact Nat.div_pos (Nat.le_of_dvd hn h) (by decide)
    · exact hn
  let t₀ : ℤ := 2*(u-w)
  obtain ⟨c,_,hc,hND'',hcov'',_⟩ := fibre_restriction J (fun d=>red 3 (half d)) b'
    hND' hcov' hpos 5 Nat.prime_five t₀
  let I := J.filter (fun d=>¬5∣red 3 (half d) ∨ b' d≡t₀ [ZMOD 5])
  refine ⟨I,c,(filter_subset _ _).trans (filter_subset _ _),hND'',hcov'',?_⟩
  intro d hd
  have hdJ : d∈J := (mem_filter.mp hd).1
  have hdD : d∈D.erase 2 := (mem_filter.mp hdJ).1
  let x := w + 3*(t₀+5*c d)
  have hx3 : x≡w [ZMOD 3] := by unfold Int.ModEq x; omega
  have hx5 : x≡u [ZMOD 5] := by unfold Int.ModEq x t₀; omega
  have hx : InClass (b d) (half d) x :=
    (hb' d hdJ _).mp ((hc d hd _).mp (by unfold InClass; exact Int.ModEq.refl _))
  have hw : 3∣half d → b d≡w [ZMOD 3] :=
    fun hh => (Int.ModEq.of_dvd (by exact_mod_cast hh) hx).symm.trans hx3
  have hu : 5∣half d → b d≡u [ZMOD 5] :=
    fun hh => (Int.ModEq.of_dvd (by exact_mod_cast hh) hx).symm.trans hx5
  by_cases h3 : 3∣half d
  · right
    by_cases h5 : 5∣half d
    · right
      have hc35 : Nat.Coprime 3 5 := by decide
      exact ⟨hc35.mul_dvd_of_dvd_of_dvd h3 h5,hw h3,hu h5⟩
    · exact Or.inl ⟨h3,h5,hw h3⟩
  · left
    refine ⟨h3,?_⟩
    intro h5
    obtain ⟨d₁,hd₁,h15,hu₁,_,_⟩ := hS.hu
    exact no_five_without_three hND hd₁ h15 d hdD h5 h3 x (hx5.trans hu₁.symm) hx

theorem family35b_shape {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ}
    (hS : Slice35 D a b w u) {d : ℕ} (hd : d∈D.erase 2)
    (hx : (¬3∣half d ∧ ¬5∣half d) ∨ Extra35 b w u d) :
    1<proj35 d ∧ ¬2∣proj35 d ∧ ¬3∣proj35 d ∧ ¬5∣proj35 d := by
  rcases hx with ⟨h3,h5⟩|hx
  · rw [proj35_base h3 h5]
    have hh := half_pos_of hS.parity hd
    exact ⟨hh.2,hh.1,h3,h5⟩
  · have hs := hS.shape hd hx
    rcases hx with h|h
    · rw [(proj35_L3 hS hd h).1]; exact hs.2
    · rw [(proj35_L15 hS hd h).1]; exact hs.2

theorem family35b_small_exp {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ}
    (hS : Slice35 D a b w u) {d : ℕ} (hd : d∈D.erase 2)
    (hx : (¬3∣half d ∧ ¬5∣half d) ∨ Extra35 b w u d) (s : ℕ) (hs : s.Prime) (hs17 : s<17) :
    (proj35 d).factorization s≤1 := by
  have hs6 : s∈sixPrimes := by interval_cases s <;> first | decide | norm_num at hs
  by_contra h
  have hn : proj35 d≠0 := (Nat.zero_lt_of_lt (family35b_shape hS hd hx).1).ne'
  have hdvd := (hs.pow_dvd_iff_le_factorization hn).mpr (show 2≤(proj35 d).factorization s by omega)
  exact hS.parity.counter.sq s hs6 d (mem_erase.mp hd).2 (hdvd.trans (proj35_dvd d))

theorem family35b_prime_ge {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ}
    (hS : Slice35 D a b w u) {d : ℕ} (hd : d∈D.erase 2)
    (hx : (¬3∣half d ∧ ¬5∣half d) ∨ Extra35 b w u d) (s : ℕ) (hs : s∈(proj35 d).primeFactors) :
    7≤s := by
  obtain ⟨hsP,hsd,_⟩ := Nat.mem_primeFactors.mp hs
  obtain ⟨_,h2,h3,h5⟩ := family35b_shape hS hd hx
  have h2' : s≠2 := fun h=>h2 (h ▸ hsd)
  have h3' : s≠3 := fun h=>h3 (h ▸ hsd)
  have h5' : s≠5 := fun h=>h5 (h ▸ hsd)
  have h4' : s≠4 := fun h=>by rw [h] at hsP; norm_num at hsP
  have h6' : s≠6 := fun h=>by rw [h] at hsP; norm_num at hsP
  have := hsP.two_le; omega

theorem family35b_tags {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ}
    (hS : Slice35 D a b w u) {d : ℕ} (hd : d∈D.erase 2)
    (hx : (¬3∣half d ∧ ¬5∣half d) ∨ Extra35 b w u d) :
    (tag35b d=0 ∧ half d=proj35 d ∧ ¬2∣d) ∨
      (tag35b d=1 ∧ half d=3*proj35 d ∧ ¬2∣d) ∨
      (tag35b d=2 ∧ half d=15*proj35 d ∧ ¬2∣d) ∨
      (tag35b d=3 ∧ half d=15*proj35 d ∧ 2∣d) := by
  classical
  rcases hx with ⟨h3,h5⟩|hx
  · exact Or.inl ⟨by simp [tag35b,h3],(proj35_base h3 h5).symm,
      fun h2=>h5 (hS.base.2.2.2 d hd h2)⟩
  · rcases hx with h|h
    · exact Or.inr (Or.inl ⟨by simp [tag35b,h.1,h.2.1],
        (by rw [(proj35_L3 hS hd h).1]; exact (proj35_L3 hS hd h).2),
        fun h2=>h.2.1 (hS.base.2.2.2 d hd h2)⟩)
    · have h3 : 3∣half d := (by decide : 3∣15).trans h.1
      have h5 : 5∣half d := (by decide : 5∣15).trans h.1
      have hform : half d=15*proj35 d := by rw [(proj35_L15 hS hd h).1]; exact (proj35_L15 hS hd h).2
      by_cases h2 : 2∣d
      · exact Or.inr (Or.inr (Or.inr ⟨by simp [tag35b,h3,h5,h2],hform,h2⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by simp [tag35b,h3,h5,h2],hform,h2⟩))

theorem same_half_parity {d e : ℕ} (h : half d=half e) (h2 : 2∣d ↔ 2∣e) : d=e := by
  unfold half at h
  by_cases hd : 2∣d
  · have he := h2.mp hd
    rw [if_pos hd,if_pos he] at h
    obtain ⟨k,rfl⟩ := hd; obtain ⟨j,rfl⟩ := he; omega
  · have he : ¬2∣e := fun he=>hd (h2.mpr he)
    simpa [hd,he] using h

theorem family35b_tag_inj {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ}
    (hS : Slice35 D a b w u) {I : Finset ℕ} (hI : I⊆D.erase 2)
    (hx : ∀ d∈I, (¬3∣half d ∧ ¬5∣half d) ∨ Extra35 b w u d) :
    ∀ d∈I, ∀ e∈I, tag35b d=tag35b e → proj35 d=proj35 e → d=e := by
  intro d hd e he ht hm
  rcases family35b_tags hS (hI hd) (hx d hd) with h|h|h|h <;>
    rcases family35b_tags hS (hI he) (hx e he) with h'|h'|h'|h' <;>
    try omega
  all_goals apply same_half_parity (by omega) (by simp [h.2.2,h'.2.2])

theorem family35b_tag_range {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ}
    (hS : Slice35 D a b w u) {d : ℕ} (hd : d∈D.erase 2)
    (hx : (¬3∣half d ∧ ¬5∣half d) ∨ Extra35 b w u d) :
    tag35b d∈range 4 := by
  rcases family35b_tags hS hd hx with h|h|h|h <;> rw [h.1] <;> decide

theorem family35b_centre {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ}
    (hS : Slice35 D a b w u) {I : Finset ℕ} (hI : I⊆D.erase 2)
    (hx : ∀ d∈I, (¬3∣half d ∧ ¬5∣half d) ∨ Extra35 b w u d)
    (p : ℕ) (h : Centre35 D b w u p) :
    ∀ d∈I, ¬p∣proj35 d → tag35b d=0 := by
  intro d hd hp
  rcases hx d hd with ⟨h3,h5⟩|hd'
  · simp [tag35b,h3]
  · exfalso
    apply hp
    have hdiv := h.2.2.1 d (hI hd) hd'
    rcases hd' with hl|hl
    · rwa [(proj35_L3 hS (hI hd) hl).1]
    · rwa [(proj35_L15 hS (hI hd) hl).1]

theorem family35b_copy {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ}
    (hS : Slice35 D a b w u) {I : Finset ℕ} (hI : I⊆D.erase 2)
    (hx : ∀ d∈I, (¬3∣half d ∧ ¬5∣half d) ∨ Extra35 b w u d) (p : ℕ) :
    (I.filter (fun d=>proj35 d=p)).card≤4 := by
  classical
  have h := card_le_card_of_injOn tag35b (t:=range 4) (s:=I.filter (fun d=>proj35 d=p))
    (fun d hd => family35b_tag_range hS (hI (mem_filter.mp hd).1) (hx d (mem_filter.mp hd).1))
    (fun d hd e he ht => family35b_tag_inj hS hI hx d (mem_filter.mp hd).1 e (mem_filter.mp he).1 ht
      ((mem_filter.mp hd).2.trans (mem_filter.mp he).2.symm))
  simpa using h


end Inst35
end NDCS


