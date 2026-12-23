import NDCS.Inst35bFamily

namespace NDCS.Inst35
open Finset Assembly Slice
set_option maxHeartbeats 3000000
theorem family35b_base_survives {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ}
    (hS : Slice35 D a b w u) :
    ∃ I : Finset ℕ, ∃ c : ℕ→ℤ,
      I ⊆ D.erase 2 ∧ IsNDFam I proj35 c ∧ CoversFam I proj35 c ∧
      (∀ d∈I, (¬3∣half d ∧ ¬5∣half d) ∨ Extra35 b w u d) ∧
        (∀ d∈D.erase 2, ¬3∣half d → ¬5∣half d → d∈I) := by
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
  refine ⟨I,c,(filter_subset _ _).trans (filter_subset _ _),hND'',hcov'',?_,?_⟩
  rotate_left
  · intro d hd h3 h5
    exact mem_filter.2 ⟨mem_filter.2 ⟨hd,Or.inl h3⟩,Or.inl (by simpa [red,h3] using h5)⟩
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


end NDCS.Inst35

