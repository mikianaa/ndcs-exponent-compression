/- The complete average7 finite-pattern noncoverage case. The only
   remaining application step is converting the two arithmetic slices
   to these words and verifying their source-support multiplicities. -/
import NDCSGeneral.PatternBox
import NDCSGeneral.Average7Complete

namespace NDCSGeneral
open NDCS CertStep GridCert SquarefreeGrid Finset

variable {ι : Type*} {Y : ℕ → Type} [∀ k, Fintype (Y k)]
    [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]

/-- Two finite digit-pattern families of the average7 type cannot both
    cover. The explicit scalar numerical certificate is used, rather
    than passed as an assumption. -/
theorem average7_patterns_noncover
    (δ : ℕ → ℝ) (qs : List ℕ) (hi : ℕ) (hhi : 48611 ≤ hi)
    (hqs : qs.Pairwise (· < ·)) (hqmem : ∀ q ∈ qs, q ∈ primesBetween 48611 hi)
    (hδ : ∀ k, 0 ≤ δ k ∧ δ k ≤ 1/2) (hcard : ∀ k, 2 ≤ Fintype.card (Y k))
    (ha0 : atomBound (Y:=Y) δ 0=1/4)
    (s : Bool → Finset ι) (last : Bool → ι → ℕ)
    (need : Bool → ι → ℕ → Bool) (digit : Bool → ι → (i : ℕ) → Y i)
    (hlast : ∀ side l, l ∈ s side → 1 ≤ last side l ∧ need side l (last side l) = true) :
    let ss := Average7Prefix.stages ++ qs.map (fun q => (q,q))
    (∀ k < ss.length,
      (Fintype.card (Y (k+1)):ℝ)*δ (k+1) = (ss.getD k (0,2)).1/2 ∧
      atomBound (Y:=Y) δ (k+1) = 2/(ss.getD k (0,2)).2) →
    (∀ side l, l ∈ s side → last side l < ss.length+1) →
    (∀ k < ss.length, ∀ side S, S ⊆ range k →
      supportMultiplicity (atStage (s side) (last side) (k+1)) (need side) k false S ≤ 1) →
    (∀ k < ss.length, ∀ side S, S ⊆ range k →
      supportMultiplicity (atStage (s side) (last side) (k+1)) (need side) k true S ≤ 4) →
    (∀ k < ss.length, ∀ S, S ⊆ range k →
      supportMultiplicity (atStage (s false) (last false) (k+1)) (need false) k true S+
      supportMultiplicity (atStage (s true) (last true) (k+1)) (need true) k true S ≤ 6) →
    ¬ (∀ side (x : Space PUnit Y (ss.length+1)), ∃ l ∈ s side,
      patternMatch (need side) (digit side) l (ss.length+1) x=1) := by
  intro ss hparam hK hb hc hp hcov
  let C := fun side => patternHit (s side) (last side) (need side) (digit side)
  let S := fun side k => atStage (s side) (last side) (k+1)
  let A := fun side (_k : ℕ) => patternDigits (need side) (digit side)
  let N := fun side (_k : ℕ) => need side
  have hden : ∀ s ∈ ss, 2 ≤ s.2 := by
    intro st hst
    simp only [ss,List.mem_append,List.mem_map] at hst
    rcases hst with h | ⟨q,hq,rfl⟩
    · exact Average7Prefix.denominators _ h
    · exact ((mem_filter.mp (hqmem q hq)).2).two_le
  have hL : 48 ≤ ss.length+1 := by
    have hp : Average7Prefix.stages.length=4997 := by decide +kernel
    simp [ss,hp]; omega
  have hnum : exactRun average7Rows (ss.length+1) ss delta0/8 < 1 := by
    have h := average7_numerical (ss.length+1) hi hL hhi qs hqs hqmem
    change exactRun average7Rows (ss.length+1) ss delta0/8 < (983:ℝ)/1000 at h
    exact h.trans (by norm_num)
  refine average7_distortion_contradiction C δ ss hδ hcard ha0 hparam hden ?_ S A N ?_ ?_ ?_ hnum ?_
  · intro side x
    exact patternHit_zero _ _ _ _ (fun l hl => (hlast side l hl).1) x
  · intro side k l hl i h
    exact patternDigits_card (need side) (digit side) l i h
  · intro side k x
    exact patternHit_count (s side) (last side) (need side) (digit side) (k+1) x
  · intro k hk
    exact average7_count_envelopes S N k (hb k hk) (hc k hk) (hp k hk)
  · intro side x
    exact pattern_cover_unc (s side) (last side) (need side) (digit side)
      (ss.length+1) (fun l hl => (hlast side l hl).2) (hK side) (hcov side) x

end NDCSGeneral
