/- A concrete finite digit-pattern model, connecting source words to the
   exact hit sets and uncovered predicate of the distortion construction. -/
import NDCSGeneral.Average7CountBridge

namespace NDCSGeneral
open NDCS Finset

section patterns
variable {ι : Type*} {Y : ℕ → Type} [∀ k, Fintype (Y k)]
  [∀ k, DecidableEq (Y k)]

/-- Digit restriction of a word: a fixed digit when needed, otherwise
    the full coordinate alphabet. -/
def patternDigits (need : ι → ℕ → Bool) (digit : ι → (i : ℕ) → Y i)
    (l : ι) (i : ℕ) : Finset (Y i) :=
  if need l i then {digit l i} else univ

/-- Match indicator of the word on an exposed prefix. -/
def patternMatch (need : ι → ℕ → Bool) (digit : ι → (i : ℕ) → Y i)
    (l : ι) (k : ℕ) (x : Space PUnit Y k) : ℝ :=
  cyl (fun _ => 1) (patternDigits need digit l) k x

theorem patternMatch_bool (need : ι → ℕ → Bool) (digit : ι → (i : ℕ) → Y i) (l : ι) :
    ∀ k x, patternMatch need digit l k x = 0 ∨ patternMatch need digit l k x = 1
  | 0,_ => Or.inr rfl
  | k+1,x => by
    unfold patternMatch
    simp only [cyl]
    rcases patternMatch_bool need digit l k x.1 with h | h <;>
      change cyl (fun _ : PUnit => 1) (patternDigits need digit l) k x.1 = _ at h <;>
      rw [h] <;> split_ifs <;> simp

theorem patternMatch_succ_of_one (need : ι → ℕ → Bool) (digit : ι → (i : ℕ) → Y i)
    (l : ι) (k : ℕ) (x : Space PUnit Y k) (y : Y k)
    (h : patternMatch need digit l (k+1) (x,y)=1) :
    patternMatch need digit l k x=1 ∧ y ∈ patternDigits need digit l k := by
  change patternMatch need digit l k x * (if y ∈ patternDigits need digit l k then 1 else 0)=1 at h
  split_ifs at h with hy
  · exact ⟨by simpa using h,hy⟩
  · norm_num at h

theorem patternDigits_card (need : ι → ℕ → Bool) (digit : ι → (i : ℕ) → Y i)
    (l : ι) (i : ℕ) (h : need l i = true) : (patternDigits need digit l i).card ≤ 1 := by
  simp [patternDigits,h]

/-- Classes charged at a stage are those whose last required digit is at
    that stage. Their earlier digits are checked by patternMatch. -/
def atStage (s : Finset ι) (last : ι → ℕ) (k : ℕ) : Finset ι :=
  s.filter (fun l => last l = k)

noncomputable def activeAt (s : Finset ι) (last : ι → ℕ)
    (need : ι → ℕ → Bool) (digit : ι → (i : ℕ) → Y i)
    (k : ℕ) (x : Space PUnit Y k) : Finset ι :=
  (atStage s last k).filter (fun l => patternMatch need digit l k x = 1)

noncomputable def patternHit (s : Finset ι) (last : ι → ℕ)
    (need : ι → ℕ → Bool) (digit : ι → (i : ℕ) → Y i)
    (k : ℕ) (x : Space PUnit Y k) : Finset (Y k) :=
  (activeAt s last need digit k x).image (fun l => digit l k)

/-- No hit at the distinguished first coordinate, since singleton classes
    are deleted before the distortion procedure starts. -/
theorem patternHit_zero (s : Finset ι) (last : ι → ℕ)
    (need : ι → ℕ → Bool) (digit : ι → (i : ℕ) → Y i)
    (hlast : ∀ l ∈ s, 1 ≤ last l) (x : Space PUnit Y 0) :
    patternHit s last need digit 0 x = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨l,hl,_⟩ := mem_image.mp hy
  have h := mem_filter.mp (mem_filter.mp hl).1
  have hh := hlast l h.1
  omega

/-- Cardinality of hit digits is at most the count of matching words. -/
theorem patternHit_count (s : Finset ι) (last : ι → ℕ)
    (need : ι → ℕ → Bool) (digit : ι → (i : ℕ) → Y i)
    (k : ℕ) (x : Space PUnit Y k) :
    ((patternHit s last need digit k x).card:ℝ) ≤
      ∑ l ∈ atStage s last k, patternMatch need digit l k x := by
  classical
  have he : (∑ l ∈ atStage s last k, patternMatch need digit l k x) =
      ((activeAt s last need digit k x).card:ℝ) := by
    unfold activeAt
    calc
      ∑ l ∈ atStage s last k, patternMatch need digit l k x =
        ∑ _l ∈ (atStage s last k).filter (fun l => patternMatch need digit l k x=1), (1:ℝ) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro l _
        rcases patternMatch_bool need digit l k x with h | h <;> simp [h]
      _ = _ := by simp
  rw [he]
  exact_mod_cast card_image_le

/-- A full matching word with a valid last required coordinate makes the
    distortion uncovered predicate false, by induction on the exposed
    prefix length. -/
theorem matching_word_not_unc (s : Finset ι) (last : ι → ℕ)
    (need : ι → ℕ → Bool) (digit : ι → (i : ℕ) → Y i)
    (hlast : ∀ l ∈ s, need l (last l) = true) :
    ∀ K (x : Space PUnit Y K) (l : ι), l ∈ s → last l < K →
      patternMatch need digit l K x = 1 →
      ¬ Unc (fun _ : PUnit => True) (patternHit s last need digit) K x
  | 0,_,_,_,hl,_ => by omega
  | k+1,x,l,hl,hle,hm => by
    obtain ⟨hm',hd⟩ := patternMatch_succ_of_one need digit l k x.1 x.2 hm
    intro hu
    have hu' : Unc (fun _ : PUnit => True) (patternHit s last need digit) k x.1 ∧
        x.2 ∉ patternHit s last need digit k x.1 := hu
    by_cases hlast' : last l=k
    · have hn : need l k = true := hlast' ▸ hlast l hl
      have hdig : x.2 = digit l k := by simpa [patternDigits,hn] using hd
      apply hu'.2
      exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hlast'⟩,hm'⟩,hdig.symm⟩
    · exact matching_word_not_unc s last need digit hlast k x.1 l hl (by omega) hm' hu'.1

/-- A covering family of finite words has no uncovered point in the
    distortion construction. -/
theorem pattern_cover_unc (s : Finset ι) (last : ι → ℕ)
    (need : ι → ℕ → Bool) (digit : ι → (i : ℕ) → Y i)
    (K : ℕ) (hlast : ∀ l ∈ s, need l (last l) = true)
    (hK : ∀ l ∈ s, last l < K)
    (hcov : ∀ x : Space PUnit Y K, ∃ l ∈ s, patternMatch need digit l K x = 1) :
    ∀ x, ¬ Unc (fun _ : PUnit => True) (patternHit s last need digit) K x := by
  intro x
  obtain ⟨l,hl,hm⟩ := hcov x
  exact matching_word_not_unc s last need digit hlast K x l hl (hK l hl) hm

end patterns
end NDCSGeneral
