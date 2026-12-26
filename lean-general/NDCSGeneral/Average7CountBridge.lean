/- Relate actual indexed aligned cylinder sums to counts by finite ordinary
   support and distinguished-centre membership. -/
import NDCSGeneral.Average7Distortion
import NDCSGeneral.Average7Structure

namespace NDCSGeneral
open NDCS Finset

variable {ι : Type*}
noncomputable def ordinarySupport (need : ι → ℕ → Bool) (k : ℕ) (l : ι) : Finset ℕ :=
  (range k).filter (fun i => need l (i+1) = true)

noncomputable def successfulOrdinary (k : ℕ) (v : ℕ → ℝ) : Finset ℕ :=
  (range k).filter (fun i => 1 ≤ v (i+1))

theorem successfulOrdinary_card (k : ℕ) (v : ℕ → ℝ) :
    (successfulOrdinary k v).card = successCount k (shiftVec v) := rfl

noncomputable def supportMultiplicity (s : Finset ι) (need : ι → ℕ → Bool)
    (k : ℕ) (core : Bool) (S : Finset ℕ) : ℕ :=
  (s.filter (fun l => need l 0 = core ∧ ordinarySupport need k l = S)).card

/-- The required-coordinate condition for an aligned indicator is the
    support inclusion among successful ordinary primes, plus the optional
    requirement that the distinguished centre succeeds. -/
theorem alignInd_split_core (need : ι → ℕ → Bool) (l : ι) (k : ℕ) (v : ℕ → ℝ)
    (hv : BinaryVec v) :
    alignInd (binaryDepth need) l (k+1) v =
      if ordinarySupport need k l ⊆ successfulOrdinary k v ∧
         (need l 0 = true → 1 ≤ v 0) then 1 else 0 := by
  classical
  rw [alignInd_binary need l v hv]
  have he : (∀ i < k+1, need l i = true → v i=1) ↔
      ordinarySupport need k l ⊆ successfulOrdinary k v ∧
         (need l 0 = true → 1 ≤ v 0) := by
    constructor
    · intro h
      refine ⟨?_,fun hn => by rw [h 0 (by omega) hn]⟩
      intro i hi
      obtain ⟨hiK,hiN⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hiK,by rw [h (i+1) (by have := mem_range.mp hiK; omega) hiN]⟩
    · rintro ⟨hs,hc⟩ i hi hn
      cases i with
      | zero =>
        have hh := hc hn
        rcases hv 0 with h | h
        · rw [h] at hh
          norm_num at hh
        · exact h
      | succ i =>
        have hmem : i ∈ ordinarySupport need k l := mem_filter.mpr
          ⟨mem_range.mpr (by omega),hn⟩
        have hh := (mem_filter.mp (hs hmem)).2
        rcases hv (i+1) with h | h
        · rw [h] at hh
          norm_num at hh
        · exact h
  simp only [he]

/-- Summing the active indices is bounded by summing multiplicities over
    all eligible ordinary supports, with the centre-required groups
    admitted only when the centre succeeds. -/
theorem aligned_count_le_multiplicities (s : Finset ι) (need : ι → ℕ → Bool)
    (k : ℕ) (v : ℕ → ℝ) (hv : BinaryVec v) :
    ∑ l ∈ s, alignInd (binaryDepth need) l (k+1) v ≤
      ((∑ S ∈ (successfulOrdinary k v).powerset, supportMultiplicity s need k false S) : ℕ) +
      (if 1 ≤ v 0 then ((∑ S ∈ (successfulOrdinary k v).powerset, supportMultiplicity s need k true S):ℕ) else 0) := by
  classical
  let T := (successfulOrdinary k v).powerset
  let grp (b : Bool) (S : Finset ℕ) := s.filter (fun l => need l 0 = b ∧ ordinarySupport need k l = S)
  let act := s.filter (fun l => ordinarySupport need k l ⊆ successfulOrdinary k v ∧
      (need l 0 = true → 1 ≤ v 0))
  have he : (∑ l ∈ s, alignInd (binaryDepth need) l (k+1) v) = (act.card:ℝ) := by
    simp_rw [alignInd_split_core need _ k v hv]
    rw [← sum_filter]
    simp [act]
  rw [he]
  by_cases hc : 1 ≤ v 0
  · have hsub : act ⊆ T.biUnion (grp false) ∪ T.biUnion (grp true) := by
      intro l hl
      obtain ⟨hls,hord,_⟩ := mem_filter.mp hl
      have hT : ordinarySupport need k l ∈ T := mem_powerset.mpr hord
      cases hn : need l 0
      · exact mem_union_left _ (mem_biUnion.mpr ⟨_,hT,mem_filter.mpr ⟨hls,hn,rfl⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hT,mem_filter.mpr ⟨hls,hn,rfl⟩⟩)
    have hcard := (card_le_card hsub).trans (card_union_le _ _)
    have h1 : (T.biUnion (grp false)).card ≤ ∑ S ∈ T, (grp false S).card := card_biUnion_le
    have h2 : (T.biUnion (grp true)).card ≤ ∑ S ∈ T, (grp true S).card := card_biUnion_le
    rw [if_pos hc,← Nat.cast_add]
    exact_mod_cast (hcard.trans (add_le_add h1 h2))
  · have hsub : act ⊆ T.biUnion (grp false) := by
      intro l hl
      obtain ⟨hls,hord,hcore⟩ := mem_filter.mp hl
      have hT : ordinarySupport need k l ∈ T := mem_powerset.mpr hord
      have hf : need l 0 = false := by cases h : need l 0 <;> simp_all
      exact mem_biUnion.mpr ⟨_,hT,mem_filter.mpr ⟨hls,hf,rfl⟩⟩
    simp only [if_neg hc,Nat.cast_zero,add_zero]
    exact_mod_cast ((card_le_card hsub).trans (card_biUnion_le : (T.biUnion (grp false)).card ≤ ∑ S ∈ T, (grp false S).card))

/-- Translate the actual support multiplicity bounds into the paired
    aligned envelopes required by the average7 distortion assembly. -/
theorem average7_count_envelopes (s : Bool → ℕ → Finset ι)
    (need : Bool → ℕ → ι → ℕ → Bool) (k : ℕ)
    (hb : ∀ side S, S ⊆ range k → supportMultiplicity (s side k) (need side k) k false S ≤ 1)
    (hc : ∀ side S, S ⊆ range k → supportMultiplicity (s side k) (need side k) k true S ≤ 4)
    (hpair : ∀ S, S ⊆ range k → supportMultiplicity (s false k) (need false k) k true S+
      supportMultiplicity (s true k) (need true k) k true S ≤ 6) :
    ∀ v, BinaryVec v →
      sliceAligned s need false k v ≤ coreEnvelope 5 k v ∧
      sliceAligned s need true k v ≤ coreEnvelope 5 k v ∧
      sliceAligned s need false k v+sliceAligned s need true k v ≤ coreEnvelope 3 k v+coreEnvelope 5 k v := by
  classical
  intro v hv
  let T := successfulOrdinary k v
  have hT : T ⊆ range k := filter_subset _ _
  have h := average7_aligned_counts T (decide (1 ≤ v 0))
    (supportMultiplicity (s false k) (need false k) k false)
    (supportMultiplicity (s true k) (need true k) k false)
    (supportMultiplicity (s false k) (need false k) k true)
    (supportMultiplicity (s true k) (need true k) k true)
    (fun S h => hb false S ((mem_powerset.mp h).trans hT))
    (fun S h => hb true S ((mem_powerset.mp h).trans hT))
    (fun S h => hc false S ((mem_powerset.mp h).trans hT))
    (fun S h => hc true S ((mem_powerset.mp h).trans hT))
    (fun S h => hpair S ((mem_powerset.mp h).trans hT))
  dsimp only at h
  have h1 := aligned_count_le_multiplicities (s false k) (need false k) k v hv
  have h2 := aligned_count_le_multiplicities (s true k) (need true k) k v hv
  unfold sliceAligned coreEnvelope
  rw [← successfulOrdinary_card]
  by_cases hv0 : 1 ≤ v 0
  · simp [hv0,T] at h h1 h2 ⊢
    constructor
    · exact h1.trans (by exact_mod_cast h.1)
    · constructor
      · exact h2.trans (by exact_mod_cast h.2.1)
      · exact (add_le_add h1 h2).trans (by exact_mod_cast h.2.2)
  · simp [hv0,T] at h h1 h2 ⊢
    constructor
    · exact h1.trans (by exact_mod_cast h.1)
    · constructor
      · exact h2.trans (by exact_mod_cast h.2.1)
      · exact (add_le_add h1 h2).trans (by exact_mod_cast h.2.2)

end NDCSGeneral
