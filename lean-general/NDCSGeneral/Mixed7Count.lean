import NDCSGeneral.StarAlignedCount
import NDCSGeneral.ChordTruncation
namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid
open NDCS.ListProg
set_option maxHeartbeats 0

/-- The aligned count of distinct keys in a Boolean cube missing one named key. -/
theorem aligned_missing_key_le {ι : Type*} (I : Finset ι) (need : ι→ℕ→Bool)
    (k : ℕ) (v : ℕ→ℝ) (hv : BinaryVec v)
    (hinj : Set.InjOn (previousKey need k) I) (R : Finset ℕ)
    (hR : R⊆successes k v) (hmiss : ∀ l∈I,previousKey need k l≠R) :
    (∑ l∈I,alignInd (binaryDepth need) l k v)+1≤(2:ℝ)^(successes k v).card := by
  classical
  let T := I.filter (fun l=>previousKey need k l⊆successes k v)
  have he : T.card=(T.image (previousKey need k)).card :=
    (card_image_of_injOn (hinj.mono (filter_subset _ _))).symm
  have hsub : insert R (T.image (previousKey need k))⊆(successes k v).powerset := by
    intro S hS
    rcases mem_insert.mp hS with rfl|hS
    · exact mem_powerset.mpr hR
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp hS
      exact mem_powerset.mpr (mem_filter.mp hl).2
  have hn : R∉T.image (previousKey need k) := by
    intro h
    obtain ⟨l,hl,heq⟩ := mem_image.mp h
    exact hmiss l (mem_filter.mp hl).1 heq
  have hc := card_le_card hsub
  rw [card_insert_of_notMem hn,←he,card_powerset] at hc
  rw [aligned_keys_count I need k v hv hinj]
  exact_mod_cast hc

/-- A star without its singleton has no empty key at the centre; when the
    bare pair is forbidden it also loses the key containing only the centre. -/
theorem aligned_star_missing_le {ι : Type*} (B E : Finset ι) (need : ι→ℕ→Bool)
    (p k : ℕ) (v : ℕ→ℝ) (hv : BinaryVec v)
    (hB : Set.InjOn (previousKey need k) B)
    (hE : Set.InjOn (previousKey need k) E)
    (hstar : ∀ l∈E,p∈insert k (previousKey need k l))
    (hno : ∀ l∈E,k=p→previousKey need k l≠∅)
    (bare : Bool) (hbare : bare=false→∀ l∈E,previousKey need k l≠{p}) :
    (∑ l∈B,alignInd (binaryDepth need) l k v)+3*(∑ l∈E,alignInd (binaryDepth need) l k v)≤
      markedCount p k (roleSuccess (markedRole p) .centre k v) (roleSuccess (markedRole p) .ord k v)-
      (if k=p then 3 else if p∈successes k v ∧ bare=false then 3 else 0) := by
  classical
  by_cases hpk : p=k
  · subst p
    have hn : k∉successes k v := by simp [successes]
    have he := aligned_missing_key_le E need k v hv hE ∅ (empty_subset _) (fun l hl=>hno l hl rfl)
    have hb := aligned_base_le B need k v hv hB
    rw [roleSuccess_marked_centre,roleSuccess_marked_ord]
    simp [markedCount,hn,erase_eq_of_notMem hn]
    linarith
  · by_cases hm : p∈successes k v ∧ bare=false
    · obtain ⟨hp,hfalse⟩ := hm
      have hcard : (successes k v).card=((successes k v).erase p).card+1 := by
        rw [card_erase_of_mem hp]; have := card_pos.mpr ⟨p,hp⟩; omega
      let S := successes k v
      let T := E.filter fun l=>previousKey need k l⊆S
      have hmem (l : ι) (hl : l∈T) : p∈previousKey need k l :=
        (mem_insert.mp (hstar l (mem_filter.mp hl).1)).resolve_left hpk
      have hi : Set.InjOn (fun l=>(previousKey need k l).erase p) T := by
        intro l hl m hm hh
        change (previousKey need k l).erase p=(previousKey need k m).erase p at hh
        apply hE (mem_filter.mp hl).1 (mem_filter.mp hm).1
        rw [← insert_erase (hmem l hl), ← insert_erase (hmem m hm), hh]
      have hsub : insert ∅ (T.image fun l=>(previousKey need k l).erase p)⊆(S.erase p).powerset := by
        intro R hR
        rcases mem_insert.mp hR with rfl|hR
        · exact mem_powerset.mpr (empty_subset _)
        · obtain ⟨l,hl,rfl⟩ := mem_image.mp hR
          exact mem_powerset.mpr (erase_subset_erase p (mem_filter.mp hl).2)
      have hmiss : ∅∉T.image (fun l=>(previousKey need k l).erase p) := by
        intro h
        obtain ⟨l,hl,he⟩ := mem_image.mp h
        apply hbare hfalse l (mem_filter.mp hl).1
        rw [← insert_erase (hmem l hl),he]; simp
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hmiss,card_image_of_injOn hi,card_powerset] at hc
      have he : (∑ l∈E,alignInd (binaryDepth need) l k v)+1≤(2:ℝ)^(S.erase p).card := by
        rw [aligned_keys_count E need k v hv hE]
        exact_mod_cast hc
      have hb := aligned_base_le B need k v hv hB
      rw [hcard,pow_succ] at hb
      rw [roleSuccess_marked_centre,roleSuccess_marked_ord]
      simp [markedCount,hpk,Ne.symm hpk,hp,hfalse]
      rw [show (successes k v).card-1=((successes k v).erase p).card by omega]
      change _≤5*(2:ℝ)^(S.erase p).card-3
      change _≤(2:ℝ)^(S.erase p).card*2 at hb
      linarith
    · have h := aligned_star_le B E need p k v hv hB hE hstar
      simp [hpk,Ne.symm hpk,hm]
      exact h
end NDCSGeneral
