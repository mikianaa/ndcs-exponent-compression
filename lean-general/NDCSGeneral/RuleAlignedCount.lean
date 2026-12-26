import NDCSGeneral.BinaryRuleCanonical
namespace NDCSGeneral
open NDCS Finset CertStep GridCert
open NDCS.ListProg

def previousKey {ι : Type*} (need : ι → ℕ → Bool) (k : ℕ) (l : ι) : Finset ℕ :=
  (range k).filter (fun i => need l i=true)

noncomputable def successes (k : ℕ) (v : ℕ → ℝ) : Finset ℕ :=
  (range k).filter (fun i => 1≤v i)

theorem alignInd_key {ι : Type*} (need : ι → ℕ → Bool) (k : ℕ) (l : ι)
    (v : ℕ → ℝ) (hv : BinaryVec v) :
    alignInd (binaryDepth need) l k v = if previousKey need k l⊆successes k v then 1 else 0 := by
  rw [alignInd_binary need l v hv]
  have he : (∀ i<k, need l i=true → v i=1) ↔ previousKey need k l⊆successes k v := by
    constructor
    · intro h i hi
      obtain ⟨hik,hn⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hik,by rw [h i (mem_range.mp hik) hn]⟩
    · intro h i hi hn
      have h1 := (mem_filter.mp (h (mem_filter.mpr ⟨mem_range.mpr hi,hn⟩))).2
      rcases hv i with hz|ho
      · rw [hz] at h1; norm_num at h1
      · exact ho
  simp only [he]

theorem aligned_keys_count {ι : Type*} (I : Finset ι) (need : ι → ℕ → Bool) (k : ℕ)
    (v : ℕ → ℝ) (hv : BinaryVec v)
    (hinj : Set.InjOn (previousKey need k) I) :
    ∑ l∈I, alignInd (binaryDepth need) l k v =
      ((I.filter (fun l => previousKey need k l⊆successes k v)).card:ℝ) := by
  classical
  simp_rw [alignInd_key need k _ v hv]
  rw [← sum_filter]
  simp

theorem aligned_base_le {ι : Type*} (I : Finset ι) (need : ι → ℕ → Bool) (k : ℕ)
    (v : ℕ → ℝ) (hv : BinaryVec v) (hinj : Set.InjOn (previousKey need k) I) :
    ∑ l∈I, alignInd (binaryDepth need) l k v≤(2:ℝ)^(successes k v).card := by
  classical
  let T := I.filter (fun l => previousKey need k l⊆successes k v)
  have he : T.card=(T.image (previousKey need k)).card :=
    (card_image_of_injOn (hinj.mono (filter_subset _ _))).symm
  have hsub : T.image (previousKey need k)⊆(successes k v).powerset := by
    intro S hS
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hS
    exact mem_powerset.mpr (mem_filter.mp hl).2
  have h := card_le_card hsub
  rw [← he,card_powerset] at h
  rw [aligned_keys_count I need k v hv hinj]
  exact_mod_cast h

theorem aligned_extra_le {ι : Type*} (I : Finset ι) (need : ι → ℕ → Bool) (k : ℕ)
    (v : ℕ → ℝ) (hv : BinaryVec v) (hinj : Set.InjOn (previousKey need k) I)
    (r : Rule ℕ) [DecidablePred fun T => r.Permits (insert k T)] (hp : ∀ l∈I,r.Permits (insert k (previousKey need k l))) :
    ∑ l∈I, alignInd (binaryDepth need) l k v≤
      (((successes k v).powerset.filter (fun T => r.Permits (insert k T))).card:ℝ) := by
  classical
  let T := I.filter (fun l => previousKey need k l⊆successes k v)
  have he : T.card=(T.image (previousKey need k)).card :=
    (card_image_of_injOn (hinj.mono (filter_subset _ _))).symm
  have hsub : T.image (previousKey need k)⊆(successes k v).powerset.filter (fun S => r.Permits (insert k S)) := by
    intro S hS
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hS
    exact mem_filter.mpr ⟨mem_powerset.mpr (mem_filter.mp hl).2,hp l (mem_filter.mp hl).1⟩
  have h := card_le_card hsub
  rw [← he] at h
  rw [aligned_keys_count I need k v hv hinj]
  exact_mod_cast h

theorem roleSuccess_rule_centre (r : Rule ℕ) (k : ℕ) (v : ℕ → ℝ) :
    roleSuccess (ruleRole r) .centre k v=((successes k v)∩r.centres).card := by
  classical
  unfold roleSuccess
  congr 1
  ext i
  by_cases hc : i∈r.centres <;> simp [ruleRole,hc,successes]
  split_ifs <;> simp_all

theorem roleSuccess_rule_leaf (r : Rule ℕ) (hr : r.Distinct) (k : ℕ) (v : ℕ → ℝ) :
    roleSuccess (ruleRole r) .leaf k v=((successes k v)∩r.leaves).card := by
  classical
  unfold roleSuccess
  congr 1
  ext i
  by_cases hc : i∈r.centres
  · have hn := disjoint_left.mp (Rule.disjoint_centres_leaves hr) hc
    simp [ruleRole,hc,hn,successes]
  · simp [ruleRole,hc,successes]
    tauto

theorem roleSuccess_rule_ord (r : Rule ℕ) (k : ℕ) (v : ℕ → ℝ) :
    roleSuccess (ruleRole r) .ord k v=((successes k v)\(r.centres∪r.leaves)).card := by
  classical
  unfold roleSuccess
  congr 1
  ext i
  by_cases hc : i∈r.centres <;> by_cases hb : i∈r.leaves <;> simp [ruleRole,hc,hb,successes]

theorem aligned_tripled_rule_le {ι : Type*} (B E : Finset ι) (need : ι → ℕ → Bool) (k : ℕ)
    (v : ℕ → ℝ) (hv : BinaryVec v) (hB : Set.InjOn (previousKey need k) B)
    (hE : Set.InjOn (previousKey need k) E) (r : Rule ℕ) (hr : r.Distinct)
    (hp : ∀ l∈E,r.Permits (insert k (previousKey need k l))) :
    (∑ l∈B,alignInd (binaryDepth need) l k v)+3*(∑ l∈E,alignInd (binaryDepth need) l k v) ≤
      (numberNat r.kind (roleSuccess (ruleRole r) .centre k v)
        (roleSuccess (ruleRole r) .leaf k v)
        (if k∈r.centres then 1 else 0) (if k∈r.leaves then 1 else 0)
        (roleSuccess (ruleRole r) .ord k v):ℝ) := by
  classical
  have h1 := aligned_base_le B need k v hv hB
  have h2 := aligned_extra_le E need k v hv hE r hp
  have hk : k∉successes k v := by simp [successes]
  rw [roleSuccess_rule_centre,roleSuccess_rule_leaf _ hr,roleSuccess_rule_ord,Rule.number_eq_card hr (successes k v) hk]
  push_cast
  linarith

end NDCSGeneral
