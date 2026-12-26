/- Group aligned pattern counts by two core-membership flags and by
   ordinary support. The result applies to arbitrary finite pattern sets. -/
import NDCSGeneral.TwoCoreDistortion

namespace NDCSGeneral
open NDCS Finset
variable {ι : Type*}

noncomputable def ordinarySupport2 (need : ι → ℕ → Bool) (k : ℕ) (l : ι) : Finset ℕ :=
  (range k).filter (fun i => need l (i+2)=true)

noncomputable def successfulOrdinary2 (k : ℕ) (v : ℕ → ℝ) : Finset ℕ :=
  (range k).filter (fun i => 1≤v (i+2))

noncomputable def supportMultiplicity2 (s : Finset ι) (need : ι → ℕ → Bool)
    (k : ℕ) (c : Bool×Bool) (S : Finset ℕ) : ℕ :=
  (s.filter (fun l => (need l 0,need l 1)=c ∧ ordinarySupport2 need k l=S)).card

def typeWeight (w₁ w₂ w₃ : ℕ) (c : Bool×Bool) : ℕ :=
  if c.1 then (if c.2 then w₃ else w₁) else (if c.2 then w₂ else 1)

theorem alignInd_split_two_core (need : ι → ℕ → Bool) (l : ι) (k : ℕ) (v : ℕ → ℝ)
    (hv : BinaryVec v) :
    alignInd (binaryDepth need) l (k+2) v =
      if ordinarySupport2 need k l ⊆ successfulOrdinary2 k v ∧
        (need l 0=true → 1≤v 0) ∧ (need l 1=true → 1≤v 1) then 1 else 0 := by
  classical
  rw [alignInd_binary need l v hv]
  have he : (∀ i<k+2, need l i=true → v i=1) ↔
      ordinarySupport2 need k l ⊆ successfulOrdinary2 k v ∧
        (need l 0=true → 1≤v 0) ∧ (need l 1=true → 1≤v 1) := by
    constructor
    · intro h
      refine ⟨?_,fun hn => by rw [h 0 (by omega) hn],fun hn => by rw [h 1 (by omega) hn]⟩
      intro i hi
      obtain ⟨hiK,hiN⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hiK,by rw [h (i+2) (by have := mem_range.mp hiK; omega) hiN]⟩
    · rintro ⟨hs,hc₀,hc₁⟩ i hi hn
      have hb : 1≤v i := by
        by_cases h0 : i=0
        · subst i; exact hc₀ hn
        by_cases h1 : i=1
        · subst i; exact hc₁ hn
        have hmem : i-2∈ordinarySupport2 need k l := mem_filter.mpr
          ⟨mem_range.mpr (by omega),by rwa [show i-2+2=i by omega]⟩
        have hh := (mem_filter.mp (hs hmem)).2
        rwa [show i-2+2=i by omega] at hh
      rcases hv i with h | h
      · rw [h] at hb
        norm_num at hb
      · exact h
  simp only [he]

theorem sum_active_type_weights (w₁ w₂ w₃ : ℕ) (v : ℕ → ℝ) :
    ∑ c ∈ (univ : Finset (Bool×Bool)).filter
      (fun c => (c.1=true → 1≤v 0) ∧ (c.2=true → 1≤v 1)),
      typeWeight w₁ w₂ w₃ c =
    twoCoreH w₁ w₂ w₃ (decide (1≤v 0)) (decide (1≤v 1)) := by
  classical
  rw [sum_filter]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  by_cases h0 : 1≤v 0 <;> by_cases h1 : 1≤v 1 <;>
    simp [h0,h1,typeWeight,twoCoreH] <;> omega

theorem two_core_count_envelope (s : Finset ι) (need : ι → ℕ → Bool)
    (k w₁ w₂ w₃ : ℕ) (v : ℕ → ℝ) (hv : BinaryVec v)
    (hcount : ∀ c S, S⊆range k →
      supportMultiplicity2 s need k c S≤typeWeight w₁ w₂ w₃ c) :
    ∑ l∈s, alignInd (binaryDepth need) l (k+2) v ≤ twoCoreEnvelope w₁ w₂ w₃ k v := by
  classical
  let T := (successfulOrdinary2 k v).powerset
  let U := (univ : Finset (Bool×Bool)).filter (fun c => (c.1=true → 1≤v 0) ∧ (c.2=true → 1≤v 1))
  let act := s.filter (fun l => ordinarySupport2 need k l⊆successfulOrdinary2 k v ∧
    (need l 0=true → 1≤v 0) ∧ (need l 1=true → 1≤v 1))
  let grp (c : Bool×Bool) (S : Finset ℕ) := s.filter (fun l => (need l 0,need l 1)=c ∧ ordinarySupport2 need k l=S)
  have he : (∑ l∈s, alignInd (binaryDepth need) l (k+2) v)=(act.card:ℝ) := by
    simp_rw [alignInd_split_two_core need _ k v hv]
    rw [← sum_filter]
    simp [act]
  rw [he]
  have hsub : act⊆U.biUnion (fun c => T.biUnion (grp c)) := by
    intro l hl
    obtain ⟨hlS,ho,h0,h1⟩ := mem_filter.mp hl
    refine mem_biUnion.mpr ⟨(need l 0,need l 1),mem_filter.mpr ⟨mem_univ _,h0,h1⟩,?_⟩
    exact mem_biUnion.mpr ⟨ordinarySupport2 need k l,mem_powerset.mpr ho,mem_filter.mpr ⟨hlS,rfl,rfl⟩⟩
  have hcard : act.card ≤ ∑ c∈U, ∑ S∈T, (grp c S).card :=
    ((card_le_card hsub).trans card_biUnion_le).trans (sum_le_sum (fun _ _ => card_biUnion_le))
  have hb : (∑ c∈U, ∑ S∈T, (grp c S).card) ≤
      ∑ c∈U, typeWeight w₁ w₂ w₃ c*2^(successfulOrdinary2 k v).card := by
    apply sum_le_sum
    intro c _
    calc _ ≤ ∑ _S∈T, typeWeight w₁ w₂ w₃ c :=
      sum_le_sum (fun S hS => hcount c S ((mem_powerset.mp hS).trans (filter_subset _ _)))
      _ = _ := by simp [T,card_powerset,Nat.mul_comm]
  have hfinal := hcard.trans hb
  rw [← sum_mul,sum_active_type_weights] at hfinal
  unfold twoCoreEnvelope
  change (act.card:ℝ)≤(twoCoreH w₁ w₂ w₃ (decide (1≤v 0)) (decide (1≤v 1)):ℝ)*
    2^(successfulOrdinary2 k v).card
  exact_mod_cast hfinal

end NDCSGeneral
