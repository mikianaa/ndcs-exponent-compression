import NDCSGeneral.TwoCoreCount
namespace NDCSGeneral
open NDCS Finset
variable {ι : Type*}

def bareAllowed (e₁ e₂ e₃ : Bool) (c : Bool×Bool) : Bool :=
  if c.1 then (if c.2 then e₃ else e₁) else (if c.2 then e₂ else true)

def bareMissing (w₁ w₂ w₃ : ℕ) (e₁ e₂ e₃ x y : Bool) : ℕ :=
  (if x && !e₁ then w₁ else 0)+(if y && !e₂ then w₂ else 0)+
    (if x && y && !e₃ then w₃ else 0)

noncomputable def twoCoreBareEnvelope (w₁ w₂ w₃ K : ℕ) (e₁ e₂ e₃ : Bool)
    (v : ℕ → ℝ) : ℝ :=
  twoCoreEnvelope w₁ w₂ w₃ K v-
    (bareMissing w₁ w₂ w₃ e₁ e₂ e₃ (decide (1≤v 0)) (decide (1≤v 1)):ℝ)

theorem successCount_eq_successfulOrdinary2 (k : ℕ) (v : ℕ → ℝ) :
    successCount k (shiftVec2 v)=(successfulOrdinary2 k v).card := rfl

theorem active_missing_weights (w₁ w₂ w₃ : ℕ) (e₁ e₂ e₃ : Bool) (v : ℕ → ℝ) :
    ∑ c ∈ (univ : Finset (Bool×Bool)).filter
      (fun c => (c.1=true → 1≤v 0) ∧ (c.2=true → 1≤v 1)),
      (if bareAllowed e₁ e₂ e₃ c then 0 else typeWeight w₁ w₂ w₃ c) =
    bareMissing w₁ w₂ w₃ e₁ e₂ e₃ (decide (1≤v 0)) (decide (1≤v 1)) := by
  classical
  rw [sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  by_cases h0 : 1≤v 0 <;> by_cases h1 : 1≤v 1 <;>
    cases e₁ <;> cases e₂ <;> cases e₃ <;>
    simp [h0,h1,bareAllowed,typeWeight,bareMissing] <;> omega

/-- Remove exactly the empty ordinary support from the corresponding mask
when that bare type is absent. Nonempty supports keep their full bound. -/
theorem two_core_count_bare_envelope (s : Finset ι) (need : ι → ℕ → Bool)
    (k w₁ w₂ w₃ : ℕ) (e₁ e₂ e₃ : Bool) (v : ℕ → ℝ) (hv : BinaryVec v)
    (hcount : ∀ c S, S⊆range k →
      supportMultiplicity2 s need k c S≤typeWeight w₁ w₂ w₃ c)
    (hbare : ∀ c, bareAllowed e₁ e₂ e₃ c=false →
      supportMultiplicity2 s need k c ∅=0) :
    ∑ l∈s, alignInd (binaryDepth need) l (k+2) v ≤
      twoCoreBareEnvelope w₁ w₂ w₃ k e₁ e₂ e₃ v := by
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
  have hEmpty : (∅ : Finset ℕ)∈T := mem_powerset.mpr (empty_subset _)
  have hb (c : Bool×Bool) :
      (∑ S∈T, (grp c S).card)+(if bareAllowed e₁ e₂ e₃ c then 0 else typeWeight w₁ w₂ w₃ c)
      ≤ typeWeight w₁ w₂ w₃ c*2^(successfulOrdinary2 k v).card := by
    cases hallow : bareAllowed e₁ e₂ e₃ c
    · have hzero : (grp c ∅).card=0 := hbare c hallow
      have hle : (∑ S∈T.erase ∅, (grp c S).card)≤
          ∑ _S∈T.erase ∅, typeWeight w₁ w₂ w₃ c :=
        sum_le_sum (fun S hS=>hcount c S ((mem_powerset.mp (mem_of_mem_erase hS)).trans (filter_subset _ _)))
      rw [sum_const,nsmul_eq_mul] at hle
      have ht : (∑ S∈T.erase ∅, (grp c S).card)+(grp c ∅).card=∑ S∈T,(grp c S).card :=
        sum_erase_add T _ hEmpty
      rw [hzero,add_zero] at ht
      rw [←ht]
      simp only [hallow,Bool.false_eq_true,if_false]
      have hTc : (T.erase ∅).card+1=T.card := by have hp : 0<T.card := card_pos.mpr ⟨∅,hEmpty⟩; rw [card_erase_of_mem hEmpty]; omega
      have heq : typeWeight w₁ w₂ w₃ c*2^(successfulOrdinary2 k v).card =
          (T.erase ∅).card*typeWeight w₁ w₂ w₃ c+typeWeight w₁ w₂ w₃ c := by
        rw [←card_powerset (successfulOrdinary2 k v),show (successfulOrdinary2 k v).powerset=T by rfl,←hTc,Nat.mul_add,Nat.mul_one,Nat.mul_comm (typeWeight w₁ w₂ w₃ c)]
      rw [heq]
      exact Nat.add_le_add_right hle _
    · simp only [hallow,if_true,add_zero]
      calc _ ≤ ∑ _S∈T,typeWeight w₁ w₂ w₃ c :=
          sum_le_sum (fun S hS=>hcount c S ((mem_powerset.mp hS).trans (filter_subset _ _)))
        _ = _ := by simp [T,card_powerset,Nat.mul_comm]
  have hsum := sum_le_sum (s:=U) (fun c _=>hb c)
  rw [sum_add_distrib,←sum_mul,sum_active_type_weights,active_missing_weights] at hsum
  have hnat : act.card+bareMissing w₁ w₂ w₃ e₁ e₂ e₃ (decide (1≤v 0)) (decide (1≤v 1)) ≤
      twoCoreH w₁ w₂ w₃ (decide (1≤v 0)) (decide (1≤v 1))*2^(successfulOrdinary2 k v).card := by omega
  unfold twoCoreBareEnvelope twoCoreEnvelope
  rw [successCount_eq_successfulOrdinary2]
  have hreal := (show (act.card:ℝ)+(bareMissing w₁ w₂ w₃ e₁ e₂ e₃ (decide (1≤v 0)) (decide (1≤v 1)):ℝ) ≤
      (twoCoreH w₁ w₂ w₃ (decide (1≤v 0)) (decide (1≤v 1)):ℝ)*2^(successfulOrdinary2 k v).card by exact_mod_cast hnat)
  linarith
end NDCSGeneral
