/- An envelope for an extra list whose supports all pass through one centre.
   Singleton supports are permitted in this envelope. -/
import NDCSGeneral.RuleStageBound
namespace NDCSGeneral
open NDCS Finset CertStep GridCert
open NDCS.ListProg

def markedRole (p i : ℕ) : Role := if i=p then .centre else .ord

noncomputable def markedCount (p k : ℕ) (c j : ℕ) : ℝ :=
  if p=k then 4*2^j else if c=0 then 2^j else 5*2^j

theorem roleSuccess_marked_centre (p k : ℕ) (v : ℕ → ℝ) :
    roleSuccess (markedRole p) .centre k v=if p∈successes k v then 1 else 0 := by
  classical
  unfold roleSuccess
  have he : (range k).filter (fun i=>markedRole p i=.centre ∧ 1≤v i) =
      (successes k v).filter (fun i=>i=p) := by
    ext i
    simp [successes,markedRole]
    tauto
  rw [he]
  by_cases hp : p∈successes k v
  · have hf : (successes k v).filter (fun i=>i=p)=({p}:Finset ℕ) := by
      ext i; simp
      rintro rfl; exact hp
    rw [hf,if_pos hp,card_singleton]
  · have hf : (successes k v).filter (fun i=>i=p)=∅ := by
      ext i; simp; rintro hi rfl; exact hp hi
    rw [hf,if_neg hp,card_empty]

theorem roleSuccess_marked_ord (p k : ℕ) (v : ℕ → ℝ) :
    roleSuccess (markedRole p) .ord k v=((successes k v).erase p).card := by
  classical
  unfold roleSuccess
  congr 1
  ext i
  simp only [mem_filter,mem_erase,successes,mem_range,markedRole]
  split_ifs <;> simp_all <;> tauto

theorem aligned_star_le {ι : Type*} (B E : Finset ι) (need : ι → ℕ → Bool) (p k : ℕ)
    (v : ℕ → ℝ) (hv : BinaryVec v)
    (hB : Set.InjOn (previousKey need k) B)
    (hE : Set.InjOn (previousKey need k) E)
    (hstar : ∀ l∈E,p∈insert k (previousKey need k l)) :
    (∑ l∈B,alignInd (binaryDepth need) l k v)+3*(∑ l∈E,alignInd (binaryDepth need) l k v)≤
      markedCount p k (roleSuccess (markedRole p) .centre k v) (roleSuccess (markedRole p) .ord k v) := by
  classical
  rw [roleSuccess_marked_centre,roleSuccess_marked_ord]
  let S := successes k v
  change _ ≤ markedCount p k (if p∈S then 1 else 0) (S.erase p).card
  have hb := aligned_base_le B need k v hv hB
  change _ ≤ (2:ℝ)^S.card at hb
  by_cases hpk : p=k
  · subst p
    have hn : k∉S := by simp [S,successes]
    have he := aligned_base_le E need k v hv hE
    simp [markedCount,hn,erase_eq_of_notMem hn] at ⊢
    linarith
  · by_cases hp : p∈S
    · have hcard : S.card=(S.erase p).card+1 := by
        have hpos := card_pos.mpr (show S.Nonempty from ⟨p,hp⟩)
        rw [card_erase_of_mem hp]; omega
      let T := E.filter (fun l=>previousKey need k l⊆S)
      have hm (l : ι) (hl : l∈T) : p∈previousKey need k l :=
        (mem_insert.mp (hstar l (mem_filter.mp hl).1)).resolve_left hpk
      have hi : Set.InjOn (fun l=> (previousKey need k l).erase p) T := by
        intro l hl m hm' he
        apply hE (mem_filter.mp hl).1 (mem_filter.mp hm').1
        change (previousKey need k l).erase p = (previousKey need k m).erase p at he
        rw [← insert_erase (hm l hl),← insert_erase (hm m hm'),he]
      have hsub : T.image (fun l=>(previousKey need k l).erase p) ⊆ (S.erase p).powerset := by
        intro R hR
        obtain ⟨l,hl,rfl⟩ := mem_image.mp hR
        exact mem_powerset.mpr (erase_subset_erase p (mem_filter.mp hl).2)
      have hc := card_le_card hsub
      rw [card_image_of_injOn hi,card_powerset] at hc
      have he : (∑ l∈E,alignInd (binaryDepth need) l k v)≤(2:ℝ)^(S.erase p).card := by
        rw [aligned_keys_count E need k v hv hE]
        exact_mod_cast hc
      rw [hcard,pow_succ] at hb
      simp only [markedCount,if_neg hpk,if_pos hp,show (1:ℕ)≠0 by decide,if_false]
      linarith
    · have hem : (E.filter (fun l=>previousKey need k l⊆S))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro l hl
        exact hp ((mem_filter.mp hl).2 ((mem_insert.mp (hstar l (mem_filter.mp hl).1)).resolve_left hpk))
      rw [aligned_keys_count E need k v hv hE]
      change _+3*((E.filter (fun l=>previousKey need k l⊆S)).card:ℝ)≤_
      rw [hem]
      simp [markedCount,hpk,hp,erase_eq_of_notMem hp]
      exact hb

noncomputable def markedCost (p k t d : ℕ) : Cost3 :=
  fun c _ j=>pos (2*markedCount p k c j-t)/d

theorem tripled_star_ex (a : ℕ → ℝ) (ha : ∀ i,0≤a i ∧ a i≤1)
    {ι : Type*} (B E : Finset ι) (need : ι → ℕ → Bool) (p k t d : ℕ)
    (hB : Set.InjOn (previousKey need k) B)
    (hE : Set.InjOn (previousKey need k) E)
    (hstar : ∀ l∈E,p∈insert k (previousKey need k l)) :
    Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) k
      (fun v => pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        3*(∑ l∈E,alignInd (binaryDepth need) l k v))-t)) (fun _ => 0)/(d:ℝ) ≤
      bexp ((List.range k).map fun i => (a i,markedRole p i)) (markedCost p k t d) := by
  let f := fun v => pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        3*(∑ l∈E,alignInd (binaryDepth need) l k v))-t)
  let g := fun v => pos (2*markedCount p k (roleSuccess (markedRole p) .centre k v)
        (roleSuccess (markedRole p) .ord k v)-t)
  have he : Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) k f (fun _ => 0) ≤
      Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) k g (fun _ => 0) := by
    apply binaryEx_mono a ha f g _ k _ (fun _ => Or.inl rfl)
    intro v hv
    unfold f g pos
    apply max_le_max _ le_rfl
    have h := aligned_star_le B E need p k v hv hB hE hstar
    linarith
  have hh := div_le_div_of_nonneg_right he (Nat.cast_nonneg d)
  refine hh.trans_eq ?_
  rw [div_eq_mul_inv,mul_comm,← binaryEx_smul]
  change Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) k
    (fun v => (d:ℝ)⁻¹*g v) (fun _ => 0) = _
  have he' : (fun v => (d:ℝ)⁻¹*g v)=fun v => markedCost p k t d
      (roleSuccess (markedRole p) .centre k v) (roleSuccess (markedRole p) .leaf k v)
      (roleSuccess (markedRole p) .ord k v) := by
    funext v
    unfold g markedCost
    ring
  rw [he',binaryEx_roles]

end NDCSGeneral
