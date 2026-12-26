/- A reusable one-core distortion criterion. The row parameters record
   the exact residual alphabet size and the per-support multiplicity. -/
import NDCSGeneral.Average7CountBridge
import NDCSGeneral.PatternBox

namespace NDCSGeneral
open NDCS CertStep GridCert SquarefreeGrid Finset

def singleCoreRows (r h : ℕ) : List Row := [⟨r-1,1,0⟩,⟨1,h,0⟩]

theorem single_core_count_envelope {ι : Type*}
    (s : Finset ι) (need : ι → ℕ → Bool) (k m : ℕ)
    (hb : ∀ S, S⊆range k → supportMultiplicity s need k false S ≤ 1)
    (hc : ∀ S, S⊆range k → supportMultiplicity s need k true S ≤ m)
    (v : ℕ → ℝ) (hv : BinaryVec v) :
    ∑ l ∈ s, alignInd (binaryDepth need) l (k+1) v ≤ coreEnvelope (m+1) k v := by
  let T := successfulOrdinary k v
  have hT : T⊆range k := filter_subset _ _
  have h1 : (∑ S ∈ T.powerset, supportMultiplicity s need k false S) ≤ 2^T.card := by
    calc _ ≤ ∑ _S ∈ T.powerset, (1:ℕ) := sum_le_sum (fun S h => hb S ((mem_powerset.mp h).trans hT))
      _ = _ := by simp [card_powerset]
  have h2 : (∑ S ∈ T.powerset, supportMultiplicity s need k true S) ≤ m*2^T.card := by
    calc _ ≤ ∑ _S ∈ T.powerset, m := sum_le_sum (fun S h => hc S ((mem_powerset.mp h).trans hT))
      _ = _ := by simp [card_powerset,Nat.mul_comm]
  have h := aligned_count_le_multiplicities s need k v hv
  unfold coreEnvelope
  rw [← successfulOrdinary_card]
  by_cases h0 : 1≤v 0
  · simp only [h0,if_true,decide_true] at h ⊢
    change _ ≤ ((↑(m+1:ℕ):ℝ))*2^T.card
    have hh := add_le_add h1 h2
    refine h.trans ?_
    calc (↑(∑ S ∈ T.powerset, supportMultiplicity s need k false S):ℝ)+
          (↑(∑ S ∈ T.powerset, supportMultiplicity s need k true S):ℝ) ≤
          (↑(2^T.card+m*2^T.card:ℕ):ℝ) := by exact_mod_cast hh
      _ = _ := by push_cast; ring
  · simp [h0,T] at h ⊢
    exact h.trans (by exact_mod_cast h1)

theorem single_core_row_identity (a : ℕ → ℝ) (r h K t d : ℕ)
    (hr : 2≤r) (ha0 : a 0=1/(r:ℝ)) (hd : 0<d) (v₀ : ℕ → ℝ) :
    Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+1)
      (fun v => pos (2*coreEnvelope h K v-(t:ℝ))) v₀/(d:ℝ) =
      rowsExactOn (singleCoreRows r h) t d (range (K+1)) (countLaw (fun i => a (i+1)) K)/(r:ℝ) := by
  have he := binaryEx_core_count a K (fun b j => pos (2*(if b then (h:ℝ) else 1)*2^j-t)) v₀
  have hx : Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+1)
      (fun v => pos (2*coreEnvelope h K v-(t:ℝ))) v₀ =
      (1-a 0)*(∑ j ∈ range (K+1), countLaw (fun i => a (i+1)) K j * pos (2*(2:ℝ)^j-t)) +
      a 0*(∑ j ∈ range (K+1), countLaw (fun i => a (i+1)) K j * pos (2*(h:ℝ)*2^j-t)) := by
    simpa only [coreEnvelope,Bool.false_eq_true,if_false,if_true,mul_one,mul_assoc] using he
  rw [hx,ha0]
  simp only [rowsExactOn,singleCoreRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,rowPhi,Nat.cast_ofNat,Nat.cast_zero,mul_one,mul_zero,sub_zero, Nat.cast_sub (by omega : 1≤r)]
  simp_rw [← mul_div_assoc,← sum_div]
  have hr0 : (r:ℝ)≠0 := by exact_mod_cast (by omega : r≠0)
  have hd0 : (d:ℝ)≠0 := by exact_mod_cast (by omega : d≠0)
  field_simp
  ring

section distortion
variable {Y : ℕ → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]
variable {ι : Type*}

theorem single_core_ordinary_hit
    (r h : ℕ) (hr : 2≤r)
    (C : (k : ℕ) → Space PUnit Y k → Finset (Y k))
    (δ : ℕ → ℝ) (ss : List Stage)
    (hδ : ∀ k, 0 ≤ δ k ∧ δ k ≤ 1/2) (hcard : ∀ k, 2 ≤ Fintype.card (Y k))
    (ha0 : atomBound (Y:=Y) δ 0=1/(r:ℝ))
    (hparam : ∀ k < ss.length,
      (Fintype.card (Y (k+1)):ℝ)*δ (k+1) = (ss.getD k (0,2)).1/2 ∧
      atomBound (Y:=Y) δ (k+1) = 2/(ss.getD k (0,2)).2)
    (hden : ∀ s ∈ ss, 2≤s.2)
    (s : ℕ → Finset ι) (A : ℕ → ι → (i : ℕ) → Finset (Y i)) (need : ℕ → ι → ℕ → Bool)
    (hA : ∀ k l, l∈s k → ∀ i, need k l i=true → (A k l i).card≤1)
    (hC : ∀ k (x : Space PUnit Y (k+1)), ((C (k+1) x).card:ℝ)≤
      ∑ l ∈ s k, cyl (fun _ => 1) (A k l) (k+1) x)
    (hE : ∀ k < ss.length, ∀ v, BinaryVec v →
      ∑ l ∈ s k, alignInd (binaryDepth (need k)) l (k+1) v ≤ coreEnvelope h k v)
    (k : ℕ) (hk : k<ss.length) :
    stageHit (fun _ : PUnit => 1) C δ (k+1) ≤
      rowsExactOn (singleCoreRows r h) (ss.getD k (0,2)).1 (ss.getD k (0,2)).2
      (range (ss.length+1)) (lawAfter (ss.take k) delta0)/(r:ℝ) := by
  let a := atomBound (Y:=Y) δ
  let t := (ss.getD k (0,2)).1
  let d := (ss.getD k (0,2)).2
  let f := fun v : ℕ → ℝ => ∑ l ∈ s k, alignInd (binaryDepth (need k)) l (k+1) v
  have hd : 0<d := by
    have hs : ss.getD k (0,2)∈ss := by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]; simp
    exact lt_of_lt_of_le (by decide : 0<2) (hden _ hs)
  have ha := atomBound_range (Y:=Y) δ hδ hcard
  have hp := hparam k hk
  have hv₀ : BinaryVec (fun _ => 0) := fun _ => Or.inl rfl
  let E := Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (k+1)
    (fun v => pos (2*f v-t)) (fun _ => 0)
  have he : E=2*Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (k+1)
      (fun v => pos (f v-(t:ℝ)/2)) (fun _ => 0) := by
    unfold E
    simp_rw [pos_double]
    exact binaryEx_smul a _ 2 _ _
  have hb : stageHit (fun _ : PUnit => 1) C δ (k+1) ≤ E/(d:ℝ) := by
    have hh := squarefree_stage_align (fun _ : PUnit => 1) C δ hδ hcard (fun _ => by norm_num)
      (k+1) (s k) (fun _ _ => 1) (A k) (need k)
      (by intro _ _; norm_num) (hA k) (hC k) (fun _ => 0)
    simp only [Fintype.sum_unique,one_mul,mul_one] at hh
    rw [hp.1,hp.2] at hh
    change stageHit (fun _ : PUnit => 1) C δ (k+1) ≤
      (2/(d:ℝ))*Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (k+1)
        (fun v => pos (f v-(t:ℝ)/2)) (fun _ => 0) at hh
    rw [he]
    convert hh using 1 <;> ring
  have hmono : E ≤ Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (k+1)
      (fun v => pos (2*coreEnvelope h k v-(t:ℝ))) (fun _ => 0) := by
    unfold E
    apply binaryEx_mono a ha _ _ _ _ _ hv₀
    intro v hv
    unfold pos
    exact max_le_max (by have := hE k hk v hv; dsimp [f]; linarith) le_rfl
  have hcost := hb.trans (div_le_div_of_nonneg_right hmono (Nat.cast_nonneg d))
  rw [single_core_row_identity a r h k t d hr ha0 hd] at hcost
  have hcount : countLaw (fun i => a (i+1)) k = lawAfter (ss.take k) delta0 := by
    rw [← countLaw_eq_stages ss k hk.le]
    apply countLaw_congr_prefix
    intro i hi
    exact (hparam i (hi.trans hk)).2
  rw [← rowsExact_extend (singleCoreRows r h) t d k (ss.length+1) (by omega)
    (lawAfter (ss.take k) delta0) (by rw [← hcount]; exact countLaw_support _ _),← hcount]
  exact hcost

theorem single_core_distortion_contradiction
    (r h : ℕ) (hr : 2≤r)
    (C : (k : ℕ) → Space PUnit Y k → Finset (Y k)) (δ : ℕ → ℝ) (ss : List Stage)
    (hδ : ∀ k, 0 ≤ δ k ∧ δ k ≤ 1/2) (hcard : ∀ k, 2 ≤ Fintype.card (Y k))
    (ha0 : atomBound (Y:=Y) δ 0=1/(r:ℝ))
    (hparam : ∀ k < ss.length,
      (Fintype.card (Y (k+1)):ℝ)*δ (k+1) = (ss.getD k (0,2)).1/2 ∧
      atomBound (Y:=Y) δ (k+1) = 2/(ss.getD k (0,2)).2)
    (hden : ∀ s∈ss, 2≤s.2) (hC0 : ∀ x, C 0 x=∅)
    (s : ℕ → Finset ι) (A : ℕ → ι → (i : ℕ) → Finset (Y i)) (need : ℕ → ι → ℕ → Bool)
    (hA : ∀ k l, l∈s k → ∀ i, need k l i=true → (A k l i).card≤1)
    (hC : ∀ k (x : Space PUnit Y (k+1)), ((C (k+1) x).card:ℝ)≤
      ∑ l ∈ s k, cyl (fun _ => 1) (A k l) (k+1) x)
    (hE : ∀ k<ss.length, ∀ v, BinaryVec v →
      ∑ l ∈ s k, alignInd (binaryDepth (need k)) l (k+1) v ≤ coreEnvelope h k v)
    (hnum : exactRun (singleCoreRows r h) (ss.length+1) ss delta0/(r:ℝ)<1)
    (hcov : ∀ x, ¬ Unc (fun _ : PUnit => True) C (ss.length+1) x) : False := by
  have hδ' : ∀ k, 0≤δ k ∧ δ k<1 := fun k => ⟨(hδ k).1,by linarith [(hδ k).2]⟩
  have hc : (1:ℝ)≤∑ k ∈ range ss.length, stageHit (fun _ : PUnit => 1) C δ (k+1) := by
    have hh := distortion_criterion (fun _ : PUnit => 1) (fun _ => True) C δ
      (fun _ => by norm_num) hδ' (ss.length+1) hcov
    rw [sum_range_succ'] at hh
    have hz : stageHit (fun _ : PUnit => 1) C δ 0 = 0 := by
      unfold stageHit
      apply sum_eq_zero
      intro x _
      rw [hC0]
      unfold hit frac
      simp [max_eq_right (by linarith [(hδ 0).1] : -δ 0≤0)]
    rw [hz,add_zero] at hh
    have hu : uncMass (fun _ : PUnit => (1:ℝ)) (fun _ => True) C δ 0 = 1 := by
      simp [uncMass,Unc,mu,Space]
    rwa [hu] at hh
  have hs : (∑ k∈range ss.length, stageHit (fun _ : PUnit => 1) C δ (k+1)) ≤
      exactRun (singleCoreRows r h) (ss.length+1) ss delta0/(r:ℝ) := by
    rw [exactRun_sum_prefix,sum_div]
    exact sum_le_sum (fun k hk => single_core_ordinary_hit r h hr C δ ss hδ hcard ha0 hparam hden
      s A need hA hC hE k (mem_range.mp hk))
  linarith

end distortion
end NDCSGeneral
