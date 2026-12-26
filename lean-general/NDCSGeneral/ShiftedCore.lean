/- Stage-dependent removal of absent bare core supports. -/
import NDCSGeneral.BarePrices

namespace NDCSGeneral
open NDCS CertStep GridCert SquarefreeGrid Finset

def shiftedCoreRows (r h w : ℕ) : List Row := [⟨r-1,1,0⟩,⟨1,h,w⟩]

noncomputable def shiftedCoreEnvelope (h w K : ℕ) (v : ℕ → ℝ) : ℝ :=
  coreEnvelope h K v-if 1≤v 0 then (w:ℝ) else 0

theorem shifted_core_count_envelope {ι : Type*}
    (s : Finset ι) (need : ι → ℕ → Bool) (k m w : ℕ) (hw : w≤m)
    (hb : ∀ S, S⊆range k → supportMultiplicity s need k false S ≤ 1)
    (hc : ∀ S, S⊆range k → supportMultiplicity s need k true S ≤ m)
    (hbare : supportMultiplicity s need k true ∅ ≤ m-w)
    (v : ℕ → ℝ) (hv : BinaryVec v) :
    ∑ l ∈ s, alignInd (binaryDepth need) l (k+1) v ≤ shiftedCoreEnvelope (m+1) w k v := by
  classical
  let T := successfulOrdinary k v
  have hT : T⊆range k := filter_subset _ _
  have h1 : (∑ S ∈ T.powerset, supportMultiplicity s need k false S) ≤ 2^T.card := by
    calc _ ≤ ∑ _S ∈ T.powerset, (1:ℕ) := sum_le_sum (fun S h => hb S ((mem_powerset.mp h).trans hT))
      _ = _ := by simp [card_powerset]
  have hem : (∅ : Finset ℕ)∈T.powerset := by simp
  have h2 : (∑ S ∈ T.powerset, supportMultiplicity s need k true S)+w ≤ m*2^T.card := by
    have hh : (∑ S ∈ T.powerset.erase ∅, supportMultiplicity s need k true S) ≤ m*(2^T.card-1) := by
      calc _ ≤ ∑ _S ∈ T.powerset.erase ∅, m :=
          sum_le_sum (fun S h => hc S ((mem_powerset.mp (mem_erase.mp h).2).trans hT))
        _ = _ := by rw [sum_const,card_erase_of_mem hem,card_powerset]; simp [Nat.mul_comm]
    rw [← sum_erase_add _ _ hem]
    have hpow : 0<2^T.card := by positivity
    have hm : m*(2^T.card-1)+m=m*2^T.card := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  have h := aligned_count_le_multiplicities s need k v hv
  unfold shiftedCoreEnvelope coreEnvelope
  rw [← successfulOrdinary_card]
  by_cases h0 : 1≤v 0
  · simp only [h0,if_true,decide_true] at h ⊢
    have hh : (↑(∑ S ∈ T.powerset, supportMultiplicity s need k false S):ℝ) +
        (↑(∑ S ∈ T.powerset, supportMultiplicity s need k true S):ℝ) + w ≤
        (↑(2^T.card+m*2^T.card:ℕ):ℝ) := by exact_mod_cast (by omega : (∑ S ∈ T.powerset, supportMultiplicity s need k false S)+(∑ S ∈ T.powerset, supportMultiplicity s need k true S)+w≤2^T.card+m*2^T.card)
    push_cast at hh ⊢
    have he : (2:ℝ)^T.card+(m:ℝ)*2^T.card = (m+1:ℝ)*2^T.card := by ring
    rw [he] at hh
    dsimp [T] at hh
    push_cast at h
    linarith
  · simp [h0,T] at h ⊢
    exact h.trans (by exact_mod_cast h1)

theorem shifted_core_row_identity (a : ℕ → ℝ) (r h w K t d : ℕ)
    (hr : 2≤r) (ha0 : a 0=1/(r:ℝ)) (hd : 0<d) (v₀ : ℕ → ℝ) :
    Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+1)
      (fun v => pos (2*shiftedCoreEnvelope h w K v-(t:ℝ))) v₀/(d:ℝ) =
      rowsExactOn (shiftedCoreRows r h w) t d (range (K+1)) (countLaw (fun i => a (i+1)) K)/(r:ℝ) := by
  have he := binaryEx_core_count a K (fun b j => pos (2*(if b then (h:ℝ) else 1)*2^j-t-2*(if b then (w:ℝ) else 0))) v₀
  have hx : Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+1)
      (fun v => pos (2*shiftedCoreEnvelope h w K v-(t:ℝ))) v₀ =
      (1-a 0)*(∑ j ∈ range (K+1), countLaw (fun i => a (i+1)) K j * pos (2*(2:ℝ)^j-t)) +
      a 0*(∑ j ∈ range (K+1), countLaw (fun i => a (i+1)) K j * pos (2*(h:ℝ)*2^j-t-2*w)) := by
    have hfun : (fun v : ℕ → ℝ => pos (2*shiftedCoreEnvelope h w K v-(t:ℝ))) =
        (fun v => pos (2*(if decide (1≤v 0) then (h:ℝ) else 1)*2^successCount K (shiftVec v)-t-
          2*(if decide (1≤v 0) then (w:ℝ) else 0))) := by
      funext v
      unfold shiftedCoreEnvelope coreEnvelope
      simp only [decide_eq_true_eq]
      congr 1
      split_ifs <;> ring
    rw [hfun]
    simpa only [Bool.false_eq_true,if_false,if_true,mul_one,mul_assoc,mul_zero,sub_zero] using he
  rw [hx,ha0]
  simp only [rowsExactOn,shiftedCoreRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,rowPhi,Nat.cast_ofNat,Nat.cast_zero,mul_one,mul_zero,sub_zero, Nat.cast_sub (by omega : 1≤r)]
  simp_rw [← mul_div_assoc,← sum_div]
  have hr0 : (r:ℝ)≠0 := by exact_mod_cast (by omega : r≠0)
  have hd0 : (d:ℝ)≠0 := by exact_mod_cast (by omega : d≠0)
  field_simp
  ring


section distortion
variable {Y : ℕ → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]
variable {ι : Type*}

theorem shifted_core_ordinary_hit
    (r h : ℕ) (w : ℕ → ℕ) (hr : 2≤r)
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
      ∑ l ∈ s k, alignInd (binaryDepth (need k)) l (k+1) v ≤ shiftedCoreEnvelope h (w k) k v)
    (k : ℕ) (hk : k<ss.length) :
    stageHit (fun _ : PUnit => 1) C δ (k+1) ≤
      rowsExactOn (shiftedCoreRows r h (w k)) (ss.getD k (0,2)).1 (ss.getD k (0,2)).2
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
      (fun v => pos (2*shiftedCoreEnvelope h (w k) k v-(t:ℝ))) (fun _ => 0) := by
    unfold E
    apply binaryEx_mono a ha _ _ _ _ _ hv₀
    intro v hv
    unfold pos
    exact max_le_max (by have := hE k hk v hv; dsimp [f]; linarith) le_rfl
  have hcost := hb.trans (div_le_div_of_nonneg_right hmono (Nat.cast_nonneg d))
  rw [shifted_core_row_identity a r h (w k) k t d hr ha0 hd] at hcost
  have hcount : countLaw (fun i => a (i+1)) k = lawAfter (ss.take k) delta0 := by
    rw [← countLaw_eq_stages ss k hk.le]
    apply countLaw_congr_prefix
    intro i hi
    exact (hparam i (hi.trans hk)).2
  rw [← rowsExact_extend (shiftedCoreRows r h (w k)) t d k (ss.length+1) (by omega)
    (lawAfter (ss.take k) delta0) (by rw [← hcount]; exact countLaw_support _ _),← hcount]
  exact hcost

theorem shifted_core_distortion_contradiction
    (r h : ℕ) (w : ℕ → ℕ) (hr : 2≤r)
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
      ∑ l ∈ s k, alignInd (binaryDepth (need k)) l (k+1) v ≤ shiftedCoreEnvelope h (w k) k v)
    (hnum : (∑ k ∈ range ss.length,
      rowsExactOn (shiftedCoreRows r h (w k)) (ss.getD k (0,2)).1 (ss.getD k (0,2)).2
        (range (ss.length+1)) (lawAfter (ss.take k) delta0)/(r:ℝ))<1)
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
      (∑ k ∈ range ss.length, rowsExactOn (shiftedCoreRows r h (w k))
        (ss.getD k (0,2)).1 (ss.getD k (0,2)).2
        (range (ss.length+1)) (lawAfter (ss.take k) delta0)/(r:ℝ)) := by
    exact sum_le_sum (fun k hk => shifted_core_ordinary_hit r h w hr C δ ss hδ hcard ha0 hparam hden
      s A need hA hC hE k (mem_range.mp hk))
  linarith

end distortion
end NDCSGeneral
