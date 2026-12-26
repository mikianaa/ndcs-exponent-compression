/- General two-core numerical-to-distortion bridge, with explicit
   initial core charge and actual aligned support-count envelope. -/
import NDCSGeneral.RectangleChordLaw
namespace NDCSGeneral
open NDCS CertStep GridCert SquarefreeGrid Finset
section distortion
variable {Y : ℕ → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]
variable {ι : Type*}

theorem rectangle_ordinary_hit
    (two : Bool) (e₁ e₂ e₃ : ℕ → Bool)
    (C : (k : ℕ) → Space PUnit Y k → Finset (Y k))
    (δ : ℕ → ℝ) (ss : List Stage)
    (hδ : ∀ k, 0 ≤ δ k ∧ δ k ≤ 1/2) (hcard : ∀ k, 2 ≤ Fintype.card (Y k))
    (ha₁ : atomBound (Y:=Y) δ 0=1/2)
    (ha₂ : atomBound (Y:=Y) δ 1=1/3)
    (hparam : ∀ k < ss.length,
      (Fintype.card (Y (k+2)):ℝ)*δ (k+2) = (ss.getD k (0,2)).1/2 ∧
      atomBound (Y:=Y) δ (k+2) = 2/(ss.getD k (0,2)).2)
    (hden : ∀ s ∈ ss, 2≤s.2)
    (s : ℕ → Finset ι) (A : ℕ → ι → (i : ℕ) → Finset (Y i)) (need : ℕ → ι → ℕ → Bool)
    (hA : ∀ k l, l∈s k → ∀ i, need k l i=true → (A k l i).card≤1)
    (hC : ∀ k (x : Space PUnit Y (k+2)), ((C (k+2) x).card:ℝ)≤
      ∑ l ∈ s k, cyl (fun _ => 1) (A k l) (k+2) x)
    (hE : ∀ k < ss.length, ∀ v, BinaryVec v →
      ∑ l ∈ s k, alignInd (binaryDepth (need k)) l (k+2) v ≤ twoCoreBareEnvelope (rectW₁ two) 2 2 k (e₁ k) (e₂ k) (e₃ k) v)
    (k : ℕ) (hk : k<ss.length) :
    stageHit (fun _ : PUnit => 1) C δ (k+2) ≤
      selectedChord two (e₁ k) (e₂ k) (e₃ k) (ss.getD k (0,2)).1 (ss.getD k (0,2)).2
      (ss.length+1) (lawAfter (ss.take k) delta0)/60 := by
  let a := atomBound (Y:=Y) δ
  let t := (ss.getD k (0,2)).1
  let d := (ss.getD k (0,2)).2
  let f := fun v : ℕ → ℝ => ∑ l ∈ s k, alignInd (binaryDepth (need k)) l (k+2) v
  have hd : 0<d := by
    have hs : ss.getD k (0,2)∈ss := by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]; simp
    exact lt_of_lt_of_le (by decide : 0<2) (hden _ hs)
  have ha := atomBound_range (Y:=Y) δ hδ hcard
  have hp := hparam k hk
  have hv₀ : BinaryVec (fun _ => 0) := fun _ => Or.inl rfl
  let E := Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (k+2)
    (fun v => pos (2*f v-t)) (fun _ => 0)
  have he : E=2*Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (k+2)
      (fun v => pos (f v-(t:ℝ)/2)) (fun _ => 0) := by
    unfold E
    simp_rw [pos_double]
    exact binaryEx_smul a _ 2 _ _
  have hb : stageHit (fun _ : PUnit => 1) C δ (k+2) ≤ E/(d:ℝ) := by
    have hh := squarefree_stage_align (fun _ : PUnit => 1) C δ hδ hcard (fun _ => by norm_num)
      (k+2) (s k) (fun _ _ => 1) (A k) (need k)
      (by intro _ _; norm_num) (hA k) (hC k) (fun _ => 0)
    simp only [Fintype.sum_unique,one_mul,mul_one] at hh
    rw [hp.1,hp.2] at hh
    change stageHit (fun _ : PUnit => 1) C δ (k+2) ≤
      (2/(d:ℝ))*Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (k+2)
        (fun v => pos (f v-(t:ℝ)/2)) (fun _ => 0) at hh
    rw [he]
    convert hh using 1 <;> ring
  have hmono : E ≤ Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (k+2)
      (fun v => pos (2*twoCoreBareEnvelope (rectW₁ two) 2 2 k (e₁ k) (e₂ k) (e₃ k) v-(t:ℝ))) (fun _ => 0) := by
    unfold E
    apply binaryEx_mono a ha _ _ _ _ _ hv₀
    intro v hv
    unfold pos
    exact max_le_max (by have := hE k hk v hv; dsimp [f]; linarith) le_rfl
  have hcost := hb.trans (div_le_div_of_nonneg_right hmono (Nat.cast_nonneg d))
  rw [rectangle_bare_row_identity a two (e₁ k) (e₂ k) (e₃ k) k t d ha₁ ha₂ hd] at hcost
  have hcount : countLaw (fun i => a (i+2)) k = lawAfter (ss.take k) delta0 := by
    rw [← countLaw_eq_stages ss k hk.le]
    apply countLaw_congr_prefix
    intro i hi
    exact (hparam i (hi.trans hk)).2
  rw [hcount,rowsExact_extend (rectRows two (e₁ k) (e₂ k) (e₃ k)) t d k (ss.length+1) (by omega)
    (lawAfter (ss.take k) delta0) (by rw [← hcount]; exact countLaw_support _ _)] at hcost
  have hv : ∀ j,0≤lawAfter (ss.take k) delta0 j := lawAfter_nonneg _
    delta0 (fun s hs=>hden s (List.mem_of_mem_take hs)) (fun j=>by unfold delta0; split_ifs <;> norm_num)
  exact hcost.trans (div_le_div_of_nonneg_right (rect_rows_bound two (e₁ k) (e₂ k) (e₃ k) t d _ hd _ hv) (by norm_num))

theorem rectangle_distortion_contradiction
    (two : Bool) (e₁ e₂ e₃ : ℕ → Bool)
    (C : (k : ℕ) → Space PUnit Y k → Finset (Y k)) (δ : ℕ → ℝ) (ss : List Stage)
    (hδ : ∀ k, 0 ≤ δ k ∧ δ k ≤ 1/2) (hcard : ∀ k, 2 ≤ Fintype.card (Y k))
    (ha₁ : atomBound (Y:=Y) δ 0=1/2)
    (ha₂ : atomBound (Y:=Y) δ 1=1/3)
    (hparam : ∀ k < ss.length,
      (Fintype.card (Y (k+2)):ℝ)*δ (k+2) = (ss.getD k (0,2)).1/2 ∧
      atomBound (Y:=Y) δ (k+2) = 2/(ss.getD k (0,2)).2)
    (hden : ∀ s∈ss, 2≤s.2)
    (coreCharge : ℝ) (hcore : stageHit (fun _ : PUnit => 1) C δ 0 +
      stageHit (fun _ : PUnit => 1) C δ 1 ≤ coreCharge)
    (s : ℕ → Finset ι) (A : ℕ → ι → (i : ℕ) → Finset (Y i)) (need : ℕ → ι → ℕ → Bool)
    (hA : ∀ k l, l∈s k → ∀ i, need k l i=true → (A k l i).card≤1)
    (hC : ∀ k (x : Space PUnit Y (k+2)), ((C (k+2) x).card:ℝ)≤
      ∑ l ∈ s k, cyl (fun _ => 1) (A k l) (k+2) x)
    (hE : ∀ k<ss.length, ∀ v, BinaryVec v →
      ∑ l ∈ s k, alignInd (binaryDepth (need k)) l (k+2) v ≤ twoCoreBareEnvelope (rectW₁ two) 2 2 k (e₁ k) (e₂ k) (e₃ k) v)
    (hnum : coreCharge+(∑ k∈range ss.length,selectedChord two (e₁ k) (e₂ k) (e₃ k)
      (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (ss.length+1) (lawAfter (ss.take k) delta0)/60)<1)
    (hcov : ∀ x, ¬ Unc (fun _ : PUnit => True) C (ss.length+2) x) : False := by
  have hδ' : ∀ k, 0≤δ k ∧ δ k<1 := fun k => ⟨(hδ k).1,by linarith [(hδ k).2]⟩
  have hc : (1:ℝ) ≤ coreCharge+∑ k ∈ range ss.length, stageHit (fun _ : PUnit => 1) C δ (k+2) := by
    have hh := distortion_criterion (fun _ : PUnit => 1) (fun _ => True) C δ
      (fun _ => by norm_num) hδ' (ss.length+2) hcov
    have hu : uncMass (fun _ : PUnit => (1:ℝ)) (fun _ => True) C δ 0 = 1 := by
      simp [uncMass,Unc,mu,Space]
    rw [hu,sum_range_succ',sum_range_succ'] at hh
    simp only [Nat.zero_add] at hh
    linarith
  have hs : (∑ k∈range ss.length, stageHit (fun _ : PUnit => 1) C δ (k+2)) ≤
      (∑ k∈range ss.length,selectedChord two (e₁ k) (e₂ k) (e₃ k)
        (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (ss.length+1) (lawAfter (ss.take k) delta0)/60) := by
    exact sum_le_sum (fun k hk => rectangle_ordinary_hit two e₁ e₂ e₃ C δ ss hδ hcard ha₁ ha₂ hparam hden
      s A need hA hC hE k (mem_range.mp hk))
  linarith

end distortion
end NDCSGeneral
