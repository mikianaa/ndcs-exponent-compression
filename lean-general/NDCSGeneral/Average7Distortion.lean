/- Assemble the average7 comparison with the distortion criterion.
   This is an abstract theorem on two concrete digit families with their
   hit/cardinality and aligned-support envelopes. The remaining arithmetic
   CRT/source-modulus instantiation is kept separate. -/
import NDCSGeneral.Average7Alignment

namespace NDCSGeneral
open NDCS CertStep GridCert SquarefreeGrid Finset

section distortion
variable {Y : ℕ → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]
variable {ι : Type*}

/-- Aligned count at the k-th ordinary stage, after the core and k
    preceding ordinary coordinates have been exposed. -/
noncomputable def sliceAligned (s : Bool → ℕ → Finset ι)
    (need : Bool → ℕ → ι → ℕ → Bool) (side : Bool) (k : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ l ∈ s side k, alignInd (binaryDepth (need side k)) l (k+1) v

/-- Actual average hit at an ordinary stage is bounded by the appropriate
    exact grid row, with mass distribution from the preceding stages. -/
theorem average7_ordinary_hit
    (C : Bool → (k : ℕ) → Space PUnit Y k → Finset (Y k))
    (δ : ℕ → ℝ) (ss : List Stage)
    (hδ : ∀ k, 0 ≤ δ k ∧ δ k ≤ 1/2) (hcard : ∀ k, 2 ≤ Fintype.card (Y k))
    (ha0 : atomBound (Y:=Y) δ 0=1/4)
    (hparam : ∀ k < ss.length,
      (Fintype.card (Y (k+1)):ℝ)*δ (k+1) = (ss.getD k (0,2)).1/2 ∧
      atomBound (Y:=Y) δ (k+1) = 2/(ss.getD k (0,2)).2)
    (hden : ∀ s ∈ ss, 2 ≤ s.2)
    (s : Bool → ℕ → Finset ι)
    (A : Bool → ℕ → ι → (i : ℕ) → Finset (Y i))
    (need : Bool → ℕ → ι → ℕ → Bool)
    (hA : ∀ side k l, l ∈ s side k → ∀ i, need side k l i = true → (A side k l i).card ≤ 1)
    (hC : ∀ side k (x : Space PUnit Y (k+1)), ((C side (k+1) x).card:ℝ) ≤
      ∑ l ∈ s side k, cyl (fun _ => 1) (A side k l) (k+1) x)
    (hE : ∀ k < ss.length, ∀ v, BinaryVec v →
      sliceAligned s need false k v ≤ coreEnvelope 5 k v ∧
      sliceAligned s need true k v ≤ coreEnvelope 5 k v ∧
      sliceAligned s need false k v + sliceAligned s need true k v ≤
        coreEnvelope 3 k v + coreEnvelope 5 k v)
    (k : ℕ) (hk : k < ss.length) :
    (stageHit (fun _ : PUnit => 1) (C false) δ (k+1) +
      stageHit (fun _ : PUnit => 1) (C true) δ (k+1))/2 ≤
    rowsExactOn average7Rows (ss.getD k (0,2)).1 (ss.getD k (0,2)).2
      (range (ss.length+1)) (lawAfter (ss.take k) delta0)/8 := by
  let a := atomBound (Y:=Y) δ
  let t := (ss.getD k (0,2)).1
  let d := (ss.getD k (0,2)).2
  have hd : 0 < d := by
    have hs : ss.getD k (0,2) ∈ ss := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
      simp
    exact lt_of_lt_of_le (by decide : 0 < 2) (hden _ hs)
  have ha := atomBound_range (Y:=Y) δ hδ hcard
  have hp := hparam k hk
  have hv₀ : BinaryVec (fun _ => 0) := fun _ => Or.inl rfl
  let E (side : Bool) := Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (k+1)
    (fun v => pos (2*sliceAligned s need side k v-t)) (fun _ => 0)
  have he (side : Bool) : E side =
      2 * Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (k+1)
        (fun v => pos (sliceAligned s need side k v-(t:ℝ)/2)) (fun _ => 0) := by
    unfold E
    simp_rw [pos_double]
    exact binaryEx_smul a _ 2 _ _
  have hb (side : Bool) : stageHit (fun _ : PUnit => 1) (C side) δ (k+1) ≤ E side/(d:ℝ) := by
    have h := squarefree_stage_align (fun _ : PUnit => 1) (C side) δ hδ hcard (fun _ => by norm_num)
      (k+1) (s side k) (fun _ _ => 1) (A side k) (need side k)
      (by intro _ _; norm_num) (hA side k) (hC side k) (fun _ => 0)
    simp only [Fintype.sum_unique,one_mul,mul_one] at h
    rw [hp.1,hp.2] at h
    change stageHit (fun _ : PUnit => 1) (C side) δ (k+1) ≤
      (2/(d:ℝ)) * Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (k+1)
        (fun v => pos (sliceAligned s need side k v-(t:ℝ)/2)) (fun _ => 0) at h
    rw [he]
    convert h using 1 <;> ring
  have hsum := div_le_div_of_nonneg_right (add_le_add (hb false) (hb true)) (by norm_num : (0:ℝ) ≤ 2)
  have hs := average7_stage_grid_bound a ha ha0 k t d hd (sliceAligned s need false k)
    (sliceAligned s need true k) (fun _ => 0) hv₀ (hE k hk)
  change (E false+E true)/(2*(d:ℝ)) ≤ _ at hs
  have heq : (E false/(d:ℝ)+E true/(d:ℝ))/2 = (E false+E true)/(2*(d:ℝ)) := by ring
  rw [heq] at hsum
  have hcount : countLaw (fun i => a (i+1)) k = lawAfter (ss.take k) delta0 := by
    rw [← countLaw_eq_stages ss k hk.le]
    apply countLaw_congr_prefix
    intro i hi
    exact (hparam i (hi.trans hk)).2
  rw [← rowsExact_extend average7Rows t d k (ss.length+1) (by omega)
    (lawAfter (ss.take k) delta0) (by rw [← hcount]; exact countLaw_support _ _)]
  rw [← hcount]
  exact hsum.trans hs

/-- If the scalar average7 grid bound is below one, two covering slices
    satisfying the displayed stage support conditions cannot coexist. -/
theorem average7_distortion_contradiction
    (C : Bool → (k : ℕ) → Space PUnit Y k → Finset (Y k))
    (δ : ℕ → ℝ) (ss : List Stage)
    (hδ : ∀ k, 0 ≤ δ k ∧ δ k ≤ 1/2) (hcard : ∀ k, 2 ≤ Fintype.card (Y k))
    (ha0 : atomBound (Y:=Y) δ 0=1/4)
    (hparam : ∀ k < ss.length,
      (Fintype.card (Y (k+1)):ℝ)*δ (k+1) = (ss.getD k (0,2)).1/2 ∧
      atomBound (Y:=Y) δ (k+1) = 2/(ss.getD k (0,2)).2)
    (hden : ∀ s ∈ ss, 2 ≤ s.2)
    (hC0 : ∀ side x, C side 0 x = ∅)
    (s : Bool → ℕ → Finset ι)
    (A : Bool → ℕ → ι → (i : ℕ) → Finset (Y i))
    (need : Bool → ℕ → ι → ℕ → Bool)
    (hA : ∀ side k l, l ∈ s side k → ∀ i, need side k l i = true → (A side k l i).card ≤ 1)
    (hC : ∀ side k (x : Space PUnit Y (k+1)), ((C side (k+1) x).card:ℝ) ≤
      ∑ l ∈ s side k, cyl (fun _ => 1) (A side k l) (k+1) x)
    (hE : ∀ k < ss.length, ∀ v, BinaryVec v →
      sliceAligned s need false k v ≤ coreEnvelope 5 k v ∧
      sliceAligned s need true k v ≤ coreEnvelope 5 k v ∧
      sliceAligned s need false k v+sliceAligned s need true k v ≤
        coreEnvelope 3 k v+coreEnvelope 5 k v)
    (hnum : exactRun average7Rows (ss.length+1) ss delta0/8 < 1)
    (hcov : ∀ side x, ¬ Unc (fun _ : PUnit => True) (C side) (ss.length+1) x) :
    False := by
  have hδ' : ∀ k, 0 ≤ δ k ∧ δ k < 1 := fun k => ⟨(hδ k).1,by linarith [(hδ k).2]⟩
  have hc (side : Bool) : (1:ℝ) ≤ ∑ k ∈ range ss.length,
      stageHit (fun _ : PUnit => 1) (C side) δ (k+1) := by
    have h := distortion_criterion (fun _ : PUnit => 1) (fun _ => True) (C side) δ
      (fun _ => by norm_num) hδ' (ss.length+1) (hcov side)
    rw [sum_range_succ'] at h
    have hz : stageHit (fun _ : PUnit => 1) (C side) δ 0 = 0 := by
      unfold stageHit
      apply sum_eq_zero
      intro x _
      rw [hC0]
      unfold hit frac
      simp [max_eq_right (by linarith [(hδ 0).1] : -δ 0 ≤ 0)]
    rw [hz,add_zero] at h
    have hu : uncMass (fun _ : PUnit => (1:ℝ)) (fun _ => True) (C side) δ 0 = 1 := by
      simp [uncMass,Unc,mu,Space,spaceFintype]
    rwa [hu] at h
  have hs : (∑ k ∈ range ss.length,
      (stageHit (fun _ : PUnit => 1) (C false) δ (k+1) +
       stageHit (fun _ : PUnit => 1) (C true) δ (k+1))/2) ≤
        exactRun average7Rows (ss.length+1) ss delta0/8 := by
    rw [exactRun_sum_prefix,sum_div]
    apply sum_le_sum
    intro k hk
    exact average7_ordinary_hit C δ ss hδ hcard ha0 hparam hden s A need hA hC hE k (mem_range.mp hk)
  rw [← sum_div,sum_add_distrib] at hs
  linarith [hc false,hc true]

end distortion
end NDCSGeneral
