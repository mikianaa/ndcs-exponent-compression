/- From the paired pointwise envelopes to the exact average7 grid row
   cost. This connects the structural count and numerical certificates
   through the independent Bernoulli comparison. -/
import NDCSGeneral.BinaryCoreLaw
import NDCSGeneral.SquarefreeStage

namespace NDCSGeneral
open NDCS CertStep GridCert Finset SquarefreeGrid

noncomputable def coreEnvelope (h K : ℕ) (v : ℕ → ℝ) : ℝ :=
  (if decide (1 ≤ v 0) then (h:ℝ) else 1) * 2 ^ successCount K (shiftVec v)

def average7Rows : List Row := [⟨6,1,0⟩,⟨1,3,0⟩,⟨1,5,0⟩]

/-- Pointwise paired count comparison integrates against the same independent
    Bernoulli law on both slices, without requiring the original slice
    measures themselves to be coupled. -/
theorem average7_ex_compare (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (K : ℕ) (t : ℝ) (f₁ f₂ : (ℕ → ℝ) → ℝ) (v₀ : ℕ → ℝ) (hv₀ : BinaryVec v₀)
    (h : ∀ v, BinaryVec v → f₁ v ≤ coreEnvelope 5 K v ∧ f₂ v ≤ coreEnvelope 5 K v ∧
      f₁ v+f₂ v ≤ coreEnvelope 3 K v+coreEnvelope 5 K v) :
    Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+1)
      (fun v => pos (2*f₁ v-t)) v₀ +
    Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+1)
      (fun v => pos (2*f₂ v-t)) v₀ ≤
    Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+1)
      (fun v => pos (2*coreEnvelope 3 K v-t)) v₀ +
    Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+1)
      (fun v => pos (2*coreEnvelope 5 K v-t)) v₀ := by
  rw [← binaryEx_add,← binaryEx_add]
  apply binaryEx_mono a ha _ _ _ _ _ hv₀
  intro v hv
  obtain ⟨h1,h2,hs⟩ := h v hv
  have hlo : coreEnvelope 3 K v ≤ coreEnvelope 5 K v := by
    unfold coreEnvelope
    split_ifs <;> (apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hh := hinge_two_endpoint (t:=t) (lo:=2*coreEnvelope 3 K v)
    (hi:=2*coreEnvelope 5 K v) (x:=2*f₁ v) (y:=2*f₂ v)
    (by linarith) (by linarith) (by linarith) (by linarith)
  exact hh

/-- The two envelope expectations are exactly the three-row normalized
    average7 stage charge. The centre has four available digits, so its
    aligned success probability is 1/4. -/
theorem average7_row_identity (a : ℕ → ℝ) (ha0 : a 0=1/4)
    (K t d : ℕ) (hd : 0 < d) (v₀ : ℕ → ℝ) :
    (Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+1)
      (fun v => pos (2*coreEnvelope 3 K v-t)) v₀ +
    Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+1)
      (fun v => pos (2*coreEnvelope 5 K v-t)) v₀)/(2*(d:ℝ)) =
      rowsExactOn average7Rows t d (range (K+1)) (countLaw (fun i => a (i+1)) K)/8 := by
  have he (h : ℕ) : Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+1)
      (fun v => pos (2*coreEnvelope h K v-t)) v₀ =
      (1-a 0)*(∑ j ∈ range (K+1), countLaw (fun i => a (i+1)) K j * pos (2*(2:ℝ)^j-t)) +
      a 0*(∑ j ∈ range (K+1), countLaw (fun i => a (i+1)) K j * pos (2*(h:ℝ)*2^j-t)) := by
    have h := binaryEx_core_count a K (fun b j => pos (2*(if b then (h:ℝ) else 1)*2^j-t)) v₀
    simpa only [coreEnvelope, Bool.false_eq_true, if_false, if_true, mul_one, mul_assoc] using h
  rw [he,he,ha0]
  simp only [rowsExactOn,average7Rows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,rowPhi,Nat.cast_ofNat,Nat.cast_zero,mul_one, mul_zero,sub_zero]
  simp_rw [← mul_div_assoc, ← sum_div]
  ring

/-- The average of the two stage comparison bounds is no more than the
    certified exact grid row cost. -/
theorem average7_stage_grid_bound (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (ha0 : a 0=1/4) (K t d : ℕ) (hd : 0 < d)
    (f₁ f₂ : (ℕ → ℝ) → ℝ) (v₀ : ℕ → ℝ) (hv₀ : BinaryVec v₀)
    (h : ∀ v, BinaryVec v → f₁ v ≤ coreEnvelope 5 K v ∧ f₂ v ≤ coreEnvelope 5 K v ∧
      f₁ v+f₂ v ≤ coreEnvelope 3 K v+coreEnvelope 5 K v) :
    (Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+1)
      (fun v => pos (2*f₁ v-t)) v₀ +
    Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+1)
      (fun v => pos (2*f₂ v-t)) v₀)/(2*(d:ℝ)) ≤
      rowsExactOn average7Rows t d (range (K+1)) (countLaw (fun i => a (i+1)) K)/8 := by
  rw [← average7_row_identity a ha0 K t d hd v₀]
  exact div_le_div_of_nonneg_right (average7_ex_compare a ha K t f₁ f₂ v₀ hv₀ h) (by positivity)

end NDCSGeneral
