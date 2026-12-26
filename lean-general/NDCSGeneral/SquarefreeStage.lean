/- Connect actual squarefree digit hits in the upstream distortion measure
   to the independently aligned Bernoulli cylinder expectation. -/
import NDCSGeneral.SquarefreeAlignment
import NDCS.Stage

namespace NDCSGeneral
open NDCS Finset CertStep

/-- Squarefree classes hit at most one digit each; the cardinality of the
    union of their hit digits is bounded by their active-index count. -/
theorem singleton_union_bound {Y : Type*} [DecidableEq Y] {ι : Type*}
    (C : Finset Y) (s : Finset ι) (A : ι → Finset Y)
    (hA : ∀ i ∈ s, (A i).card ≤ 1) (hC : C ⊆ s.biUnion A) :
    C.card ≤ s.card := by
  calc C.card ≤ (s.biUnion A).card := card_le_card hC
    _ ≤ ∑ i ∈ s, (A i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ s, (1:ℕ) := sum_le_sum hA
    _ = s.card := by simp

/-- Algebraic form of the hit upper bound, with δ a relative threshold. -/
theorem hit_count_le {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (δ F : ℝ) (hδ : δ < 1) (C : Finset Y) (hC : (C.card:ℝ) ≤ F) :
    hit δ C ≤ (1/((Fintype.card Y:ℝ)*(1-δ))) *
      pos (F-(Fintype.card Y:ℝ)*δ) := by
  have hq : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have h := hit_le δ hδ C (F/(Fintype.card Y:ℝ))
    (by unfold frac; exact div_le_div_of_nonneg_right hC hq.le)
  refine h.trans_eq ?_
  have he : F/(Fintype.card Y:ℝ)-δ =
      (F-(Fintype.card Y:ℝ)*δ)/(Fintype.card Y:ℝ) := by field_simp
  rw [he]
  unfold pos
  rcases le_total (F-(Fintype.card Y:ℝ)*δ) 0 with hh | hh
  · rw [max_eq_right hh,max_eq_right (div_nonpos_of_nonpos_of_nonneg hh hq.le)]
    ring
  · rw [max_eq_left hh,max_eq_left (div_nonneg hh hq.le)]
    field_simp

section chain
variable {Ω₀ : Type} [Fintype Ω₀] {Y : ℕ → Type}
  [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]

/-- Atom bound at each squarefree stage; thresholds at most 1/2 and at
    least two available digits ensure the Bernoulli parameters are valid. -/
noncomputable def atomBound (δ : ℕ → ℝ) (k : ℕ) : ℝ :=
  1/((Fintype.card (Y k):ℝ)*(1-δ k))

theorem atomBound_range (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k ∧ δ k ≤ 1/2)
    (hcard : ∀ k, 2 ≤ Fintype.card (Y k)) (k : ℕ) :
    0 ≤ atomBound (Y:=Y) δ k ∧ atomBound (Y:=Y) δ k ≤ 1 := by
  have hδ0 := (hδ k).1
  have hδ1 := (hδ k).2
  have hq : (2:ℝ) ≤ Fintype.card (Y k) := by exact_mod_cast hcard k
  have hd : (0:ℝ) < (Fintype.card (Y k):ℝ)*(1-δ k) := mul_pos (by linarith) (by linarith)
  unfold atomBound
  refine ⟨by positivity, (div_le_one hd).2 ?_⟩
  nlinarith

/-- Expected hit of an actual squarefree stage is bounded by the cost of
    the independently aligned matching-index count. The sole stage-specific
    assumptions are an upper bound on the number of hit digits, and
    at most one required digit per preceding coordinate. -/
theorem squarefree_stage_align {ι : Type*}
    (μ₀ : Ω₀ → ℝ) (C : (k : ℕ) → Space Ω₀ Y k → Finset (Y k))
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k ∧ δ k ≤ 1/2)
    (hcard : ∀ k, 2 ≤ Fintype.card (Y k)) (hμ₀ : ∀ x, 0 ≤ μ₀ x)
    (K : ℕ) (s : Finset ι) (core : ι → Ω₀ → ℝ)
    (A : ι → (i : ℕ) → Finset (Y i)) (need : ι → ℕ → Bool)
    (hcore : ∀ l x, 0 ≤ core l x)
    (hA : ∀ l ∈ s, ∀ i, need l i = true → (A l i).card ≤ 1)
    (hC : ∀ x : Space Ω₀ Y K, ((C K x).card:ℝ) ≤
      ∑ l ∈ s, cyl (core l) (A l) K x) (v₀ : ℕ → ℝ) :
    stageHit μ₀ C δ K ≤ atomBound (Y:=Y) δ K *
      ∑ x, μ₀ x * Ex (fun i b => binPt (atomBound (Y:=Y) δ i) b)
        (fun _ => 2) (fun _ b => (b:ℝ)) K
        (fun v => pos (∑ l ∈ s, alignInd (binaryDepth need) l K v * core l x -
          (Fintype.card (Y K):ℝ)*δ K)) v₀ := by
  have hδ' : ∀ k, 0 ≤ δ k ∧ δ k < 1 := fun k => ⟨(hδ k).1,by linarith [(hδ k).2]⟩
  let m := mu μ₀ C δ
  let κ : (k : ℕ) → Space Ω₀ Y k → Y k → ℝ := fun k x => weight (δ k) (C k x)
  let a := atomBound (Y:=Y) δ
  have ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1 := atomBound_range δ hδ hcard
  have halign := squarefree_alignment_chain m κ a s core A need ((Fintype.card (Y K):ℝ)*δ K)
    hμ₀ (fun _ _ _ => rfl)
    (fun k x y => weight_nonneg _ _ (hδ' k).1 (hδ' k).2 y)
    (fun k x => sum_weight _ _ (hδ' k).1 (hδ' k).2)
    ha (fun k x y => weight_le _ _ (hδ' k).1 (hδ' k).2 y)
    hcore hA K ({PUnit.unit} : Finset PUnit) (fun _ => 1) (fun _ _ => 1)
    (by intro _ _; norm_num) (by intro _ _ _ _; norm_num) v₀
  simp only [sum_singleton,one_mul] at halign
  unfold stageHit
  calc ∑ x, mu μ₀ C δ K x * hit (δ K) (C K x)
      ≤ ∑ x, mu μ₀ C δ K x * (a K *
          pos (∑ l ∈ s, cyl (core l) (A l) K x-(Fintype.card (Y K):ℝ)*δ K)) := by
          apply sum_le_sum
          intro x _
          exact mul_le_mul_of_nonneg_left (hit_count_le (δ K) _ (hδ' K).2 _ (hC x))
            (mu_nonneg μ₀ C δ hμ₀ hδ' K x)
    _ = a K * ∑ x, m K x * pos (∑ l ∈ s, cyl (core l) (A l) K x-(Fintype.card (Y K):ℝ)*δ K) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro x _
          dsimp [m]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left halign (ha K).1

end chain
end NDCSGeneral
