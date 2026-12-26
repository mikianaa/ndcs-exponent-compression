import NDCSGeneral.RuleAlignedCount
import NDCSGeneral.Averaging
namespace NDCSGeneral
open NDCS Finset CertStep GridCert
open NDCS.ListProg

noncomputable def fullRuleCost (r : Rule ℕ) (k t d : ℕ) : Cost3 :=
  fun c b j => pos (2*(numberNat r.kind c b (if k∈r.centres then 1 else 0)
    (if k∈r.leaves then 1 else 0) j:ℝ)-t)/d

theorem fullRuleCost_nonneg (r : Rule ℕ) (k t d c b j : ℕ) :
    0≤fullRuleCost r k t d c b j := by
  unfold fullRuleCost NDCS.pos
  positivity

theorem tripled_rule_ex (a : ℕ → ℝ) (ha : ∀ i,0≤a i ∧ a i≤1)
    {ι : Type*} (B E : Finset ι) (need : ι → ℕ → Bool) (k t d : ℕ)
    (hB : Set.InjOn (previousKey need k) B)
    (hE : Set.InjOn (previousKey need k) E) (r : Rule ℕ) (hr : r.Distinct)
    (hp : ∀ l∈E,r.Permits (insert k (previousKey need k l))) :
    Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) k
      (fun v => pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        3*(∑ l∈E,alignInd (binaryDepth need) l k v))-t)) (fun _ => 0)/(d:ℝ) ≤
      bexp ((List.range k).map fun i => (a i,ruleRole r i)) (fullRuleCost r k t d) := by
  let f := fun v => pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        3*(∑ l∈E,alignInd (binaryDepth need) l k v))-t)
  let g := fun v => pos (2*(numberNat r.kind (roleSuccess (ruleRole r) .centre k v)
        (roleSuccess (ruleRole r) .leaf k v)
        (if k∈r.centres then 1 else 0) (if k∈r.leaves then 1 else 0)
        (roleSuccess (ruleRole r) .ord k v):ℝ)-t)
  have he : Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) k f (fun _ => 0) ≤
      Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) k g (fun _ => 0) := by
    apply binaryEx_mono a ha f g _ k _ (fun _ => Or.inl rfl)
    intro v hv
    unfold f g pos
    apply max_le_max _ le_rfl
    have h := aligned_tripled_rule_le B E need k v hv hB hE r hr hp
    linarith
  have hh := div_le_div_of_nonneg_right he (Nat.cast_nonneg d)
  change _ ≤ _ 
  refine hh.trans_eq ?_
  rw [div_eq_mul_inv,mul_comm,← binaryEx_smul]
  change Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) k
    (fun v => (d:ℝ)⁻¹*g v) (fun _ => 0) = _
  have he' : (fun v => (d:ℝ)⁻¹*g v)=fun v => fullRuleCost r k t d
      (roleSuccess (ruleRole r) .centre k v) (roleSuccess (ruleRole r) .leaf k v)
      (roleSuccess (ruleRole r) .ord k v) := by
    funext v
    unfold g fullRuleCost
    ring
  rw [he',binaryEx_roles]

theorem pos_jensen_three (t a b c e : ℝ) :
    pos (2*(a+b+c+e)-t) ≤ (pos (2*(a+3*b)-t)+
      pos (2*(a+3*c)-t)+pos (2*(a+3*e)-t))/3 := by
  unfold NDCS.pos
  have h1 := le_max_left (2*(a+3*b)-t) 0
  have h2 := le_max_left (2*(a+3*c)-t) 0
  have h3 := le_max_left (2*(a+3*e)-t) 0
  have z1 := le_max_right (2*(a+3*b)-t) 0
  have z2 := le_max_right (2*(a+3*c)-t) 0
  have z3 := le_max_right (2*(a+3*e)-t) 0
  exact max_le (by linarith) (by linarith)

/-- Jensen and the exact binary role law: reduce three separate extra lists
    to three one-rule costs. This is independent of the numerical DP. -/
theorem three_rule_ex (a : ℕ → ℝ) (ha : ∀ i,0≤a i ∧ a i≤1)
    {ι : Type*} (B E₁ E₂ E₃ : Finset ι) (need : ι → ℕ → Bool) (k t d : ℕ)
    (hB : Set.InjOn (previousKey need k) B)
    (hE₁ : Set.InjOn (previousKey need k) E₁)
    (hE₂ : Set.InjOn (previousKey need k) E₂)
    (hE₃ : Set.InjOn (previousKey need k) E₃)
    (r₁ r₂ r₃ : Rule ℕ) (hr₁ : r₁.Distinct) (hr₂ : r₂.Distinct) (hr₃ : r₃.Distinct)
    (hp₁ : ∀ l∈E₁,r₁.Permits (insert k (previousKey need k l)))
    (hp₂ : ∀ l∈E₂,r₂.Permits (insert k (previousKey need k l)))
    (hp₃ : ∀ l∈E₃,r₃.Permits (insert k (previousKey need k l))) :
    Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) k
      (fun v => pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        (∑ l∈E₁,alignInd (binaryDepth need) l k v)+
        (∑ l∈E₂,alignInd (binaryDepth need) l k v)+
        (∑ l∈E₃,alignInd (binaryDepth need) l k v))-t)) (fun _ => 0)/(d:ℝ) ≤
      (bexp ((List.range k).map fun i => (a i,ruleRole r₁ i)) (fullRuleCost r₁ k t d)+
        bexp ((List.range k).map fun i => (a i,ruleRole r₂ i)) (fullRuleCost r₂ k t d)+
        bexp ((List.range k).map fun i => (a i,ruleRole r₃ i)) (fullRuleCost r₃ k t d))/3 := by
  let f := fun v => pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        (∑ l∈E₁,alignInd (binaryDepth need) l k v)+
        (∑ l∈E₂,alignInd (binaryDepth need) l k v)+
        (∑ l∈E₃,alignInd (binaryDepth need) l k v))-t)
  let g (E : Finset ι) := fun v => pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        3*(∑ l∈E,alignInd (binaryDepth need) l k v))-t)
  have hpoint : ∀ v : ℕ → ℝ, BinaryVec v → f v≤(1/3:ℝ)*(g E₁ v+g E₂ v+g E₃ v) := by
    intro v hv
    unfold f g
    have h := pos_jensen_three (t:ℝ)
      (∑ l∈B,alignInd (binaryDepth need) l k v) (∑ l∈E₁,alignInd (binaryDepth need) l k v)
      (∑ l∈E₂,alignInd (binaryDepth need) l k v) (∑ l∈E₃,alignInd (binaryDepth need) l k v)
    linarith
  have hJ := binaryEx_mono a ha f (fun v => (1/3:ℝ)*(g E₁ v+g E₂ v+g E₃ v)) hpoint
    k (fun _ => 0) (fun _ => Or.inl rfl)
  rw [binaryEx_smul,binaryEx_add,binaryEx_add] at hJ
  have hh := div_le_div_of_nonneg_right hJ (Nat.cast_nonneg d)
  have h1 := tripled_rule_ex a ha B E₁ need k t d hB hE₁ r₁ hr₁ hp₁
  have h2 := tripled_rule_ex a ha B E₂ need k t d hB hE₂ r₂ hr₂ hp₂
  have h3 := tripled_rule_ex a ha B E₃ need k t d hB hE₃ r₃ hr₃ hp₃
  change _≤_
  refine hh.trans ?_
  rw [mul_div_assoc,add_div,add_div]
  change (1/3:ℝ)*(_+_+_)≤_
  dsimp [g]
  linarith

end NDCSGeneral
