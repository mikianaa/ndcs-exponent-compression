/- Reuse upstream six-rule counting and role exchange in the squarefree law.
   The stage list here consists of explicit binary probabilities. -/
import NDCS.ListProgSound
import NDCSGeneral.SquarefreeStage
import NDCSGeneral.BinaryCoreLaw
import NDCSGeneral.ShortRules

namespace NDCSGeneral
open NDCS Finset CertStep GridCert
open NDCS.ListProg

noncomputable def ruleRole (r : Rule ℕ) (i : ℕ) : Role :=
  if i∈r.centres then .centre else if i∈r.leaves then .leaf else .ord

noncomputable def roleSuccess (ρ : ℕ → Role) (b : Role) (K : ℕ) (v : ℕ → ℝ) : ℕ :=
  ((range K).filter (fun i => ρ i=b ∧ 1≤v i)).card

theorem roleSuccess_zero (ρ : ℕ → Role) (b : Role) (v : ℕ → ℝ) :
    roleSuccess ρ b 0 v=0 := by simp [roleSuccess]

theorem roleSuccess_eq_sum (ρ : ℕ → Role) (b : Role) (K : ℕ) (v : ℕ → ℝ) :
    roleSuccess ρ b K v=∑ i∈range K, if ρ i=b ∧ 1≤v i then 1 else 0 := by
  classical
  unfold roleSuccess
  rw [← sum_filter]
  simp

theorem roleSuccess_prepend (ρ : ℕ → Role) (b : Role) (K x : ℕ) (v : ℕ → ℝ) (hx : x<2) :
    roleSuccess ρ b (K+1) (prepend (x:ℝ) v)=
      roleSuccess (fun i => ρ (i+1)) b K v+(if ρ 0=b then x else 0) := by
  classical
  simp only [roleSuccess_eq_sum,sum_range_succ']
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
  · norm_num [prepend]
    exact (roleSuccess_eq_sum (fun i => ρ (i+1)) b K v).symm
  · simp [prepend]
    exact (roleSuccess_eq_sum (fun i => ρ (i+1)) b K v).symm

/-- The binary alignment expectation is exactly upstream's three-role
    expectation, with the binary atom probabilities. -/
theorem binaryEx_roles (a : ℕ → ℝ) (ρ : ℕ → Role) :
    ∀ (K : ℕ) (g : Cost3) (v : ℕ → ℝ),
      Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) K
        (fun w => g (roleSuccess ρ .centre K w) (roleSuccess ρ .leaf K w) (roleSuccess ρ .ord K w)) v =
      bexp ((List.range K).map fun i => (a i,ρ i)) g := by
  intro K
  induction K generalizing a ρ with
  | zero => intro g v; simp [Ex,roleSuccess,bexp]
  | succ K ih =>
    intro g v
    rw [binaryEx_shift]
    have hfun (x : ℕ) (hx : x<2) :
        (fun w : ℕ → ℝ => g (roleSuccess ρ .centre (K+1) (prepend (x:ℝ) w))
          (roleSuccess ρ .leaf (K+1) (prepend (x:ℝ) w))
          (roleSuccess ρ .ord (K+1) (prepend (x:ℝ) w))) =
        (fun w => (if x=0 then g else (ρ 0).shift g)
          (roleSuccess (fun i => ρ (i+1)) .centre K w)
          (roleSuccess (fun i => ρ (i+1)) .leaf K w)
          (roleSuccess (fun i => ρ (i+1)) .ord K w)) := by
      funext w
      rw [roleSuccess_prepend _ _ _ _ _ hx,roleSuccess_prepend _ _ _ _ _ hx,roleSuccess_prepend _ _ _ _ _ hx]
      rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
      · simp
      · cases h : ρ 0 <;> simp [h,Role.shift]
    rw [sum_range_succ',sum_range_succ',sum_range_zero,zero_add]
    rw [hfun 0 (by decide),hfun 1 (by decide)]
    simp only [if_pos rfl,show (1:ℕ)≠0 by decide,if_false]
    rw [ih,ih]
    have hlist : (List.range (K+1)).map (fun i => (a i,ρ i)) =
        (a 0,ρ 0)::(List.range K).map (fun i => (a (i+1),ρ (i+1))) := by
      rw [List.range_succ_eq_map,List.map_cons,List.map_map]
      rfl
    rw [hlist,bexp_cons]
    simp [binPt]
    ring

end NDCSGeneral
