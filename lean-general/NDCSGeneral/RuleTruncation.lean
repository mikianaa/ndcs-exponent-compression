import NDCSGeneral.RuleTailBound
import NDCSGeneral.ThirdMomentTail
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
open NDCS.ListProg

theorem fullRuleCost_trunc_point (r : Rule ℕ) (k t d L c b j : ℕ)
    (hc : c≤1) (hd : 2≤d) :
    fullRuleCost r k t d c b j≤
      gCost r.kind (if k∈r.centres then 1 else 0) (if k∈r.leaves then 1 else 0)
        0 t d L c b j + 4*(8:ℝ)^(c+b+j)/4^L := by
  let N := numberNat r.kind c b (if k∈r.centres then 1 else 0)
    (if k∈r.leaves then 1 else 0) j
  have hN : (N:ℝ)≤4*(2:ℝ)^(c+b+j) := by
    exact_mod_cast numberNat_le_four r.kind c b _ _ j hc
  have hdR : (2:ℝ)≤d := by exact_mod_cast hd
  have hd0 : (0:ℝ)<d := by linarith
  unfold fullRuleCost gCost
  change pos (2*(N:ℝ)-t)/d≤_ 
  by_cases h : c+b+j<L
  · simp only [h,if_true,mul_zero,Nat.sub_zero]
    have hh : pos (2*(N:ℝ)-t)≤((2*N-t:ℕ):ℝ) := by
      unfold NDCS.pos
      by_cases ht : t≤2*N
      · rw [Nat.cast_sub ht]; push_cast
        apply max_le (by linarith)
        exact_mod_cast (Nat.zero_le (2*N-t))
      · have ht' : ((2*N:ℕ):ℝ)≤t := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge ht))
        rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge ht))]
        push_cast at ht' ⊢
        exact max_le (by linarith) le_rfl
    have he := div_le_div_of_nonneg_right hh hd0.le
    exact he.trans (le_add_of_nonneg_right (by positivity))
  · simp only [h,if_false,zero_add]
    have hp : (4:ℝ)^L≤4^(c+b+j) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hq : pos (2*(N:ℝ)-t)≤2*N := by
      unfold NDCS.pos
      exact max_le (by have hh : (0:ℝ)≤t := Nat.cast_nonneg _; linarith) (by positivity)
    have hq' : pos (2*(N:ℝ)-t)/d≤N := by
      apply (div_le_iff₀ hd0).mpr
      have hh := mul_le_mul_of_nonneg_left hdR (Nat.cast_nonneg N)
      linarith
    refine hq'.trans (hN.trans ?_)
    apply (le_div_iff₀ (by positivity : (0:ℝ)<4^L)).mpr
    calc 4*(2:ℝ)^(c+b+j)*4^L ≤ 4*2^(c+b+j)*4^(c+b+j) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 4*8^(c+b+j) := by rw [mul_assoc,← mul_pow]; norm_num

theorem fullRuleCost_trunc_expect (a : ℕ → ℝ) (ha : ∀ i,0≤a i ∧ a i≤1)
    (r : Rule ℕ) (k t d L : ℕ) (ρ : ℕ → Role) (hd : 2≤d)
    (hc : ∀ v,roleSuccess ρ .centre k v≤1) :
    bexp ((List.range k).map fun i => (a i,ρ i)) (fullRuleCost r k t d)≤
      bexp ((List.range k).map fun i => (a i,ρ i))
        (gCost r.kind (if k∈r.centres then 1 else 0) (if k∈r.leaves then 1 else 0) 0 t d L)
        + (∑ j∈range (k+1), countLaw a k j * (8:ℝ)^j)*4/4^L := by
  let f := fun v => fullRuleCost r k t d (roleSuccess ρ .centre k v)
    (roleSuccess ρ .leaf k v) (roleSuccess ρ .ord k v)
  let g := fun v => gCost r.kind (if k∈r.centres then 1 else 0)
    (if k∈r.leaves then 1 else 0) 0 t d L (roleSuccess ρ .centre k v)
    (roleSuccess ρ .leaf k v) (roleSuccess ρ .ord k v)
  let z := fun v => (4/4^L:ℝ)*8^successCount k v
  have h := binaryEx_mono a ha f (fun v => g v+z v) (fun v _ => by
    have hh := fullRuleCost_trunc_point r k t d L (roleSuccess ρ .centre k v) (roleSuccess ρ .leaf k v) (roleSuccess ρ .ord k v) (hc v) hd
    rw [roleSuccess_total] at hh
    unfold f g z
    calc _ ≤ _ := hh
         _ = _ := by ring) k (fun _ => 0) (fun _ => Or.inl rfl)
  rw [binaryEx_add] at h
  change _≤_ at h
  unfold f g z at h
  rw [binaryEx_roles,binaryEx_roles,binaryEx_smul,binaryEx_count] at h
  convert h using 1 <;> ring

end NDCSGeneral
