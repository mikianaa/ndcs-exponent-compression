import NDCSGeneral.RuleStageBound
import NDCSGeneral.BinaryRuleRun
import NDCSGeneral.BinaryCountLaw
import NDCSGeneral.SublistNumeric
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
open NDCS.ListProg

theorem numberNat_le_four (kind : RuleKind) (c b x y j : ℕ) (hc : c≤1) :
    numberNat kind c b x y j≤4*2^(c+b+j) := by
  rw [numberNat_eq _ _ _ _ _ _ hc]
  have h : (∑ u∈range (c+1), ∑ v∈range (b+1),
      c.choose u * b.choose v * ∑ i∈range (j+1), j.choose i * Rind kind (u+x) (v+y) (1+u+v+i))
      ≤ 2^(c+b+j) := by
    calc _ ≤ ∑ u∈range (c+1), ∑ v∈range (b+1), c.choose u*b.choose v*∑ i∈range (j+1),j.choose i := by
            apply sum_le_sum
            intro u hu
            apply sum_le_sum
            intro v hv
            apply Nat.mul_le_mul_left
            apply sum_le_sum
            intro i hi
            unfold Rind
            split_ifs <;> simp
      _ = 2^(c+b+j) := by
        simp_rw [Nat.sum_range_choose]
        simp_rw [mul_assoc,← mul_sum]
        simp_rw [← sum_mul,Nat.sum_range_choose]
        rw [pow_add,pow_add]
        ring
  rw [show j+c+b=c+b+j by omega]
  have h' : cnt kind c b j x y≤2^(c+b+j) := by
    unfold cnt S3
    simpa only [mul_sum,mul_assoc] using h
  omega

theorem roleSuccess_total (ρ : ℕ → Role) (k : ℕ) (v : ℕ → ℝ) :
    roleSuccess ρ .centre k v+roleSuccess ρ .leaf k v+roleSuccess ρ .ord k v=successCount k v := by
  classical
  simp only [roleSuccess_eq_sum,← sum_add_distrib]
  unfold successCount
  have h : ((range k).filter (fun i => 1≤v i)).card=∑ i∈range k,if 1≤v i then 1 else 0 := by
    rw [← sum_filter]; simp
  rw [h]
  apply sum_congr rfl
  intro i hi
  cases hρ : ρ i <;> by_cases hv : 1≤v i <;> simp [hρ,hv]

def uniformRuleRows : List Row := [⟨1,4,0⟩]

theorem fullRuleCost_le_uniform (r : Rule ℕ) (k t d : ℕ) (ρ : ℕ → Role) (v : ℕ → ℝ) (hc : roleSuccess ρ .centre k v≤1) :
    fullRuleCost r k t d (roleSuccess ρ .centre k v) (roleSuccess ρ .leaf k v)
      (roleSuccess ρ .ord k v)≤pointRowCost uniformRuleRows t d (successCount k v) := by
  unfold fullRuleCost pointRowCost uniformRuleRows rowPhi
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.cast_one,one_mul,
    Nat.cast_ofNat,Nat.cast_zero,mul_zero,sub_zero]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold NDCS.pos
  apply max_le_max _ le_rfl
  have h := numberNat_le_four r.kind (roleSuccess ρ .centre k v) (roleSuccess ρ .leaf k v)
    (if k∈r.centres then 1 else 0) (if k∈r.leaves then 1 else 0) (roleSuccess ρ .ord k v) hc
  rw [roleSuccess_total] at h
  have hh : (numberNat r.kind (roleSuccess ρ .centre k v) (roleSuccess ρ .leaf k v)
    (if k∈r.centres then 1 else 0) (if k∈r.leaves then 1 else 0) (roleSuccess ρ .ord k v):ℝ)≤4*(2:ℝ)^successCount k v := by exact_mod_cast h
  linarith

theorem fullRuleCost_expect_le (a : ℕ → ℝ) (ha : ∀ i,0≤a i ∧ a i≤1)
    (r : Rule ℕ) (k t d : ℕ) (ρ : ℕ → Role)
    (hc : ∀ v,roleSuccess ρ .centre k v≤1) :
    bexp ((List.range k).map fun i => (a i,ρ i)) (fullRuleCost r k t d)≤
      rowsExactOn uniformRuleRows t d (range (k+1)) (countLaw a k) := by
  rw [← binaryEx_roles a ρ k (fullRuleCost r k t d) (fun _ => 0),rowsExactOn_point,← binaryEx_count a k _ (fun _ => 0)]
  exact binaryEx_mono a ha _ _ (fun v _ => fullRuleCost_le_uniform r k t d ρ v (hc v)) k _ (fun _ => Or.inl rfl)

end NDCSGeneral
