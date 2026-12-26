/- Exact independent mixture for two distinguished coordinates. -/
import NDCSGeneral.SingleCoreDistortion

namespace NDCSGeneral
open NDCS CertStep GridCert Finset

def shiftVec2 (v : ℕ → ℝ) : ℕ → ℝ := fun i => v (i+2)

theorem binaryEx_two_core_count (a : ℕ → ℝ) (K : ℕ) (g : Bool → Bool → ℕ → ℝ) (v : ℕ → ℝ) :
    Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+2)
      (fun w => g (decide (1≤w 0)) (decide (1≤w 1)) (successCount K (shiftVec2 w))) v =
      (1-a 0)*(1-a 1)*(∑ j∈range (K+1), countLaw (fun i => a (i+2)) K j*g false false j) +
      a 0*(1-a 1)*(∑ j∈range (K+1), countLaw (fun i => a (i+2)) K j*g true false j) +
      (1-a 0)*a 1*(∑ j∈range (K+1), countLaw (fun i => a (i+2)) K j*g false true j) +
      a 0*a 1*(∑ j∈range (K+1), countLaw (fun i => a (i+2)) K j*g true true j) := by
  rw [binaryEx_shift]
  have he (c : ℕ) : (fun w : ℕ → ℝ => g (decide (1≤prepend (c:ℝ) w 0))
      (decide (1≤prepend (c:ℝ) w 1)) (successCount K (shiftVec2 (prepend (c:ℝ) w)))) =
      fun w => g (decide (1≤(c:ℝ))) (decide (1≤w 0)) (successCount K (shiftVec w)) := by
    funext w
    rfl
  simp_rw [he,binaryEx_core_count]
  simp only [Nat.zero_add,Nat.reduceAdd]
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
  norm_num [binPt]
  ring

def twoCoreH (w₁ w₂ w₃ : ℕ) (x y : Bool) : ℕ :=
  1+(if x then w₁ else 0)+(if y then w₂ else 0)+(if x && y then w₃ else 0)

def twoCoreRows (r₁ r₂ w₁ w₂ w₃ : ℕ) : List Row :=
  [⟨(r₁-1)*(r₂-1),1,0⟩,⟨r₂-1,1+w₁,0⟩,⟨r₁-1,1+w₂,0⟩,
    ⟨1,1+w₁+w₂+w₃,0⟩]

noncomputable def twoCoreEnvelope (w₁ w₂ w₃ K : ℕ) (v : ℕ → ℝ) : ℝ :=
  (twoCoreH w₁ w₂ w₃ (decide (1≤v 0)) (decide (1≤v 1)) : ℝ) *
    2^successCount K (shiftVec2 v)

theorem two_core_row_identity (a : ℕ → ℝ) (r₁ r₂ w₁ w₂ w₃ K t d : ℕ)
    (hr₁ : 2≤r₁) (hr₂ : 2≤r₂) (ha₁ : a 0=1/(r₁:ℝ)) (ha₂ : a 1=1/(r₂:ℝ))
    (hd : 0<d) (v : ℕ → ℝ) :
    Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+2)
      (fun u => pos (2*twoCoreEnvelope w₁ w₂ w₃ K u-(t:ℝ))) v/(d:ℝ) =
      rowsExactOn (twoCoreRows r₁ r₂ w₁ w₂ w₃) t d (range (K+1)) (countLaw (fun i => a (i+2)) K)/
        ((r₁:ℝ)*r₂) := by
  have h := binaryEx_two_core_count a K
    (fun b c j => pos (2*(twoCoreH w₁ w₂ w₃ b c:ℝ)*2^j-t)) v
  simp only [twoCoreEnvelope,← mul_assoc]
  rw [h,ha₁,ha₂]
  simp only [twoCoreRows,twoCoreH,rowsExactOn,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,rowPhi,Nat.cast_zero,mul_zero,sub_zero,Nat.cast_sub (by omega : 1≤r₁),
    Nat.cast_sub (by omega : 1≤r₂),Nat.cast_mul,Bool.false_eq_true,Bool.true_eq,if_false,if_true,
    Bool.false_and,Bool.true_and,Nat.cast_add,Nat.cast_one,mul_one]
  simp_rw [← mul_div_assoc,← sum_div]
  have hr1 : (r₁:ℝ)≠0 := by exact_mod_cast (by omega : r₁≠0)
  have hr2 : (r₂:ℝ)≠0 := by exact_mod_cast (by omega : r₂≠0)
  have hd0 : (d:ℝ)≠0 := by exact_mod_cast (by omega : d≠0)
  field_simp
  ring

end NDCSGeneral
