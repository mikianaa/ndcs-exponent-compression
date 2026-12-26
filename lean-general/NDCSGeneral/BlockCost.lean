/- Charge every stage in an artificial block using the final block law.
   The genuine expectation is bounded because the count only increases. -/
import NDCSGeneral.BinomialBlockCert
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid

noncomputable def expLaw (n : ℕ) (v : ℕ → ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ j∈range (n+1), v j*f j

theorem expLaw_extend (n M : ℕ) (h : n+1≤M)
    (v : ℕ → ℝ) (hv : ∀ j,n<j → v j=0) (f : ℕ → ℝ) :
    expLaw n v f=∑ j∈range M,v j*f j := by
  unfold expLaw
  apply sum_subset (range_mono h)
  intro j hj hj'
  have : n<j := by simp only [mem_range] at hj'; omega
  rw [hv j this,zero_mul]

theorem expLaw_step (n : ℕ) (a : ℝ) (v f : ℕ → ℝ) (hv : v (n+1)=0) :
    expLaw (n+1) (conv (binPt a) v) f =
      expLaw n v (fun j => (1-a)*f j+a*f (j+1)) := by
  unfold expLaw
  simp only [conv_bin,add_mul]
  rw [sum_add_distrib]
  have h1 : (∑ j∈range (n+1+1),(1-a)*v j*f j)=
      ∑ j∈range (n+1),v j*((1-a)*f j) := by
    rw [sum_range_succ,hv]
    simp only [mul_zero,zero_mul,add_zero]
    apply sum_congr rfl; intro j _; ring
  have h2 : (∑ j∈range (n+1+1),a*prevR v j*f j)=
      ∑ j∈range (n+1),v j*(a*f (j+1)) := by
    rw [sum_range_succ']
    simp only [prevR,mul_zero,zero_mul,add_zero]
    apply sum_congr rfl; intro j _; ring
  rw [h1,h2]
  simp_rw [mul_add]
  rw [sum_add_distrib]

theorem expLaw_step_mono (lo n : ℕ) (hlo : 2≤lo) (v f : ℕ → ℝ)
    (hv : ∀ j,0≤v j) (hs : ∀ j,n<j→v j=0) (hf : Monotone f) :
    expLaw n v f≤expLaw (n+1) (conv (binPt ((2:ℝ)/lo)) v) f := by
  rw [expLaw_step _ _ _ _ (hs _ (by omega))]
  unfold expLaw
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hv j)
  have h := hf (show j≤j+1 by omega)
  have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤2/lo by positivity)
  linarith

theorem expLaw_repeat_mono (lo n N : ℕ) (hlo : 2≤lo) (v f : ℕ → ℝ)
    (hv : ∀ j,0≤v j) (hs : ∀ j,n<j→v j=0) (hf : Monotone f) :
    expLaw n v f≤expLaw (n+N) (lawAfter (List.replicate N (lo,lo)) v) f := by
  induction N generalizing n v with
  | zero => simp [lawAfter]
  | succ N ih =>
    rw [List.replicate_succ,lawAfter,show n+(N+1)=n+1+N by omega]
    have hp : (2:ℝ)≤lo := by exact_mod_cast hlo
    have ha : (2:ℝ)/lo≤1 := (div_le_one (by linarith : (0:ℝ)<lo)).2 hp
    exact (expLaw_step_mono lo n hlo v f hv hs hf).trans
      (ih (n+1) _ (conv_bin_nonneg _ (by positivity) ha _ hv) (fun j hj => conv_bin_support _ _ _ hs j hj))

theorem expLaw_nonneg (n : ℕ) (v f : ℕ → ℝ) (hv : ∀ j,0≤v j) (hf : ∀ j,0≤f j) :
    0≤expLaw n v f := sum_nonneg (fun j _ => mul_nonneg (hv j) (hf j))

/-- Exact complete charge of a repeated block is bounded by its
    number of stages times the final expected stage cost. -/
theorem exactRun_repeat_bound (rows : List Row) (lo n N M : ℕ)
    (hlo : 2≤lo) (hM : n+N+1≤M) (v : ℕ → ℝ)
    (hv : ∀ j,0≤v j) (hs : ∀ j,n<j→v j=0) :
    exactRun rows M (List.replicate N (lo,lo)) v≤
      (N:ℝ)*expLaw (n+N) (lawAfter (List.replicate N (lo,lo)) v) (pointRowCost rows lo lo) := by
  induction N generalizing n v with
  | zero => simp [exactRun]
  | succ N ih =>
    rw [List.replicate_succ,exactRun,lawAfter,show n+(N+1)=n+1+N by omega]
    have hp : (2:ℝ)≤lo := by exact_mod_cast hlo
    have ha : (2:ℝ)/lo≤1 := (div_le_one (by linarith : (0:ℝ)<lo)).2 hp
    let v' := conv (binPt ((2:ℝ)/lo)) v
    have hv' := conv_bin_nonneg _ (by positivity) ha v hv
    have hs' : ∀ j,n+1<j→v' j=0 := fun j hj => conv_bin_support _ _ _ hs j hj
    have hrest := ih (n+1) (by omega) v' hv' hs'
    have hfirst := (expLaw_step_mono lo n hlo v (pointRowCost rows lo lo) hv hs
      (fun _ _ h => pointRowCost_mono _ _ _ h)).trans
      (expLaw_repeat_mono lo (n+1) N hlo v' _ hv' hs' (fun _ _ h => pointRowCost_mono _ _ _ h))
    rw [rowsExactOn_point,← expLaw_extend n M (by omega) v hs] 
    push_cast
    linarith

end NDCSGeneral
