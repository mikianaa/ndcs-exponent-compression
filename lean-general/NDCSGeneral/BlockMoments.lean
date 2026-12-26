import NDCSGeneral.BlockRun
import NDCSGeneral.FineThirdTail
import NDCSGeneral.RunMass
import NDCSGeneral.LargeCentreGe13
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid Real

theorem momentProduct_append (r : ℕ) (xs ys : List Stage) :
    momentProduct r (xs++ys)=momentProduct r xs*momentProduct r ys := by
  simp [momentProduct,List.map_append,List.prod_append]

theorem momentProduct_replicate3 (lo N : ℕ) :
    momentProduct 3 (List.replicate N (lo,lo))=(1+14/(lo:ℝ))^N := by
  simp only [momentProduct,List.map_replicate,List.prod_replicate]
  norm_num
  congr 1
  ring

theorem blockMoment_bound (lo N : ℕ) (hlo : 0<lo) (F : ℝ)
    (hF : Real.exp (14*(N:ℝ)/lo)≤F) :
    momentProduct 3 (List.replicate N (lo,lo))≤F := by
  rw [momentProduct_replicate3]
  have hloR : (0:ℝ)<lo := by exact_mod_cast hlo
  have hh := Real.add_one_le_exp (14/(lo:ℝ))
  have h1 : (1:ℝ)+14/lo≤exp (14/(lo:ℝ)) := by linarith
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+14/lo) h1 N
  rw [← exp_nat_mul] at hp
  have he : (N:ℝ)*(14/lo)=14*(N:ℝ)/lo := by ring
  rw [he] at hp
  exact hp.trans hF

theorem blockMoment_cons_le (b : TailBlock) (bs : List TailBlock) (F G : ℝ)
    (hF : momentProduct 3 (List.replicate b.count (b.lo,b.lo))≤F)
    (hG : momentProduct 3 (blockStages bs)≤G) :
    momentProduct 3 (blockStages (b::bs))≤F*G := by
  change momentProduct 3 (List.replicate b.count (b.lo,b.lo)++blockStages bs)≤_
  rw [momentProduct_append]
  exact mul_le_mul hF hG (momentProduct_nonneg _ _) ((momentProduct_nonneg _ _).trans hF)

attribute [local irreducible] run LargeCentreGe13.gStages

theorem full_prefix_mass :
    ∀ j<48,(10^40:ℝ)*lawAfter LargeCentreGe13.gStages delta0 j ≤
      LargeCentreGe13.gSt20.1.getD j 0 := by
  intro j hj
  have hv : ∀ i<(initial (10^40) 48).length,
      (10^40:ℝ)*delta0 i≤(initial (10^40) 48).getD i 0 := by
    intro i hi
    cases i with
    | zero => norm_num [initial,delta0]
    | succ i => simp only [delta0,if_neg (Nat.succ_ne_zero i),mul_zero]; positivity
  have h := run_mass_sound LargeCentreGe13.gridRows LargeCentreGe13.gStages
    LargeCentreGe13.gStart.1 LargeCentreGe13.gStart.2 (fun j => (10^40:ℝ)*delta0 j)
    LargeCentreGe13.gDenom hv j (by change j<(initial (10^40) 48).length; rw [initial_length _ _ (by decide)]; exact hj)
  rw [lawAfter_smul,LargeCentreGe13.gRun_all] at h
  exact h

end NDCSGeneral
