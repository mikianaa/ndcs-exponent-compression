/- Rounded binomial-block probabilities. The zero mass bound
   (1-a)^n ≤ 1/(1+na) avoids exponentiating enormous rationals. -/
import NDCSGeneral.BinomialBlockLaw
import NDCS.ListProgNum
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid

theorem bin0_bound (a : ℝ) (ha : 0≤a) (ha1 : a≤1) (n : ℕ) :
    (1-a)^n*(1+n*a)≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have h : (1-a)*(1+((n:ℝ)+1)*a)≤1+(n:ℝ)*a := by
      nlinarith [mul_nonneg (show (0:ℝ)≤n+1 by positivity) (sq_nonneg a)]
    calc _ = (1-a)^n*((1-a)*(1+((n:ℝ)+1)*a)) := by ring
      _ ≤ (1-a)^n*(1+n*a) := mul_le_mul_of_nonneg_left h (pow_nonneg (by linarith) _)
      _ ≤ _ := ih

theorem binLaw_zero_upper (lo n W : ℕ) (hl : 2≤lo) :
    (W:ℝ)*binLaw n (2/(lo:ℝ)) 0≤cdiv (W*lo) (lo+2*n) := by
  have hlR : (2:ℝ)≤lo := by exact_mod_cast hl
  have hl0 : (0:ℝ)<lo := by linarith
  have ha : (2:ℝ)/lo≤1 := (div_le_one hl0).2 hlR
  have h := bin0_bound (2/(lo:ℝ)) (by positivity) ha n
  have h' : (1-2/(lo:ℝ))^n≤lo/((lo:ℝ)+2*n) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<lo+2*n)).2
    have he : ((lo:ℝ)+2*n)=(lo:ℝ)*(1+n*(2/(lo:ℝ))) := by field_simp
    rw [he]
    nlinarith
  refine le_trans ?_ (le_cdiv _ _ (by omega))
  simp only [binLaw,Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Nat.sub_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  calc _ ≤ (W:ℝ)*((lo:ℝ)/((lo:ℝ)+2*n)) := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)
    _ = _ := by ring

theorem binLaw_ratio (lo n j : ℕ) (hl : 2<lo) :
    binLaw n (2/(lo:ℝ)) (j+1) =
      binLaw n (2/(lo:ℝ)) j * (2*((n-j:ℕ):ℝ))/(((j:ℝ)+1)*(lo-2)) := by
  have hlR : (2:ℝ)<lo := by exact_mod_cast hl
  have hlo : (lo:ℝ)≠0 := by positivity
  have hld : (lo:ℝ)-2≠0 := by linarith
  by_cases hj : j<n
  · have hjc := Nat.choose_succ_right_eq n j
    have hh : (n.choose (j+1):ℝ)*((j:ℝ)+1)=(n.choose j:ℝ)*(n-j:ℕ) := by exact_mod_cast hjc
    unfold binLaw
    rw [pow_succ (2/(lo:ℝ)),show n-j=n-(j+1)+1 by omega,pow_succ (1-2/(lo:ℝ))]
    field_simp
    try rw [show n-(j+1)+1=n-j by omega]
    nlinarith
  · have hz : n<j+1 := by omega
    rw [binLaw_zero _ _ _ hz,show n-j=0 by omega]
    simp

def binMassStep (lo n j u : ℕ) : ℕ := cdiv (u*2*(n-j)) ((j+1)*(lo-2))

def binMassRun (lo n : ℕ) : ℕ → ℕ → ℕ
  | 0,u => u
  | j+1,u => binMassStep lo n j (binMassRun lo n j u)

def binMassUpper (lo n W L : ℕ) : List ℕ :=
  (List.range L).map fun j => binMassRun lo n j (cdiv (W*lo) (lo+2*n))

theorem binMassStep_sound (lo n j u W : ℕ) (hl : 2<lo)
    (hu : (W:ℝ)*binLaw n (2/(lo:ℝ)) j≤u) :
    (W:ℝ)*binLaw n (2/(lo:ℝ)) (j+1)≤binMassStep lo n j u := by
  have hlR : (2:ℝ)<lo := by exact_mod_cast hl
  have hnum : (0:ℝ)≤2*((n-j:ℕ):ℝ) := by positivity
  have hden : (0:ℝ)<((j:ℝ)+1)*(lo-2) := mul_pos (by positivity) (by linarith)
  rw [binLaw_ratio lo n j hl]
  unfold binMassStep
  refine le_trans ?_ (le_cdiv _ _ (Nat.mul_pos (by omega) (by omega)))
  have hh := mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ)≤2*((n-j:ℕ):ℝ)/(((j:ℝ)+1)*(lo-2)))
  push_cast [Nat.cast_sub (by omega : 2≤lo)]
  convert hh using 1 <;> ring

theorem binMassRun_sound (lo n W : ℕ) (hl : 2<lo) : ∀ j,
    (W:ℝ)*binLaw n (2/(lo:ℝ)) j≤binMassRun lo n j (cdiv (W*lo) (lo+2*n))
  | 0 => binLaw_zero_upper lo n W (by omega)
  | j+1 => binMassStep_sound lo n j _ W hl (binMassRun_sound lo n W hl j)

theorem binMassUpper_sound (lo n W L : ℕ) (hl : 2<lo) (j : ℕ) (hj : j<L) :
    (W:ℝ)*binLaw n (2/(lo:ℝ)) j≤(binMassUpper lo n W L).getD j 0 := by
  unfold binMassUpper
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range] <;> try exact hj
  simp only [hj,if_true,Option.map_some,Option.getD_some]
  exact binMassRun_sound lo n W hl j

/-- Rounded convolution with a scaled upper binomial law. -/
def convUpper (W L : ℕ) (p u : List ℕ) : List ℕ :=
  (List.range L).map fun j => cdiv (((List.range (j+1)).map fun k => p.getD k 0*u.getD (j-k) 0).sum) W

theorem convUpper_sound (W L : ℕ) (hW : 0<W) (p u : List ℕ) (P v : ℕ → ℝ)
    (hP : ∀ j,0≤P j) (hv : ∀ j,0≤v j)
    (hp : ∀ j<L,(W:ℝ)*P j≤p.getD j 0)
    (hu : ∀ j<L,(W:ℝ)*v j≤u.getD j 0) (j : ℕ) (hj : j<L) :
    (W:ℝ)*conv P v j≤(convUpper W L p u).getD j 0 := by
  unfold convUpper
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range] <;> try exact hj
  simp only [hj,if_true,Option.map_some,Option.getD_some]
  refine le_trans ?_ (le_cdiv _ _ hW)
  rw [NDCS.ListProg.list_sum_range]
  push_cast
  have hWr : (0:ℝ)<W := by exact_mod_cast hW
  apply (le_div_iff₀ hWr).2
  unfold conv
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro k hk
  have hkj := mem_range.mp hk
  have h := mul_le_mul (hp k (by omega)) (hu (j-k) (by omega))
    (mul_nonneg hWr.le (hv _)) (Nat.cast_nonneg _)
  convert h using 1 <;> ring

end NDCSGeneral
