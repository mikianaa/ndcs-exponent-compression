/- Convex chord estimate for the limited bare types in a two-coordinate grid.
   The stage's total extra count is an arbitrary nonnegative real bounded
   by the sum of the available type weights. -/
import NDCSGeneral.RuleStageBound
namespace NDCSGeneral
open NDCS Finset

theorem pos_chord (x R u : ℝ) (hR : 0<R) (hu : 0≤u) (huR : u≤R) :
    pos (x+u)≤pos x+(u/R)*(pos (x+R)-pos x) := by
  have ha : 0≤u/R := by positivity
  have ha1 : u/R≤1 := (div_le_one hR).2 huR
  have hleft : 0≤1-u/R := by linarith
  have hx : x≤pos x := le_max_left _ _
  have hxR : x+R≤pos (x+R) := le_max_left _ _
  have hz : 0≤pos x := le_max_right _ _
  have hzR : 0≤pos (x+R) := le_max_right _ _
  have he : (1-u/R)*x+(u/R)*(x+R)=x+u := by field_simp; ring
  have hb := add_le_add (mul_le_mul_of_nonneg_left hx hleft) (mul_le_mul_of_nonneg_left hxR ha)
  rw [he] at hb
  have hc : 0≤(1-u/R)*pos x+(u/R)*pos (x+R) := by positivity
  calc
    pos (x+u) = max (x+u) 0 := rfl
    _ ≤ (1-u/R)*pos x+(u/R)*pos (x+R) := max_le hb hc
    _ = _ := by ring

theorem pos_chord_types (x : ℝ) (T : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ i∈T,0≤w i) (U : Finset ℕ) (hU : U⊆T) (z : ℝ)
    (hz : 0≤z) (hzU : z≤∑ i∈U,w i) :
    pos (x+z)≤pos x+
      ∑ i∈U,(w i/(∑ i∈T,w i))*(pos (x+∑ j∈T,w j)-pos x) := by
  let R := ∑ i∈T,w i
  let W := ∑ i∈U,w i
  have hR0 : 0≤R := sum_nonneg hw
  have hW0 : 0≤W := sum_nonneg (fun i hi=>hw i (hU hi))
  have hWR : W≤R := sum_le_sum_of_subset_of_nonneg hU (fun i hi _=>hw i hi)
  have hmono : pos (x+z)≤pos (x+W) := by unfold pos; exact max_le_max (by linarith) le_rfl
  by_cases hR : R=0
  · have hW : W=0 := by linarith
    have hz0 : z=0 := by linarith
    rw [hz0,add_zero]
    change _≤pos x+∑ i∈U,(w i/R)*(pos (x+R)-pos x)
    simp [hR]
  · have hRpos : 0<R := lt_of_le_of_ne hR0 (Ne.symm hR)
    have h := pos_chord x R W hRpos hW0 hWR
    refine hmono.trans (h.trans_eq ?_)
    change pos x+W/R*(pos (x+R)-pos x)=pos x+∑ i∈U,w i/R*(pos (x+R)-pos x)
    unfold W
    rw [sum_div,Finset.sum_mul]

/-- Same chord in the doubled-threshold convention used by the Lean certificate. -/
theorem phi_chord_types (M t d : ℝ) (T : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ i∈T,0≤w i) (U : Finset ℕ) (hU : U⊆T) (z : ℝ)
    (hz : 0≤z) (hzU : z≤∑ i∈U,w i) (hd : 0<d) :
    pos (2*(M+z)-t)/d≤pos (2*M-t)/d+
      ∑ i∈U,(w i/(∑ j∈T,w j))*(pos (2*(M+∑ j∈T,w j)-t)/d-pos (2*M-t)/d) := by
  have h := pos_chord_types (2*M-t) T (fun i=>2*w i)
    (fun i hi=>by positivity [(hw i hi)]) U hU (2*z) (by positivity) (by rw [← mul_sum]; linarith)
  simp only [← mul_sum] at h
  have he (i : ℕ) : 2*w i/(2*∑ j∈T,w j)=w i/(∑ j∈T,w j) := by ring
  simp_rw [he] at h
  rw [show 2*M-t+2*z=2*(M+z)-t by ring,
    show 2*M-t+2*(∑ j∈T,w j)=2*(M+∑ j∈T,w j)-t by ring] at h
  refine (div_le_div_of_nonneg_right h hd.le).trans_eq ?_
  rw [add_div,sum_div]
  congr 1
  apply sum_congr rfl
  intro i hi
  ring

end NDCSGeneral
