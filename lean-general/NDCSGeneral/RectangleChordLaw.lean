import NDCSGeneral.TwoCoreBareCount
import NDCSGeneral.ChordTruncation
import NDCSGeneral.SublistNumeric
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid

/-- True means the two-15 case, where three-only types are absent. -/
def rectW₁ (two : Bool) : ℕ := if two then 0 else 1

def rectBase (two : Bool) : List Row := if two then two15Base else no15Base

def rectPrices (two : Bool) : List (List Row) := if two then two15Prices else no15Prices

def rectRows (two e₁ e₂ e₃ : Bool) : List Row :=
  [⟨20,1,0⟩,
    ⟨20,twoCoreH (rectW₁ two) 2 2 true false,bareMissing (rectW₁ two) 2 2 e₁ e₂ e₃ true false⟩,
    ⟨10,twoCoreH (rectW₁ two) 2 2 false true,bareMissing (rectW₁ two) 2 2 e₁ e₂ e₃ false true⟩,
    ⟨10,twoCoreH (rectW₁ two) 2 2 true true,bareMissing (rectW₁ two) 2 2 e₁ e₂ e₃ true true⟩]

noncomputable def selectedChord (two e₁ e₂ e₃ : Bool) (t d L : ℕ) (v : ℕ → ℝ) : ℝ :=
    rowsExactOn (rectBase two) t d (range L) v+
      (if e₁ then diffRowsExact ((rectPrices two).getD 0 []) t d (range L) v else 0)+
      (if e₂ then diffRowsExact ((rectPrices two).getD 1 []) t d (range L) v else 0)+
      (if e₃ then diffRowsExact ((rectPrices two).getD 2 []) t d (range L) v else 0)

theorem rowPhi_chord (t d h R b j : ℕ) (hd : 0<d) (hR : 0<R) (hb : b≤R) :
    rowPhi t d b h j ≤ rowPhi t d R h j+
      ((R:ℝ)-b)/R*(rowPhi t d 0 h j-rowPhi t d R h j) := by
  have hr : (0:ℝ)<R := by exact_mod_cast hR
  have hbr : (b:ℝ)≤R := by exact_mod_cast hb
  have hi := pos_chord (2*(h:ℝ)*2^j-t-2*R) (2*(R:ℝ)) (2*((R:ℝ)-b))
    (by positivity) (by linarith) (by linarith [show (0:ℝ)≤b by positivity])
  have he1 : 2*(h:ℝ)*2^j-t-2*R+2*((R:ℝ)-b)=2*(h:ℝ)*2^j-t-2*b := by ring
  have he2 : 2*(h:ℝ)*2^j-t-2*R+2*(R:ℝ)=2*(h:ℝ)*2^j-t := by ring
  rw [he1,he2,show 2*((R:ℝ)-b)/(2*(R:ℝ))=((R:ℝ)-b)/R by ring] at hi
  unfold rowPhi
  have hh := div_le_div_of_nonneg_right hi (show (0:ℝ)≤d by positivity)
  simpa only [Nat.cast_zero,mul_zero,sub_zero] using hh.trans_eq (by ring)

noncomputable def diffPointCost (rows : List Row) (t d j : ℕ) : ℝ :=
  (rows.map fun ρ=>(ρ.w:ℝ)*diffRowPhi t d ρ.r ρ.h j).sum

theorem diffRowsExact_point (rows : List Row) (t d L : ℕ) (v : ℕ → ℝ) :
    diffRowsExact rows t d (range L) v=∑ j∈range L,v j*diffPointCost rows t d j := by
  induction rows with
  | nil=>simp [diffRowsExact,diffPointCost]
  | cons r rs ih=>
    change (r.w:ℝ)*(∑ j∈range L,v j*diffRowPhi t d r.r r.h j)+diffRowsExact rs t d (range L) v=_
    rw [ih,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    change _=v j*((r.w:ℝ)*diffRowPhi t d r.r r.h j+diffPointCost rs t d j)
    ring

theorem rect_point_bound (two e₁ e₂ e₃ : Bool) (t d j : ℕ) (hd : 0<d) :
    pointRowCost (rectRows two e₁ e₂ e₃) t d j≤
      pointRowCost (rectBase two) t d j+
      (if e₁ then diffPointCost ((rectPrices two).getD 0 []) t d j else 0)+
      (if e₂ then diffPointCost ((rectPrices two).getD 1 []) t d j else 0)+
      (if e₃ then diffPointCost ((rectPrices two).getD 2 []) t d j else 0) := by
  cases two <;> cases e₁ <;> cases e₂ <;> cases e₃
  all_goals
    have h1 := rowPhi_chord t d 6 5 1 j hd (by decide) (by decide)
    have h2 := rowPhi_chord t d 6 5 2 j hd (by decide) (by decide)
    have h3 := rowPhi_chord t d 6 5 3 j hd (by decide) (by decide)
    have h4 := rowPhi_chord t d 6 5 4 j hd (by decide) (by decide)
    have h5 := rowPhi_chord t d 5 4 2 j hd (by decide) (by decide)
    norm_num [rectRows,rectBase,rectPrices,rectW₁,no15Base,no15Prices,two15Base,two15Prices,twoCoreH,bareMissing,
      pointRowCost,diffPointCost,diffRowPhi,List.getD_cons_zero,List.getD_cons_succ] at *
    try linarith

theorem rect_rows_bound (two e₁ e₂ e₃ : Bool) (t d L : ℕ) (hd : 0<d) (v : ℕ → ℝ)
    (hv : ∀ j,0≤v j) :
    rowsExactOn (rectRows two e₁ e₂ e₃) t d (range L) v≤selectedChord two e₁ e₂ e₃ t d L v := by
  unfold selectedChord
  rw [rowsExactOn_point,rowsExactOn_point]
  simp only [diffRowsExact_point]
  have he (e : Bool) (rs : List Row) :
      (if e then ∑ j∈range L,v j*diffPointCost rs t d j else 0) =
        ∑ j∈range L,v j*(if e then diffPointCost rs t d j else 0) := by cases e <;> simp
  rw [he,he,he,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have hh := mul_le_mul_of_nonneg_left (rect_point_bound two e₁ e₂ e₃ t d j hd) (hv j)
  convert hh using 1 <;> ring

theorem rectangle_bare_row_identity (a : ℕ → ℝ) (two e₁ e₂ e₃ : Bool) (K t d : ℕ)
    (ha₁ : a 0=1/2) (ha₂ : a 1=1/3) (hd : 0<d) (v : ℕ → ℝ) :
    Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) (K+2)
      (fun u=>pos (2*twoCoreBareEnvelope (rectW₁ two) 2 2 K e₁ e₂ e₃ u-(t:ℝ))) v/(d:ℝ) =
        rowsExactOn (rectRows two e₁ e₂ e₃) t d (range (K+1)) (countLaw (fun i=>a (i+2)) K)/60 := by
  have h := binaryEx_two_core_count a K
    (fun b c j=>pos (2*((twoCoreH (rectW₁ two) 2 2 b c:ℝ)*2^j-
      (bareMissing (rectW₁ two) 2 2 e₁ e₂ e₃ b c:ℝ))-(t:ℝ))) v
  unfold twoCoreBareEnvelope twoCoreEnvelope
  rw [h,ha₁,ha₂]
  simp only [rectRows,rowsExactOn,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,rowPhi,Nat.cast_ofNat]
  have he (b c : Bool) (j : ℕ) :
      2*((twoCoreH (rectW₁ two) 2 2 b c:ℝ)*2^j-
      (bareMissing (rectW₁ two) 2 2 e₁ e₂ e₃ b c:ℝ))-(t:ℝ)=
      2*(twoCoreH (rectW₁ two) 2 2 b c:ℝ)*2^j-t-2*bareMissing (rectW₁ two) 2 2 e₁ e₂ e₃ b c := by ring
  simp_rw [he]
  norm_num [twoCoreH,bareMissing] at *
  simp_rw [←mul_div_assoc,←sum_div]
  field_simp
  ring

end NDCSGeneral
