import NDCSGeneral.ChordGridSound
import NDCSGeneral.BinaryMoments
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid

theorem diffRowsExact_union (rows : List Row) (t d : ℕ) (S T : Finset ℕ)
    (h : Disjoint S T) (v : ℕ → ℝ) :
    diffRowsExact rows t d (S∪T) v=diffRowsExact rows t d S v+diffRowsExact rows t d T v := by
  induction rows with
  | nil=>simp [diffRowsExact]
  | cons r rs ih =>
    simp only [diffRowsExact,List.map_cons,List.sum_cons] at ih ⊢
    rw [sum_union h,ih]
    ring

def unshiftRows (rows : List Row) : List Row := rows.map fun r=>⟨r.w,r.h,0⟩

theorem diffRowsExact_le_unshift (rows : List Row) (t d : ℕ) (S : Finset ℕ) (v : ℕ → ℝ)
    (hv : ∀ j,0≤v j) :
    diffRowsExact rows t d S v≤rowsExactOn (unshiftRows rows) t d S v := by
  induction rows with
  | nil=>simp [diffRowsExact,unshiftRows,rowsExactOn]
  | cons r rs ih =>
    simp only [diffRowsExact,unshiftRows,List.map_cons,List.sum_cons,rowsExactOn] at ih ⊢
    apply add_le_add _ ih
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (hv j)
    unfold diffRowPhi
    exact sub_le_self _ (by unfold rowPhi NDCS.pos; positivity)

theorem rowLinearMass_unshift (rows : List Row) :
    rowLinearMass (unshiftRows rows)=rowLinearMass rows := by
  induction rows with
  | nil=>rfl
  | cons r rs ih=>simp [rowLinearMass,unshiftRows,Function.comp_def]

theorem rowsExactOn_append' (rs ts : List Row) (t d : ℕ) (S : Finset ℕ) (v : ℕ → ℝ) :
    rowsExactOn (rs++ts) t d S v=rowsExactOn rs t d S v+rowsExactOn ts t d S v := by
  simp [rowsExactOn]

theorem pos_add_le_pos_add (x y : ℝ) (hy : 0≤y) : pos (x+y)≤pos x+y := by
  unfold pos
  apply max_le
  · linarith [le_max_left x 0]
  · linarith [le_max_right x 0]

theorem diffRowsExact_nonneg (rs : List Row) (t d : ℕ) (S : Finset ℕ) (v : ℕ → ℝ)
    (hv : ∀ j,0≤v j) : 0≤diffRowsExact rs t d S v := by
  induction rs with
  | nil=>simp [diffRowsExact]
  | cons a as ih=>
    simp only [diffRowsExact,List.map_cons,List.sum_cons] at ih ⊢
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun j _=>mul_nonneg (hv j) (diffRowPhi_nonneg _ _ _ _ _))) ih

theorem rowsExactOn_nonneg' (rs : List Row) (t d : ℕ) (S : Finset ℕ) (v : ℕ → ℝ)
    (hv : ∀ j,0≤v j) : 0≤rowsExactOn rs t d S v := by
  induction rs with
  | nil=>simp [rowsExactOn]
  | cons r rs ih=>
    simp only [rowsExactOn,List.map_cons,List.sum_cons] at ih ⊢
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun j _=>mul_nonneg (hv j) (by unfold rowPhi NDCS.pos; positivity))) ih

def chordUpperRows (base : List Row) (prices : List (List Row)) : List Row :=
  base ++ (prices.map unshiftRows).flatten

theorem chord_prices_omitted (prices : List (List Row)) (ths : List ℝ) (t d : ℕ)
    (S T : Finset ℕ) (h : Disjoint S T) (v : ℕ → ℝ) (hv : ∀ j,0≤v j) :
    ((prices.zip ths).map fun z=>pos (diffRowsExact z.1 t d (S∪T) v-z.2)).sum≤
    ((prices.zip ths).map fun z=>pos (diffRowsExact z.1 t d S v-z.2)).sum+
      rowsExactOn (prices.map unshiftRows).flatten t d T v := by
  induction prices generalizing ths with
  | nil=>simp [rowsExactOn]
  | cons p ps ih=>
    cases ths with
    | nil=>simp; exact rowsExactOn_nonneg' _ _ _ _ _ hv
    | cons th ths=>
      simp only [List.zip_cons_cons,List.map_cons,List.sum_cons,List.flatten_cons,rowsExactOn_append']
      have hp := pos_add_le_pos_add (diffRowsExact p t d S v-th) (diffRowsExact p t d T v)
        (diffRowsExact_nonneg _ _ _ _ _ hv)
      rw [diffRowsExact_union _ _ _ _ _ h]
      have he : diffRowsExact p t d S v + diffRowsExact p t d T v - th =
        diffRowsExact p t d S v - th + diffRowsExact p t d T v := by ring
      rw [he]
      linarith [ih ths, diffRowsExact_le_unshift p t d T v hv]

theorem chord_stage_omitted (base : List Row) (prices : List (List Row)) (ths : List ℝ)
    (L M t d : ℕ) (hLM : L≤M) (v : ℕ → ℝ) (hv : ∀ j,0≤v j) :
    chordExactStage base prices ths M t d v ≤
      chordExactStage base prices ths L t d v+
        rowsExactOn (chordUpperRows base prices) t d (Ico L M) v := by
  have hd : Disjoint (range L) (Ico L M) := disjoint_left.mpr (fun j hj hj' =>
    by have := mem_range.mp hj; have := (mem_Ico.mp hj').1; omega)
  have he : range L∪Ico L M=range M := by
    ext j; simp only [mem_range,mem_union,mem_Ico]; omega
  have h := chord_prices_omitted prices ths t d (range L) (Ico L M) hd v hv
  rw [he] at h
  have hb := rowsExactOn_union base t d (range L) (Ico L M) hd v
  rw [he] at hb
  unfold chordExactStage chordUpperRows
  rw [rowsExactOn_append']
  linarith

theorem chordExactRun_truncation (base : List Row) (prices : List (List Row)) (ths : List ℝ)
    (L M : ℕ) (hLM : L≤M) (B : ℝ) :
    ∀ (ss : List Stage) (n : ℕ) (v : ℕ → ℝ),
      (∀ s∈ss,2≤s.2) → (∀ j,0≤v j) → (∀ j,n<j→v j=0) →
      moment 3 (n+ss.length) (lawAfter ss v)≤B →
      chordExactRun base prices ths M ss v≤chordExactRun base prices ths L ss v+
        (ss.length:ℝ)*(rowLinearMass (chordUpperRows base prices):ℝ)*B/(4:ℝ)^L
  | [],_,_,_,_,_,_=>by simp [chordExactRun]
  | (t,d)::ss,n,v,hds,hv,hs,hB=>by
    have hd : 2≤d := hds (t,d) List.mem_cons_self
    have hss : ∀ s∈ss,2≤s.2 := fun s h=>hds s (List.mem_cons_of_mem _ h)
    have hd' : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
    have ha : (0:ℝ)≤2/d := by positivity
    have ha1 : (2:ℝ)/d≤1 := (div_le_one hd').2 (by exact_mod_cast hd)
    let v' := conv (binPt ((2:ℝ)/d)) v
    have hv' : ∀ j,0≤v' j := conv_bin_nonneg _ ha ha1 _ hv
    have hs' : ∀ j,n+1<j→v' j=0 := fun j hj=>conv_bin_support _ _ _ hs j hj
    have hB' : moment 3 (n+1+ss.length) (lawAfter ss v')≤B := by
      simpa only [List.length_cons,lawAfter,show n+(ss.length+1)=n+1+ss.length by omega,v'] using hB
    have ih := chordExactRun_truncation base prices ths L M hLM B ss (n+1) v' hss hv' hs' hB'
    have hcur := (current_moment_le_final 3 n ((t,d)::ss) v hv hs).trans hB
    have hrow := rows_omitted_le L M n t d hd v hv hs (chordUpperRows base prices)
    have hrowB := hrow.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcur (Nat.cast_nonneg _)) (by positivity : (0:ℝ)≤4^L))
    have hstage := chord_stage_omitted base prices ths L M t d hLM v hv
    simp only [chordExactRun,List.length_cons,Nat.cast_add,Nat.cast_one]
    change _+chordExactRun base prices ths M ss v' ≤ _+chordExactRun base prices ths L ss v'+_
    rw [show ((ss.length:ℝ)+1)*(rowLinearMass (chordUpperRows base prices):ℝ)*B/(4:ℝ)^L =
      (ss.length:ℝ)*(rowLinearMass (chordUpperRows base prices):ℝ)*B/(4:ℝ)^L+
      (rowLinearMass (chordUpperRows base prices):ℝ)*B/(4:ℝ)^L by ring]
    linarith

end NDCSGeneral
