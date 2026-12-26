import NDCSGeneral.ChordGridProgram
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid

noncomputable def diffRowPhi (t d r h j : ℕ) : ℝ :=
  rowPhi t d 0 h j-rowPhi t d r h j

theorem diffRowPhi_nonneg (t d r h j : ℕ) : 0≤diffRowPhi t d r h j := by
  unfold diffRowPhi rowPhi NDCS.pos
  apply sub_nonneg.mpr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  apply max_le_max _ le_rfl
  norm_num

noncomputable def diffRowsExact (rows : List Row) (t d : ℕ) (S : Finset ℕ) (v : ℕ → ℝ) : ℝ :=
  (rows.map fun r=>(r.w:ℝ)*∑ j∈S,v j*diffRowPhi t d r.r r.h j).sum

theorem rowA_shift_le (t r : ℕ) (u : List ℕ) (h : ℕ) :
    rowA t r u h 0≤rowA t 0 u h 0 := by
  rw [rowA_eq,rowA_eq]
  simp only [zero_add,mul_zero,Nat.sub_zero]
  apply sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem diff_row_sound (u : List ℕ) (v : ℕ → ℝ)
    (hv : ∀ j<u.length,v j≤u.getD j 0)
    (t d : ℕ) (hd : 0<d) (r : Row) :
    (r.w:ℝ)*(∑ j∈range u.length,v j*diffRowPhi t d r.r r.h j)≤
      (cdiv (r.w*(rowA t 0 u (2*r.h) 0-rowA t r.r u (2*r.h) 0)) d:ℕ) := by
  refine le_trans ?_ (le_cdiv _ _ hd)
  rw [Nat.cast_mul,Nat.cast_sub (rowA_shift_le _ _ _ _),rowA_eq,rowA_eq]
  simp only [Nat.cast_add,Nat.cast_zero,zero_add,Nat.cast_sum,Nat.cast_mul]
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  rw [mul_sum,←sum_sub_distrib,mul_sum,sum_div]
  apply sum_le_sum
  intro j hj
  have hp := diffRowPhi_nonneg t d r.r r.h j
  have hvj := hv j (mem_range.mp hj)
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvj hp) (Nat.cast_nonneg r.w)
  unfold diffRowPhi rowPhi at hh
  rw [natSub_cast,natSub_cast]
  have he : ((2*r.h*2^j:ℕ):ℝ)=2*(r.h:ℝ)*2^j := by push_cast; ring
  rw [he]
  convert hh using 1 <;> ring

theorem diffRowsCost_sound (u : List ℕ) (v : ℕ → ℝ)
    (hv : ∀ j<u.length,v j≤u.getD j 0) (t d : ℕ) (hd : 0<d) :
    ∀ (rows : List Row) (a : ℕ),
      (a:ℝ)+diffRowsExact rows t d (range u.length) v≤(diffRowsCost u t d rows a:ℕ)
  | [],a=>by simp [diffRowsExact,diffRowsCost]
  | r::rs,a=>by
    simp only [diffRowsCost,force_eq]
    have h1 := diff_row_sound u v hv t d hd r
    have h2 := diffRowsCost_sound u v hv t d hd rs
      (a+cdiv (r.w*(rowA t 0 u (2*r.h) 0-rowA t r.r u (2*r.h) 0)) d)
    simp only [diffRowsExact,List.map_cons,List.sum_cons]
    push_cast at h2
    unfold diffRowsExact at h2
    linarith

theorem threshold_sum_le {α : Type*} (S T : Finset α) (hTS : T⊆S)
    (n : ℕ) (hcard : T.card≤n) (price : α → ℝ) (threshold : ℝ)
    (hthr : 0≤threshold) :
    (∑ k∈T,price k)≤n*threshold+∑ k∈S,pos (price k-threshold) := by
  have h : (∑ k∈T,price k)≤∑ k∈T,(threshold+pos (price k-threshold)) := by
    apply sum_le_sum
    intro k hk
    have hh := le_max_left (price k-threshold) 0
    unfold pos
    linarith
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have hcr : (T.card:ℝ)≤n := by exact_mod_cast hcard
  have hsum := sum_le_sum_of_subset_of_nonneg hTS (fun k hk _=>pos_nonneg (price k-threshold))
  linarith [mul_le_mul_of_nonneg_right hcr hthr]

theorem threshold_round_sound (p : ℝ) (P t : ℕ) (hp : p≤P) :
    pos (p-(t:ℝ))≤(P-t:ℕ) := by
  unfold pos
  by_cases h : t≤P
  · rw [Nat.cast_sub h]
    apply max_le <;> linarith [show (t:ℝ)≤P by exact_mod_cast h]
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    push_cast
    apply max_le <;> linarith [show (P:ℝ)≤t by exact_mod_cast (by omega : P≤t)]


noncomputable def chordExactStage (base : List Row) (prices : List (List Row)) (thresholds : List ℝ)
    (L t d : ℕ) (v : ℕ → ℝ) : ℝ :=
  rowsExactOn base t d (range L) v+
    ((prices.zip thresholds).map fun z=>pos (diffRowsExact z.1 t d (range L) v-z.2)).sum

theorem chordPriceSum_sound (u : List ℕ) (v : ℕ → ℝ)
    (hv : ∀ j<u.length,v j≤u.getD j 0) (t d : ℕ) (hd : 0<d) :
    ∀ (prices : List (List Row)) (thresholds : List ℕ),
      ((prices.zip (thresholds.map fun x=>(x:ℝ))).map fun z=>
        pos (diffRowsExact z.1 t d (range u.length) v-z.2)).sum≤
      (((prices.zip thresholds).map fun z=>diffRowsCost u t d z.1 0-z.2).sum:ℕ)
  | [],_=>by simp
  | p::ps,[]=>by simp
  | p::ps,th::ths=>by
    have h := diffRowsCost_sound u v hv t d hd p 0
    simp only [Nat.cast_zero,zero_add] at h
    have hh := threshold_round_sound _ _ th h
    have hi := chordPriceSum_sound u v hv t d hd ps ths
    simp only [List.map_cons,List.zip_cons_cons,List.sum_cons,Nat.cast_add]
    exact add_le_add hh hi

theorem chordStage_sound (base : List Row) (prices : List (List Row)) (thresholds : List ℕ)
    (u : List ℕ) (v : ℕ → ℝ) (hv : ∀ j<u.length,v j≤u.getD j 0) (t d : ℕ) (hd : 0<d) :
    chordExactStage base prices (thresholds.map fun x=>(x:ℝ)) u.length t d v ≤
      (chordStage base prices thresholds u t d:ℕ) := by
  unfold chordExactStage chordStage
  push_cast
  have h := rowsCost_sound u v hv t d hd base 0
  simp only [Nat.cast_zero,zero_add] at h
  have h2 := chordPriceSum_sound u v hv t d hd prices thresholds
  push_cast at h2
  exact add_le_add h h2

noncomputable def chordExactRun (base : List Row) (prices : List (List Row)) (thresholds : List ℝ) (L : ℕ) :
    List Stage → (ℕ → ℝ) → ℝ
  | [],_=>0
  | (t,d)::ss,v=>chordExactStage base prices thresholds L t d v+
    chordExactRun base prices thresholds L ss (conv (binPt ((2:ℝ)/d)) v)

theorem chordRun_sound (base : List Row) (prices : List (List Row)) (thresholds : List ℕ) :
    ∀ (ss : List Stage) (u : List ℕ) (acc : ℕ) (v : ℕ → ℝ),
      (∀ s∈ss,2≤s.2) → (∀ j<u.length,v j≤u.getD j 0) →
      (acc:ℝ)+chordExactRun base prices (thresholds.map fun x=>(x:ℝ)) u.length ss v≤
      ((chordRun base prices thresholds ss u acc).2:ℕ)
  | [],_,_,_,_,_=>by simp [chordExactRun,chordRun]
  | (t,d)::ss,u,acc,v,hd,hv=>by
    have hd2 := hd (t,d) List.mem_cons_self
    let u' := strictList (step u 1 1 d 1)
    have hlu : u'.length=u.length := by simp [u',strictList_eq,step_length]
    have hv' : ∀ j<u'.length,conv (binPt ((2:ℝ)/d)) v j≤u'.getD j 0 := by
      intro j hj
      rw [hlu] at hj
      have h := step_one_dominates 1 1 d (by omega) (by simpa using hd2) u v hv j hj
      simpa [u',strictList_eq] using h
    have hi := chordRun_sound base prices thresholds ss u' (acc+chordStage base prices thresholds u t d)
      (conv (binPt ((2:ℝ)/d)) v) (fun s hs=>hd s (List.mem_cons_of_mem _ hs)) hv'
    rw [hlu] at hi
    have h := chordStage_sound base prices thresholds u v hv t d (by omega)
    simp only [chordExactRun,chordRun,force_eq]
    push_cast at hi
    linarith

theorem diffRowsExact_smul (rows : List Row) (t d : ℕ) (S : Finset ℕ) (v : ℕ → ℝ) (c : ℝ) :
    diffRowsExact rows t d S (fun j=>c*v j)=c*diffRowsExact rows t d S v := by
  induction rows with
  | nil=>simp [diffRowsExact]
  | cons r rs ih=>
    simp only [diffRowsExact,List.map_cons,List.sum_cons] at ih ⊢
    have he : (∑ j∈S,c*v j*diffRowPhi t d r.r r.h j)=c*(∑ j∈S,v j*diffRowPhi t d r.r r.h j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      ring
    rw [he,ih]
    ring

theorem chordExactRun_smul (base : List Row) (prices : List (List Row)) (thresholds : List ℝ)
    (L : ℕ) (c : ℝ) (hc : 0≤c) :
    ∀ (ss : List Stage) (v : ℕ → ℝ),
      chordExactRun base prices (thresholds.map (c*·)) L ss (fun j=>c*v j)=
        c*chordExactRun base prices thresholds L ss v
  | [],_=>by simp [chordExactRun]
  | (t,d)::ss,v=>by
    have he : conv (binPt ((2:ℝ)/d)) (fun j=>c*v j)=fun j=>c*conv (binPt ((2:ℝ)/d)) v j := by
      funext j
      exact conv_smul _ _ _ _
    simp only [chordExactRun,he,chordExactRun_smul base prices thresholds L c hc ss]
    unfold chordExactStage
    rw [rowsExactOn_smul]
    have h : ∀ (prices : List (List Row)) (thresholds : List ℝ),
      ((prices.zip (thresholds.map (c*·))).map fun z=>pos (diffRowsExact z.1 t d (range L) (fun j=>c*v j)-z.2)).sum=
      c*((prices.zip thresholds).map fun z=>pos (diffRowsExact z.1 t d (range L) v-z.2)).sum := by
        intro ps ths
        induction ps generalizing ths with
        | nil=>simp
        | cons p ps ih=>
          cases ths with
          | nil=>simp
          | cons th ths=>
            simp only [List.map_cons,List.zip_cons_cons,List.sum_cons]
            rw [ih,diffRowsExact_smul]
            rw [← mul_sub,show pos (c*(diffRowsExact p t d (range L) v-th))=c*pos (diffRowsExact p t d (range L) v-th) by
              unfold pos
              by_cases hpos : 0≤diffRowsExact p t d (range L) v-th
              · rw [max_eq_left (mul_nonneg hc hpos),max_eq_left hpos]
              · have hn : diffRowsExact p t d (range L) v-th≤0 := le_of_not_ge hpos
                rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hn),max_eq_right hn,mul_zero]]
            ring
    rw [h]
    ring

end NDCSGeneral
