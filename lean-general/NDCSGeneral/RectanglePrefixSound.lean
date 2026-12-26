import NDCSGeneral.RectangleChordLaw
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
attribute [local irreducible] Centre5FourPrefix.gStages chordRun

theorem chordExactRun_sum_prefix (base : List Row) (prices : List (List Row)) (ths : List ℝ) (L : ℕ) :
    ∀ (ss : List Stage) (v : ℕ → ℝ),
      chordExactRun base prices ths L ss v =
      ∑ k∈range ss.length,chordExactStage base prices ths L (ss.getD k (0,2)).1
        (ss.getD k (0,2)).2 (lawAfter (ss.take k) v)
  | [],_=>by simp [chordExactRun]
  | (t,d)::ss,v=>by
    rw [chordExactRun,chordExactRun_sum_prefix base prices ths L ss]
    simp only [List.length_cons,sum_range_succ',List.getD_cons_succ,List.getD_cons_zero,List.take_succ_cons,List.take_zero,lawAfter]
    ring

theorem chord_prefix_truncated_sound (two : Bool) (thresholds : List ℕ) (L : ℕ) (hL : 48≤L) :
    chordExactRun (rectBase two) (rectPrices two) (thresholds.map fun x=>(x:ℝ)/10^40)
        L Centre5FourPrefix.gStages delta0≤
      ((chordRun (rectBase two) (rectPrices two) thresholds Centre5FourPrefix.gStages (initial (10^40) 48) 0).2:ℝ)/10^40+
        1/10^12 := by
  have hnon : ∀ j,0≤delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hs : ∀ j,0<j→delta0 j=0 := by intro j hj; simp [delta0,ne_of_gt hj]
  have hm : moment 3 (0+Centre5FourPrefix.gStages.length)
      (lawAfter Centre5FourPrefix.gStages delta0)≤26000000 := by
    rw [zero_add,actual_moment_product]
    exact Centre5FourPrefix.gMoment3
  have htr := chordExactRun_truncation (rectBase two) (rectPrices two)
    (thresholds.map fun x=>(x:ℝ)/10^40) 48 L hL 26000000 Centre5FourPrefix.gStages 0 delta0
    Centre5FourPrefix.gDenom hnon hs hm
  have hv : ∀ j<(initial (10^40) 48).length,(10^40:ℝ)*delta0 j≤(initial (10^40) 48).getD j 0 := by
    intro j hj
    cases j with
    | zero=>norm_num [initial,delta0]
    | succ j=>simp only [delta0,if_neg (Nat.succ_ne_zero j),mul_zero]; positivity
  have hr := chordRun_sound (rectBase two) (rectPrices two) thresholds Centre5FourPrefix.gStages
    (initial (10^40) 48) 0 (fun j=>(10^40:ℝ)*delta0 j) Centre5FourPrefix.gDenom hv
  rw [initial_length _ _ (by decide)] at hr
  simp only [Nat.cast_zero,zero_add] at hr
  have he : (thresholds.map fun x=>(x:ℝ))=(thresholds.map fun x=>(x:ℝ)/10^40).map ((10^40:ℝ)*·) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    simp [Function.comp_def]; ring
  rw [he,chordExactRun_smul _ _ _ _ _ (by positivity)] at hr
  have helen : Centre5FourPrefix.gStages.length≤5000 := by decide +kernel
  have helenR : (Centre5FourPrefix.gStages.length:ℝ)≤5000 := by exact_mod_cast helen
  cases two <;>
    norm_num [rectBase,rectPrices,chordUpperRows,unshiftRows,no15Base,no15Prices,two15Base,two15Prices,rowLinearMass] at htr hr ⊢ <;> linarith

theorem rectangle_prefix_selected (two : Bool) (L : ℕ) (hL : 48≤L)
    (T₁ T₂ T₃ : Finset ℕ) (n₁ n₂ n₃ : ℕ)
    (h₁ : T₁.card≤n₁) (h₂ : T₂.card≤n₂) (h₃ : T₃.card≤n₃)
    (hT₁ : T₁⊆range Centre5FourPrefix.gStages.length)
    (hT₂ : T₂⊆range Centre5FourPrefix.gStages.length)
    (hT₃ : T₃⊆range Centre5FourPrefix.gStages.length)
    (th₁ th₂ th₃ : ℕ) :
    (∑ k∈range Centre5FourPrefix.gStages.length,selectedChord two (decide (k∈T₁)) (decide (k∈T₂)) (decide (k∈T₃))
      (Centre5FourPrefix.gStages.getD k (0,2)).1 (Centre5FourPrefix.gStages.getD k (0,2)).2 L
      (lawAfter (Centre5FourPrefix.gStages.take k) delta0)) ≤
    (((chordRun (rectBase two) (rectPrices two) [th₁,th₂,th₃] Centre5FourPrefix.gStages (initial (10^40) 48) 0).2+
      n₁*th₁+n₂*th₂+n₃*th₃:ℕ):ℝ)/10^40+1/10^12 := by
  classical
  let ss := Centre5FourPrefix.gStages
  let B (k : ℕ) := rowsExactOn (rectBase two) (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (range L) (lawAfter (ss.take k) delta0)
  let Q (j k : ℕ) := diffRowsExact ((rectPrices two).getD j []) (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (range L) (lawAfter (ss.take k) delta0)
  have hcut := chord_prefix_truncated_sound two [th₁,th₂,th₃] L hL
  rw [chordExactRun_sum_prefix] at hcut
  have he (k : ℕ) : chordExactStage (rectBase two) (rectPrices two) ([th₁,th₂,th₃].map fun x=>(x:ℝ)/10^40) L
      (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (lawAfter (ss.take k) delta0) =
      B k+pos (Q 0 k-th₁/10^40)+pos (Q 1 k-th₂/10^40)+pos (Q 2 k-th₃/10^40) := by
    cases two <;> simp [chordExactStage,rectPrices,no15Prices,two15Prices,B,Q] <;> ring
  have hsum : (∑ k∈range ss.length,chordExactStage (rectBase two) (rectPrices two) ([th₁,th₂,th₃].map fun x=>(x:ℝ)/10^40) L
      (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (lawAfter (ss.take k) delta0))=
      (∑ k∈range ss.length,(B k+pos (Q 0 k-th₁/10^40)+pos (Q 1 k-th₂/10^40)+pos (Q 2 k-th₃/10^40))) :=
    sum_congr rfl (fun k _=>he k)
  change (∑ k∈range ss.length,chordExactStage (rectBase two) (rectPrices two) ([th₁,th₂,th₃].map fun x=>(x:ℝ)/10^40) L
      (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (lawAfter (ss.take k) delta0))≤_ at hcut
  rw [hsum] at hcut
  simp only [sum_add_distrib] at hcut
  have hq₁ := threshold_sum_le (range ss.length) T₁ hT₁ n₁ h₁ (Q 0) ((th₁:ℝ)/10^40) (by positivity)
  have hq₂ := threshold_sum_le (range ss.length) T₂ hT₂ n₂ h₂ (Q 1) ((th₂:ℝ)/10^40) (by positivity)
  have hq₃ := threshold_sum_le (range ss.length) T₃ hT₃ n₃ h₃ (Q 2) ((th₃:ℝ)/10^40) (by positivity)
  have hf (T : Finset ℕ) (hT : T⊆range ss.length) (j : ℕ) :
      (∑ k∈range ss.length,if k∈T then Q j k else 0)=∑ k∈T,Q j k := by
    rw [←sum_filter]
    congr 1
    ext k
    simp only [mem_filter,mem_range]
    exact ⟨fun h=>h.2,fun h=>⟨mem_range.mp (hT h),h⟩⟩
  change (∑ k∈range ss.length,(B k+(if decide (k∈T₁) then Q 0 k else 0)+
    (if decide (k∈T₂) then Q 1 k else 0)+(if decide (k∈T₃) then Q 2 k else 0)))≤_
  simp only [decide_eq_true_eq,sum_add_distrib,hf T₁ hT₁,hf T₂ hT₂,hf T₃ hT₃]
  push_cast
  linarith
end NDCSGeneral
