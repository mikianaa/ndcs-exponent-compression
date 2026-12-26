import NDCSGeneral.Mixed7GridDefs
import NDCSGeneral.RectanglePrefixSound
import NDCSGeneral.Average7Moments
import NDCSGeneral.Centre7No5Prefix
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
attribute [local irreducible] Average7Prefix.stages
set_option maxHeartbeats 0

noncomputable def mixed7v := lawAfter [(2,8)] delta0

theorem mixed7v_nonneg : ∀ j,0≤mixed7v j := by
  intro j
  exact lawAfter_nonneg [(2,8)] _ (by simp) (by intro j; unfold delta0; split_ifs <;> norm_num) j

theorem mixed7v_support : ∀ j,1<j→mixed7v j=0 := by
  intro j hj
  exact lawAfter_support [(2,8)] _ 0 (by intro i hi; simp [delta0,ne_of_gt hi]) j hj

theorem mixed7v_values : mixed7v 0=3/4 ∧ mixed7v 1=1/4 := by
  norm_num [mixed7v,lawAfter,conv,binPt,delta0,sum_range_succ]

theorem mixed7v_init_eq : ∀ j<48, (10^40:ℝ)*mixed7v j =
    ((if j=0 then 7500000000000000000000000000000000000000 else if j=1 then 2500000000000000000000000000000000000000 else 0:ℕ):ℝ) := by
  intro j hj
  rcases j with _|_|j
  · rw [mixed7v_values.1]; norm_num
  · rw [mixed7v_values.2]; norm_num
  · rw [mixed7v_support _ (by omega)]; simp

theorem mixed7_prefix_truncated (L : ℕ) (hL : 48≤L) (th : ℕ)
    (u : List ℕ) (hu : u.length=48)
    (hv : ∀ j<u.length,(10^40:ℝ)*mixed7v j≤u.getD j 0) :
    chordExactRun mixed7BaseRows mixed7Prices [(th:ℝ)/10^40] L Average7Prefix.stages.tail mixed7v≤
      ((chordRun mixed7BaseRows mixed7Prices [th] Average7Prefix.stages.tail u 0).2:ℝ)/10^40+1/10^12 := by
  let ss := Average7Prefix.stages.tail
  have he : Average7Prefix.stages=(2,8)::ss := by
    simp only [ss,Centre7No5.stages_cons,List.tail_cons]
  have hden : ∀ s∈ss,2≤s.2 := by
    intro s hs
    apply Average7Prefix.denominators
    rw [he]
    exact List.mem_cons_of_mem _ hs
  have hm : moment 3 (1+ss.length) (lawAfter ss mixed7v)≤12000000 := by
    have hh : lawAfter ss mixed7v=lawAfter Average7Prefix.stages delta0 := by
      rw [he]; rfl
    have hl : 1+ss.length=Average7Prefix.stages.length := by rw [he,List.length_cons]; omega
    rw [hh,hl,actual_moment_product]
    exact Average7Prefix.mom3_bound
  have htr := chordExactRun_truncation mixed7BaseRows mixed7Prices [(th:ℝ)/10^40] 48 L hL 12000000 ss 1 mixed7v
    hden mixed7v_nonneg mixed7v_support hm
  have hr := chordRun_sound mixed7BaseRows mixed7Prices [th] ss u 0 (fun j=>(10^40:ℝ)*mixed7v j) hden hv
  rw [hu] at hr
  simp only [Nat.cast_zero,zero_add] at hr
  have hth : ([th].map fun x=>(x:ℝ))=([(th:ℝ)/10^40]).map ((10^40:ℝ)*·) := by simp; ring
  rw [hth,chordExactRun_smul _ _ _ _ _ (by positivity)] at hr
  have hlen : ss.length≤5000 := by decide +kernel
  have hlenR : (ss.length:ℝ)≤5000 := by exact_mod_cast hlen
  norm_num [mixed7BaseRows,mixed7Prices,chordUpperRows,unshiftRows,rowLinearMass] at htr hr ⊢
  linarith

theorem mixed7_row_full_eq (t d M : ℕ) (v : ℕ→ℝ) :
    rowsExactOn mixed7FullRows t d (range M) v =
      rowsExactOn mixed7BaseRows t d (range M) v + diffRowsExact (mixed7Prices.getD 0 []) t d (range M) v := by
  rw [rowsExactOn_point,rowsExactOn_point,diffRowsExact_point,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  norm_num [mixed7FullRows,mixed7BaseRows,mixed7Prices,pointRowCost,diffPointCost,diffRowPhi,List.getD_cons_zero]
  ring

theorem mixed7_prefix_selected (L : ℕ) (hL : 48≤L) (T : Finset ℕ) (hcard : T.card≤3)
    (hT : T⊆range Average7Prefix.stages.tail.length) (th : ℕ)
    (u : List ℕ) (hu : u.length=48)
    (hv : ∀ j<u.length,(10^40:ℝ)*mixed7v j≤u.getD j 0) :
    (∑ k∈range Average7Prefix.stages.tail.length,
      rowsExactOn (if k∈T then mixed7FullRows else mixed7BaseRows)
        (Average7Prefix.stages.tail.getD k (0,2)).1 (Average7Prefix.stages.tail.getD k (0,2)).2 (range L)
        (lawAfter (Average7Prefix.stages.tail.take k) mixed7v))≤
      (((chordRun mixed7BaseRows mixed7Prices [th] Average7Prefix.stages.tail u 0).2+3*th:ℕ):ℝ)/10^40+1/10^12 := by
  classical
  let ss := Average7Prefix.stages.tail
  let B (k : ℕ) := rowsExactOn mixed7BaseRows (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (range L) (lawAfter (ss.take k) mixed7v)
  let Q (k : ℕ) := diffRowsExact (mixed7Prices.getD 0 []) (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (range L) (lawAfter (ss.take k) mixed7v)
  have hcut := mixed7_prefix_truncated L hL th u hu hv
  rw [chordExactRun_sum_prefix] at hcut
  have he (k : ℕ) : chordExactStage mixed7BaseRows mixed7Prices [(th:ℝ)/10^40] L
      (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (lawAfter (ss.take k) mixed7v)=B k+pos (Q k-th/10^40) := by
    simp [chordExactStage,mixed7Prices,B,Q]
  change (∑ k∈range ss.length,chordExactStage mixed7BaseRows mixed7Prices [(th:ℝ)/10^40] L
      (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (lawAfter (ss.take k) mixed7v))≤_ at hcut
  simp_rw [he,sum_add_distrib] at hcut
  have hq := threshold_sum_le (range ss.length) T hT 3 hcard Q ((th:ℝ)/10^40) (by positivity)
  have hsum : (∑ k∈range ss.length,if k∈T then Q k else 0)=∑ k∈T,Q k := by
    rw [←sum_filter]; congr 1; ext k
    simp only [mem_filter,mem_range]
    exact ⟨fun h=>h.2,fun h=>⟨mem_range.mp (hT h),h⟩⟩
  have he' (k : ℕ) : rowsExactOn (if k∈T then mixed7FullRows else mixed7BaseRows)
      (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (range L) (lawAfter (ss.take k) mixed7v)=
      B k+(if k∈T then Q k else 0) := by
    by_cases hk : k∈T <;> simp [hk,B,Q,mixed7_row_full_eq]
  change (∑ k∈range ss.length,rowsExactOn _ (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (range L) (lawAfter (ss.take k) mixed7v))≤_
  simp_rw [he',sum_add_distrib,hsum]
  push_cast
  linarith
end NDCSGeneral
