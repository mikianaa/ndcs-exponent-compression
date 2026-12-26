/- For arbitrary ordered centres, compare their actual ordinary schedule
   to a verified numerical superlist. All fictitious primes are handled
   only by scalar monotonicity, not by arithmetic coordinate duplication. -/
import NDCSGeneral.GeneralTwoCoreSchedule

namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid CertStep Average7Prefix Centre7No5
set_option maxRecDepth 100000
set_option maxHeartbeats 300000
attribute [local irreducible] stages stagesNo5

theorem ordinarySchedule_sublist57 (qs : List ℕ) :
    (ordinarySchedule 5 7 qs).Sublist (stagesNo5++qs.map fun q => (q,q)) := by
  unfold ordinarySchedule fullSchedule
  rw [List.filter_cons_of_neg (by decide),List.filter_cons_of_neg (by decide)]
  exact List.filter_sublist

theorem ordinarySchedule_sublist511 (qs : List ℕ) :
    (ordinarySchedule 5 11 qs).Sublist (Centres511.gStages++qs.map fun q => (q,q)) := by
  unfold ordinarySchedule fullSchedule primeScheduleNo5
  rw [Centres511.stage_relation,Centres511.gStage_cons,List.cons_append,List.cons_append]
  rw [List.filter_cons_of_neg (by decide),List.filter_cons_of_pos (by decide),List.filter_cons_of_neg (by decide)]
  exact List.Sublist.cons_cons _ List.filter_sublist

theorem ordinarySchedule_sublist5Ge13 (r : ℕ) (qs : List ℕ) :
    (ordinarySchedule 5 r qs).Sublist (Centres5Ge13.gStages++qs.map fun q => (q,q)) := by
  unfold ordinarySchedule fullSchedule primeScheduleNo5
  rw [Centres5Ge13.stage_relation,List.cons_append,List.filter_cons_of_neg (by simp [stagePrime])]
  exact List.filter_sublist

theorem ordinarySchedule_sublist7Ge11 (r : ℕ) (hr : 11≤r) (qs : List ℕ) :
    (ordinarySchedule 7 r qs).Sublist (Centres7Ge11.gStages++qs.map fun q => (q,q)) := by
  unfold ordinarySchedule fullSchedule primeScheduleNo5
  rw [Centres7Ge11.stage_relation,stages_cons,List.cons_append]
  rw [List.filter_cons_of_pos (by simp [stagePrime,show r≠5 by omega,show 5≠r by omega]),
    List.filter_cons_of_neg (by simp [stagePrime])]
  exact List.Sublist.cons_cons _ List.filter_sublist

theorem ordinarySchedule_sublistGe11Ge13 (p r : ℕ) (qs : List ℕ) :
    (ordinarySchedule p r qs).Sublist (CentresGe11Ge13.gStages++qs.map fun q => (q,q)) := by
  unfold ordinarySchedule fullSchedule primeScheduleNo5
  rw [CentresGe11Ge13.stage_relation,List.cons_append,List.cons_append]
  exact List.filter_sublist

def twoStarRows (r₁ r₂ : ℕ) : List Row :=
  [⟨(r₁-1)*(r₂-1),1,0⟩,⟨(r₂-1)+(r₁-1),3,0⟩,⟨1,9,0⟩]

theorem twoStar_exactRun_rows (r₁ r₂ M : ℕ) :
    ∀ (ss : List Stage) (v : ℕ → ℝ),
      exactRun (twoCoreRows r₁ r₂ 2 2 4) M ss v=exactRun (twoStarRows r₁ r₂) M ss v
  | [],_ => rfl
  | (t,d)::ss,v => by
    simp only [exactRun,twoStar_exactRun_rows r₁ r₂ M ss]
    simp only [twoCoreRows,twoStarRows,rowsExactOn,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,Nat.cast_add]
    norm_num
    ring

theorem numerical_sublist_upper (rows : List Row) (r₁ r₂ : ℕ)
    (xs ys : List Stage) (hsub : xs.Sublist ys) (hden : ∀ s∈ys, 2≤s.2)
    (h : 4/((r₁:ℝ)*r₂)+exactRun rows (ys.length+1) ys delta0/((r₁:ℝ)*r₂)<1) :
    4/((r₁:ℝ)*r₂)+exactRun rows (xs.length+1) xs delta0/((r₁:ℝ)*r₂)<1 := by
  have hh := exactRun_full_sublist rows hsub hden
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right hh (mul_nonneg (Nat.cast_nonneg r₁) (Nat.cast_nonneg r₂)))).trans_lt h

/-- The five size choices in the manuscript. -/
def TwoStarSizes (p r r₁ r₂ : ℕ) : Prop :=
  (p=5 ∧ r=7 ∧ r₁=3 ∧ r₂=5) ∨
  (p=5 ∧ r=11 ∧ r₁=3 ∧ r₂=9) ∨
  (p=5 ∧ 13≤r ∧ r₁=3 ∧ r₂=11) ∨
  (p=7 ∧ 11≤r ∧ r₁=5 ∧ r₂=9) ∨
  (11≤p ∧ 13≤r ∧ r₁=9 ∧ r₂=11)

theorem twoStarSizes_available (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (h5 : 5≤p) (hlt : p<r) :
    ∃ r₁ r₂, TwoStarSizes p r r₁ r₂ ∧ 2≤r₁ ∧ 2≤r₂ ∧ r₁≤p-2 ∧ r₂≤r-2 := by
  have hsmall (x : ℕ) (hx : x.Prime) (h5 : 5≤x) : x=5 ∨ x=7 ∨ 11≤x := by
    by_contra! h
    have he : x=6 ∨ x=8 ∨ x=9 ∨ x=10 := by omega
    rcases he with h | h | h | h <;> rw [h] at hx <;> norm_num at hx
  have h12 (x : ℕ) (hx : x.Prime) (h11 : 11<x) : 13≤x := by
    by_contra! h
    have he : x=12 := by omega
    rw [he] at hx
    norm_num at hx
  rcases hsmall p hp h5 with h | h | h
  · rcases hsmall r hr (by omega) with h' | h' | h'
    · omega
    · exact ⟨3,5,Or.inl ⟨h,h',rfl,rfl⟩,by omega,by omega,by omega,by omega⟩
    · by_cases hh : r=11
      · exact ⟨3,9,Or.inr (Or.inl ⟨h,hh,rfl,rfl⟩),by omega,by omega,by omega,by omega⟩
      · have h13 := h12 r hr (by omega)
        exact ⟨3,11,Or.inr (Or.inr (Or.inl ⟨h,h13,rfl,rfl⟩)),by omega,by omega,by omega,by omega⟩
  · rcases hsmall r hr (by omega) with h' | h' | h'
    · omega
    · omega
    · exact ⟨5,9,Or.inr (Or.inr (Or.inr (Or.inl ⟨h,h',rfl,rfl⟩))),by omega,by omega,by omega,by omega⟩
  · have h13 := h12 r hr (by omega)
    exact ⟨9,11,Or.inr (Or.inr (Or.inr (Or.inr ⟨h,h13,rfl,rfl⟩))),by omega,by omega,by omega,by omega⟩

theorem generalTwoStar_numerical (p r r₁ r₂ : ℕ) (hsizes : TwoStarSizes p r r₁ r₂)
    (hi : ℕ) (hhi : 48611≤hi) (qs : List ℕ) (hs : qs.Pairwise (· < ·))
    (hmem : ∀ q∈qs, q∈primesBetween 48611 hi) :
    4/((r₁:ℝ)*r₂)+exactRun (twoCoreRows r₁ r₂ 2 2 4)
      ((ordinarySchedule p r qs).length+1) (ordinarySchedule p r qs) delta0/((r₁:ℝ)*r₂)<1 := by
  have hq : ∀ q∈qs, 2≤q := fun q h => ((mem_filter.mp (hmem q h)).2).two_le
  rw [twoStar_exactRun_rows]
  rcases hsizes with h | h | h | h | h
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    let ys := stagesNo5++qs.map (fun q => (q,q))
    have hL : 48≤ys.length+1 := by
      have h : 48≤stagesNo5.length := by decide +kernel
      simp [ys]; omega
    have hden : ∀ s∈ys, 2≤s.2 := by
      intro s hs
      rcases List.mem_append.mp hs with h | h
      · exact denominatorsNo5 s h
      · obtain ⟨q,hq',rfl⟩ := List.mem_map.mp h; exact hq q hq'
    apply numerical_sublist_upper _ _ _ _ ys (ordinarySchedule_sublist57 qs) hden
    have hn := Centres57.gridNumerical (ys.length+1) hi hL hhi qs hs hmem
    norm_num [twoStarRows,Centres57.gridRows] at hn ⊢
    exact hn
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    let ys := Centres511.gStages++qs.map (fun q => (q,q))
    have hL : 48≤ys.length+1 := by
      have h : 48≤Centres511.gStages.length := by decide +kernel
      simp [ys]; omega
    have hden : ∀ s∈ys, 2≤s.2 := by
      intro s hs
      rcases List.mem_append.mp hs with h | h
      · exact Centres511.gDenom s h
      · obtain ⟨q,hq',rfl⟩ := List.mem_map.mp h; exact hq q hq'
    apply numerical_sublist_upper _ _ _ _ ys (ordinarySchedule_sublist511 qs) hden
    have hn := Centres511.gridNumerical (ys.length+1) hi hL hhi qs hs hmem
    norm_num [twoStarRows,Centres511.gridRows] at hn ⊢
    exact hn
  · rcases h with ⟨rfl,hr,rfl,rfl⟩
    let ys := Centres5Ge13.gStages++qs.map (fun q => (q,q))
    have hL : 48≤ys.length+1 := by
      have h : 48≤Centres5Ge13.gStages.length := by decide +kernel
      simp [ys]; omega
    have hden : ∀ s∈ys, 2≤s.2 := by
      intro s hs
      rcases List.mem_append.mp hs with h | h
      · exact Centres5Ge13.gDenom s h
      · obtain ⟨q,hq',rfl⟩ := List.mem_map.mp h; exact hq q hq'
    apply numerical_sublist_upper _ _ _ _ ys (ordinarySchedule_sublist5Ge13 r qs) hden
    have hn := Centres5Ge13.gridNumerical (ys.length+1) hi hL hhi qs hs hmem
    norm_num [twoStarRows,Centres5Ge13.gridRows] at hn ⊢
    exact hn
  · rcases h with ⟨rfl,hr,rfl,rfl⟩
    let ys := Centres7Ge11.gStages++qs.map (fun q => (q,q))
    have hL : 48≤ys.length+1 := by
      have h : 48≤Centres7Ge11.gStages.length := by decide +kernel
      simp [ys]; omega
    have hden : ∀ s∈ys, 2≤s.2 := by
      intro s hs
      rcases List.mem_append.mp hs with h | h
      · exact Centres7Ge11.gDenom s h
      · obtain ⟨q,hq',rfl⟩ := List.mem_map.mp h; exact hq q hq'
    apply numerical_sublist_upper _ _ _ _ ys (ordinarySchedule_sublist7Ge11 r hr qs) hden
    have hn := Centres7Ge11.gridNumerical (ys.length+1) hi hL hhi qs hs hmem
    norm_num [twoStarRows,Centres7Ge11.gridRows] at hn ⊢
    exact hn
  · rcases h with ⟨hp,hr,rfl,rfl⟩
    let ys := CentresGe11Ge13.gStages++qs.map (fun q => (q,q))
    have hL : 48≤ys.length+1 := by
      have h : 48≤CentresGe11Ge13.gStages.length := by decide +kernel
      simp [ys]; omega
    have hden : ∀ s∈ys, 2≤s.2 := by
      intro s hs
      rcases List.mem_append.mp hs with h | h
      · exact CentresGe11Ge13.gDenom s h
      · obtain ⟨q,hq',rfl⟩ := List.mem_map.mp h; exact hq q hq'
    apply numerical_sublist_upper _ _ _ _ ys (ordinarySchedule_sublistGe11Ge13 p r qs) hden
    have hn := CentresGe11Ge13.gridNumerical (ys.length+1) hi hL hhi qs hs hmem
    norm_num [twoStarRows,CentresGe11Ge13.gridRows] at hn ⊢
    exact hn

end NDCSGeneral
