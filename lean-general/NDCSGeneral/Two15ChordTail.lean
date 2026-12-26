import NDCSGeneral.Two15ChordTailData
import NDCSGeneral.BinomialTailComplete
import NDCSGeneral.MoreSublist
namespace NDCSGeneral
namespace Two15ChordTail
open NDCS Finset CertStep GridCert SquarefreeGrid Centre7No5
open BinomialTail
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] Centre5FourPrefix.gStages blocks blockRun run

theorem prefix_mass : ∀ j<48,(10^40:ℝ)*lawAfter Centre5FourPrefix.gStages delta0 j≤Centre5FourPrefix.gSt20.1.getD j 0 := by
  intro j hj
  have hv : ∀ i<(initial (10^40) 48).length,
      (10^40:ℝ)*delta0 i≤(initial (10^40) 48).getD i 0 := by
    intro i hi
    cases i with
    | zero => norm_num [initial,delta0]
    | succ i => simp only [delta0,if_neg (Nat.succ_ne_zero i),mul_zero]; positivity
  have h := run_mass_sound Centre5FourPrefix.gridRows Centre5FourPrefix.gStages Centre5FourPrefix.gStart.1 0 (fun j=>(10^40:ℝ)*delta0 j)
    Centre5FourPrefix.gDenom hv j (by change j<(initial (10^40) 48).length; rw [initial_length _ _ (by decide)]; exact hj)
  rw [lawAfter_smul] at h
  change _ ≤ ((run Centre5FourPrefix.gridRows Centre5FourPrefix.gStages Centre5FourPrefix.gStart.1 Centre5FourPrefix.gStart.2).1.getD j 0 : ℝ) at h
  rw [Centre5FourPrefix.gRun_all] at h
  exact h

theorem prefixBlockMoment :
    moment 3 (Centre5FourPrefix.gStages.length+(blockStages blocks).length)
      (lawAfter (blockStages blocks) (lawAfter Centre5FourPrefix.gStages delta0))≤28600000000 := by
  have h0 : ∀ j,Centre5FourPrefix.gStages.length<j → lawAfter Centre5FourPrefix.gStages delta0 j=0 := by
    intro j hj
    exact lawAfter_support _ _ 0 (by intro j hj; simp [delta0,ne_of_gt hj]) j (by simpa using hj)
  rw [lawAfter_moment 3 _ _ _ h0,actual_moment_product]
  have h := mul_le_mul blocksMoment Centre5FourPrefix.gMoment3 (momentProduct_nonneg _ _) (by norm_num : (0:ℝ)≤1100)
  norm_num at h
  linarith

theorem blockLength57_le : (blockStages blocks).length≤3000000 := by
  rw [block_count_length]
  decide +kernel

theorem gridRows_prefix (M : ℕ)
    (hM : Centre5FourPrefix.gStages.length+(blockStages blocks).length+1≤M) (h48 : 48≤M) :
    exactRun gridRows M (blockStages blocks) (lawAfter Centre5FourPrefix.gStages delta0)<(12:ℝ)/1000 := by
  let v := lawAfter Centre5FourPrefix.gStages delta0
  have hnon : ∀ j,0≤delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hv : ∀ j,0≤v j := lawAfter_nonneg _ _ Centre5FourPrefix.gDenom hnon
  have hs : ∀ j,Centre5FourPrefix.gStages.length<j→v j=0 := by
    intro j hj
    exact lawAfter_support _ _ 0 (by intro j hj; simp [delta0,ne_of_gt hj]) j (by simpa using hj)
  have hm : ∀ j<48,((10^40:ℕ):ℝ)*v j≤start57.1.getD j 0 := by
    intro j hj
    have hh := prefix_mass j hj
    norm_num [v,start57] at hh ⊢
    exact hh
  have h := blockRun_sound gridRows (10^40) 48 M (by decide) 28600000000 (by norm_num)
    blocks _ start57.1 start57.2 v blocks_lo hM h48 (by decide) hv hs hm prefixBlockMoment
  rw [bRunAll] at h
  have hrow : rowLinearMass gridRows=12 := by decide
  rw [hrow] at h
  have ha : start57.2=0 := rfl
  rw [ha] at h
  have hb : (bSt8.2:ℝ)/(10^40:ℝ)<(1150:ℝ)/100000 := by norm_num [bSt8]
  have hlen : ((blockStages blocks).length:ℝ)≤3000000 := by exact_mod_cast blockLength57_le
  norm_num at h hb ⊢
  linarith

theorem gridRows_final (M hi : ℕ) (hhi : 33554432≤hi)
    (qs : List ℕ) (hs : qs.Pairwise (·<·)) (hmem : ∀ q∈qs,q∈primesBetween 33554432 hi) :
    exactRun gridRows M (qs.map fun q => (q,q))
      (lawAfter (blockStages blocks) (lawAfter Centre5FourPrefix.gStages delta0))<(8:ℝ)/1000 := by
  let v := lawAfter (blockStages blocks) (lawAfter Centre5FourPrefix.gStages delta0)
  have hnon : ∀ j,0≤delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hv : ∀ j,0≤v j := lawAfter_nonneg _ _ (blockStages_den 48611 33554432 blocks blocks_valid)
    (lawAfter_nonneg _ _ Centre5FourPrefix.gDenom hnon)
  have hv0 : ∀ j,Centre5FourPrefix.gStages.length+(blockStages blocks).length<j→v j=0 := by
    intro j hj
    have h0 : ∀ i, Centre5FourPrefix.gStages.length < i → lawAfter Centre5FourPrefix.gStages delta0 i=0 := by
      intro i hi
      exact lawAfter_support _ _ 0 (by intro i hi; simp [delta0,ne_of_gt hi]) i (by simpa using hi)
    exact lawAfter_support _ _ _ h0 j hj
  have hq : ∀ q∈qs,2≤q := fun q h => ((mem_filter.mp (hmem q h)).2).two_le
  have ht := exact_tail_le3 gridRows M qs _ v hq hv hv0
  have hL := Ltail3_le_Ptail3 qs 33554432 hi hhi hs hmem
  have hpos := Ltail3_nonneg qs hq
  have hn : 0≤moment 3 (Centre5FourPrefix.gStages.length+(blockStages blocks).length) v :=
    sum_nonneg (fun j _ => mul_nonneg (hv j) (by positivity))
  have hrow : rowCubeMass gridRows=156 := by decide
  rw [hrow] at ht
  have h' := mul_le_mul prefixBlockMoment hL hpos (by norm_num : (0:ℝ)≤28600000000)
  have hf := tail3_after_25_any hi
  norm_num at ht h' hf ⊢
  linarith

theorem ordinary_tail_numerical (M hi : ℕ) (hhi : 33554432≤hi)
    (hM : Centre5FourPrefix.gStages.length+((primesBetween 48611 hi).sort (·≤·)).length+1≤M) :
    exactRun gridRows M (((primesBetween 48611 hi).sort (·≤·)).map fun q => (q,q))
      (lawAfter Centre5FourPrefix.gStages delta0)<(20:ℝ)/1000 := by
  let v := lawAfter Centre5FourPrefix.gStages delta0
  let n := Centre5FourPrefix.gStages.length
  let qs := ((primesBetween 48611 hi).sort (·≤·)).map (fun q => (q,q))
  let qs' := (primesBetween 33554432 hi).sort (·≤·)
  let rest := qs'.map (fun q => (q,q))
  let ys := blockStages blocks++rest
  let M' := n+ys.length+1
  have hnon : ∀ j,0≤delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hv : ∀ j,0≤v j := lawAfter_nonneg _ _ Centre5FourPrefix.gDenom hnon
  have hs : ∀ j,n<j→v j=0 := by
    intro j hj
    exact lawAfter_support _ _ 0 (by intro j hj; simp [delta0,ne_of_gt hj]) j (by simpa [n] using hj)
  have hM' : n+(blockStages blocks).length+1≤M' := by simp [M',ys]
  have h48 : 48≤M' := by
    have h : 48≤Centre5FourPrefix.gStages.length := by decide +kernel
    omega
  have hd : exactRun gridRows M qs v≤exactRun gridRows M' ys v := by
    rw [exactRun_costFrom _ _ _ n v (by simpa [n,qs] using hM) hs,
      exactRun_costFrom _ _ _ n v (by dsimp [M']; omega) hs]
    apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (blockChain_dominates gridRows 48611 33554432 hi hhi blocks blocks_valid j) (hv j)
  have h1 := gridRows_prefix M' hM' h48
  have h2 := gridRows_final M' hi hhi qs' (sorted_primesBetween _ _) (fun q h => (Finset.mem_sort _).mp h)
  have he : exactRun gridRows M' ys v =
      exactRun gridRows M' (blockStages blocks) v+
      exactRun gridRows M' rest (lawAfter (blockStages blocks) v) := by
    exact exactRun_append _ _ _ _ _
  rw [he] at hd
  change exactRun gridRows M qs v<_
  linarith

end Two15ChordTail
end NDCSGeneral
