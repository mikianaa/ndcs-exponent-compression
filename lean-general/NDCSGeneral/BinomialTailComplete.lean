/- Complete sharper scalar continuation for multiplier four, with
   blockwise binomial domination through 2^25 and cubic analytic tail. -/
import NDCSGeneral.BinomialTailMoments
import NDCSGeneral.FinalThirdTail
namespace NDCSGeneral
namespace BinomialTail
open NDCS Finset CertStep GridCert SquarefreeGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] LargeCentreGe13.gStages blocks blockRun

theorem prefixBlockMoment :
    moment 3 (LargeCentreGe13.gStages.length+(blockStages blocks).length)
      (lawAfter (blockStages blocks) (lawAfter LargeCentreGe13.gStages delta0))≤29000000000 := by
  have h0 : ∀ j,LargeCentreGe13.gStages.length<j → lawAfter LargeCentreGe13.gStages delta0 j=0 := by
    intro j hj
    exact lawAfter_support _ _ 0 (by intro j hj; simp [delta0,ne_of_gt hj]) j (by simpa using hj)
  rw [lawAfter_moment 3 _ _ _ h0,actual_moment_product]
  have h := mul_le_mul blocksMoment LargeCentreGe13.gMoment3 (momentProduct_nonneg _ _) (by norm_num : (0:ℝ)≤1100)
  norm_num at h
  linarith

theorem blockLength_le : (blockStages blocks).length≤3000000 := by
  rw [block_count_length]
  decide +kernel

theorem tailRows_prefix (M : ℕ)
    (hM : LargeCentreGe13.gStages.length+(blockStages blocks).length+1≤M) (h48 : 48≤M) :
    exactRun tailRows M (blockStages blocks) (lawAfter LargeCentreGe13.gStages delta0)<(104:ℝ)/10000 := by
  let v := lawAfter LargeCentreGe13.gStages delta0
  have hnon : ∀ j,0≤delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hv : ∀ j,0≤v j := lawAfter_nonneg _ _ LargeCentreGe13.gDenom hnon
  have hs : ∀ j,LargeCentreGe13.gStages.length<j→v j=0 := by
    intro j hj
    exact lawAfter_support _ _ 0 (by intro j hj; simp [delta0,ne_of_gt hj]) j (by simpa using hj)
  have hm : ∀ j<48,((10^40:ℕ):ℝ)*v j≤start.1.getD j 0 := by
    intro j hj
    have hh := full_prefix_mass j hj
    norm_num [v,start] at hh ⊢
    exact hh
  have h := blockRun_sound tailRows (10^40) 48 M (by decide) 29000000000 (by norm_num)
    blocks _ start.1 start.2 v blocks_lo hM h48 (by decide) hv hs hm prefixBlockMoment
  rw [checkAll] at h
  have hrow : rowLinearMass tailRows=4 := by decide
  rw [hrow] at h
  have ha : start.2=0 := rfl
  rw [ha] at h
  have hb : (st8.2:ℝ)/(10^40:ℝ)<(10333:ℝ)/1000000 := by norm_num [st8]
  have hlen : ((blockStages blocks).length:ℝ)≤3000000 := by exact_mod_cast blockLength_le
  norm_num at h hb ⊢
  linarith

theorem tailRows_final (M hi : ℕ) (hhi : 33554432≤hi)
    (qs : List ℕ) (hs : qs.Pairwise (·<·)) (hmem : ∀ q∈qs,q∈primesBetween 33554432 hi) :
    exactRun tailRows M (qs.map fun q => (q,q))
      (lawAfter (blockStages blocks) (lawAfter LargeCentreGe13.gStages delta0))<(26:ℝ)/10000 := by
  let v := lawAfter (blockStages blocks) (lawAfter LargeCentreGe13.gStages delta0)
  have hnon : ∀ j,0≤delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hv : ∀ j,0≤v j := lawAfter_nonneg _ _ (blockStages_den 48611 33554432 blocks blocks_valid)
    (lawAfter_nonneg _ _ LargeCentreGe13.gDenom hnon)
  have hv0 : ∀ j,LargeCentreGe13.gStages.length+(blockStages blocks).length<j→v j=0 := by
    intro j hj
    have h0 : ∀ i, LargeCentreGe13.gStages.length < i → lawAfter LargeCentreGe13.gStages delta0 i=0 := by
      intro i hi
      exact lawAfter_support _ _ 0 (by intro i hi; simp [delta0,ne_of_gt hi]) i (by simpa using hi)
    exact lawAfter_support _ _ _ h0 j hj
  have hq : ∀ q∈qs,2≤q := fun q h => ((mem_filter.mp (hmem q h)).2).two_le
  have ht := exact_tail_le3 tailRows M qs _ v hq hv hv0
  have hL := Ltail3_le_Ptail3 qs 33554432 hi hhi hs hmem
  have hpos := Ltail3_nonneg qs hq
  have hn : 0≤moment 3 (LargeCentreGe13.gStages.length+(blockStages blocks).length) v :=
    sum_nonneg (fun j _ => mul_nonneg (hv j) (by positivity))
  have hrow : rowCubeMass tailRows=64 := by decide
  rw [hrow] at ht
  have h' := mul_le_mul prefixBlockMoment hL hpos (by norm_num : (0:ℝ)≤29000000000)
  have hf := tail3_after_25_any hi
  norm_num at ht h' hf ⊢
  linarith

theorem ordinary_tail_numerical (M hi : ℕ) (hhi : 33554432≤hi)
    (hM : LargeCentreGe13.gStages.length+((primesBetween 48611 hi).sort (·≤·)).length+1≤M) :
    exactRun tailRows M (((primesBetween 48611 hi).sort (·≤·)).map fun q => (q,q))
      (lawAfter LargeCentreGe13.gStages delta0)<(13:ℝ)/1000 := by
  let v := lawAfter LargeCentreGe13.gStages delta0
  let n := LargeCentreGe13.gStages.length
  let qs := ((primesBetween 48611 hi).sort (·≤·)).map (fun q => (q,q))
  let qs' := (primesBetween 33554432 hi).sort (·≤·)
  let rest := qs'.map (fun q => (q,q))
  let ys := blockStages blocks++rest
  let M' := n+ys.length+1
  have hnon : ∀ j,0≤delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hv : ∀ j,0≤v j := lawAfter_nonneg _ _ LargeCentreGe13.gDenom hnon
  have hs : ∀ j,n<j→v j=0 := by
    intro j hj
    exact lawAfter_support _ _ 0 (by intro j hj; simp [delta0,ne_of_gt hj]) j (by simpa [n] using hj)
  have hM' : n+(blockStages blocks).length+1≤M' := by simp [M',ys]
  have h48 : 48≤M' := by
    have h : 48≤LargeCentreGe13.gStages.length := by decide +kernel
    omega
  have hd : exactRun tailRows M qs v≤exactRun tailRows M' ys v := by
    rw [exactRun_costFrom _ _ _ n v (by simpa [n,qs] using hM) hs,
      exactRun_costFrom _ _ _ n v (by dsimp [M']; omega) hs]
    apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (blockChain_dominates tailRows 48611 33554432 hi hhi blocks blocks_valid j) (hv j)
  have h1 := tailRows_prefix M' hM' h48
  have h2 := tailRows_final M' hi hhi qs' (sorted_primesBetween _ _) (fun q h => (Finset.mem_sort _).mp h)
  have he : exactRun tailRows M' ys v =
      exactRun tailRows M' (blockStages blocks) v+
      exactRun tailRows M' rest (lawAfter (blockStages blocks) v) := by
    exact exactRun_append _ _ _ _ _
  rw [he] at hd
  change exactRun tailRows M qs v<_
  linarith

end BinomialTail
end NDCSGeneral
