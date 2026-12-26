import NDCSGeneral.ExtendedTailData
namespace NDCSGeneral
namespace ExtendedTail
open NDCS Finset CertStep GridCert SquarefreeGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem ePrimes_sorted : ePrimes.Pairwise (· < ·) := by
  rw [ePrimes_eq]
  exact Sieve.sieve_sorted _ _ _ _

theorem mem_ePrimes (p : ℕ) : p∈ePrimes ↔ p∈primesBetween 48611 131072 := by
  rw [ePrimes_eq,Sieve.mem_sieve_smallPrimes_iff (by decide) (by decide)]
  simp only [primesBetween,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨h1,h2,h3⟩; exact ⟨⟨by omega,by omega⟩,h3⟩
  · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨by omega,by omega,h3⟩

theorem eDenom : ∀ s∈eStages,2≤s.2 := by
  rw [eStages_eq]
  intro s hs
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  exact (mem_filter.mp ((mem_ePrimes p).mp hp)).2.two_le

theorem eMoment : momentProduct 3 eStages≤(344:ℝ)/100 := by
  have h := momentRun_sound 3 eStages (10^40) (fun s hs => by have := eDenom s hs; omega)
  rw [eMom_all] at h
  norm_num at h ⊢
  linarith

theorem prefixMoment3 : momentProduct 3 Centre5ThreePrefix.gStages≤9000000 := by
  have h := momentRun_sound 3 Average7Prefix.stages (10^40) (fun s hs => by have := Average7Prefix.denominators s hs; omega)
  rw [Average7Prefix.mom3_run_all] at h
  have hm : momentProduct 3 Average7Prefix.stages≤11262500 := by norm_num at h; linarith
  rw [Centre7No5.stages_cons] at hm
  rw [Centre5ThreePrefix.stage_relation]
  simp only [momentProduct,List.map_cons,List.prod_cons] at hm ⊢
  norm_num at hm ⊢
  linarith

theorem extMoment :
    moment 3 (Centre5ThreePrefix.gStages.length+eStages.length)
      (lawAfter eStages (lawAfter Centre5ThreePrefix.gStages delta0))≤31000000 := by
  have h0 : ∀ j, Centre5ThreePrefix.gStages.length<j →
      lawAfter Centre5ThreePrefix.gStages delta0 j=0 := by
    intro j hj
    exact lawAfter_support _ _ 0 (by intro j hj; simp [delta0,ne_of_gt hj]) j (by simpa using hj)
  rw [lawAfter_moment 3 eStages _ _ h0,actual_moment_product]
  have h := mul_le_mul eMoment prefixMoment3 (momentProduct_nonneg _ _) (by norm_num : (0:ℝ)≤344/100)
  norm_num at h
  linarith

theorem extPrefixCost (M : ℕ) (hM : 48≤M) :
    exactRun eRows M eStages (lawAfter Centre5ThreePrefix.gStages delta0)/3<(15:ℝ)/10000 := by
  let v := lawAfter Centre5ThreePrefix.gStages delta0
  have hnon : ∀ j, 0≤delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hv : ∀ j, 0≤v j := lawAfter_nonneg _ _ Centre5ThreePrefix.gDenom hnon
  have hv0 : ∀ j, Centre5ThreePrefix.gStages.length<j → v j=0 := by
    intro j hj
    exact lawAfter_support _ _ 0 (by intro j hj; simp [delta0,ne_of_gt hj]) j (by simpa using hj)
  have h := exactRun_truncation eRows 48 M hM 31000000 eStages _ v eDenom hv hv0 extMoment
  have he : eStart.1.length=48 := by decide
  have hv' : ∀ j<eStart.1.length,(10^40:ℝ)*v j≤eStart.1.getD j 0 := by
    intro j hj
    rw [he] at hj
    exact prefix_mass_upper j hj
  have hh := run_sound eRows eStages eStart.1 eStart.2 (fun j => (10^40:ℝ)*v j) eDenom hv'
  rw [he,exactRun_smul,eRun_all] at hh
  have hzero : eStart.2=0 := rfl
  have hacc : eSt30.2=42066449307391351634957133340112456747 := rfl
  rw [hzero,hacc] at hh
  have hlen : eStages.length≤8000 := by decide +kernel
  have hr : rowLinearMass eRows=7 := by decide
  rw [hr] at h
  have hlenR : (eStages.length:ℝ)≤8000 := by exact_mod_cast hlen
  norm_num at h hh ⊢
  linarith

theorem full_tail_from_131072 (M hi : ℕ) (hhi : 131072≤hi) (qs : List ℕ)
    (hs : qs.Pairwise (· < ·)) (hmem : ∀ q∈qs,q∈primesBetween 131072 hi) :
    exactRun eRows M (qs.map fun q => (q,q))
      (lawAfter eStages (lawAfter Centre5ThreePrefix.gStages delta0))/3<(20:ℝ)/1000 := by
  let v := lawAfter eStages (lawAfter Centre5ThreePrefix.gStages delta0)
  have hnon : ∀ j, 0≤delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hv : ∀ j,0≤v j := lawAfter_nonneg _ _ eDenom (lawAfter_nonneg _ _ Centre5ThreePrefix.gDenom hnon)
  have hv0 : ∀ j,Centre5ThreePrefix.gStages.length+eStages.length<j → v j=0 := by
    intro j hj
    exact lawAfter_support _ _ _ (by intro j hj; exact lawAfter_support _ _ 0 (by intro j hj; simp [delta0,ne_of_gt hj]) j (by simpa using hj)) j hj
  have hq : ∀ q∈qs,2≤q := fun q h => ((mem_filter.mp (hmem q h)).2).two_le
  have htail := exact_tail_le3 eRows M qs _ v hq hv hv0
  have hL := Ltail3_le_Ptail3 qs 131072 hi hhi hs hmem
  have hpos := Ltail3_nonneg qs hq
  have hn : 0≤moment 3 (Centre5ThreePrefix.gStages.length+eStages.length) v := sum_nonneg (fun j _ => mul_nonneg (hv j) (by positivity))
  have hrow : rowCubeMass eRows=127 := by decide
  rw [hrow] at htail
  have htail' : exactRun eRows M (qs.map fun q => (q,q)) v≤(32/27:ℝ)*127*31000000*Ptail3 131072 hi := by
    refine htail.trans ?_
    have h1 := mul_le_mul extMoment hL hpos (by have := Ptail3_nonneg 131072 hi; norm_num)
    nlinarith
  have hf := fine_tail3_131072 hi
  change exactRun eRows M (qs.map fun q => (q,q)) v/3<_
  norm_num at htail' hf ⊢
  linarith

end ExtendedTail
end NDCSGeneral
