import NDCSGeneral.ShortUniformData
import NDCSGeneral.BinomialTailSharper
import NDCSGeneral.RulePartialDP
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid BinaryRuleCheck
open ShortUniform
set_option maxRecDepth 100000
set_option maxHeartbeats 300000
attribute [local irreducible] bStages LargeCentreGe13.gStages run

/-- Account for all omitted success-count indices using the full-prefix
    certified moment, without resetting the accumulated mass at the cut. -/
theorem early_uniform_suffix (xs ys : List Stage) (hxy : bStages=xs++ys)
    (u : List ℕ) (acc z : ℕ) (hu : u.length=48)
    (hpre : run uniformRuleRows xs (initial (10^40) 48) 0=(u,acc))
    (hpost : (run uniformRuleRows ys u acc).2=z)
    (M : ℕ) (hM : 48≤M) :
    exactRun uniformRuleRows M ys (lawAfter xs delta0)≤
      ((z:ℝ)-acc)/10^40+(1:ℝ)/10^12 := by
  let v := lawAfter xs delta0
  have hxs : ∀ s∈xs,2≤s.2 := fun s h=>bStages_den s (hxy ▸ List.mem_append_left ys h)
  have hys : ∀ s∈ys,2≤s.2 := fun s h=>bStages_den s (hxy ▸ List.mem_append_right xs h)
  have hnon : ∀ j,0≤delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hv : ∀ j,0≤v j := lawAfter_nonneg _ _ hxs hnon
  have h0 : ∀ j,0<j → delta0 j=0 := by intro j hj; simp [delta0,ne_of_gt hj]
  have hvs : ∀ j,xs.length<j→v j=0 := by
    intro j hj
    exact lawAfter_support _ _ 0 h0 j (by simpa using hj)
  have hinit : ∀ j<(initial (10^40) 48).length,
      (10^40:ℝ)*delta0 j≤(initial (10^40) 48).getD j 0 := by
    intro j hj
    cases j with
    | zero => norm_num [initial,delta0]
    | succ j => simp only [delta0,if_neg (Nat.succ_ne_zero j),mul_zero]; positivity
  have hmass (j : ℕ) (hj : j<48) : (10^40:ℝ)*v j≤u.getD j 0 := by
    have hh := run_mass_sound uniformRuleRows xs (initial (10^40) 48) 0 (fun j=>(10^40:ℝ)*delta0 j)
      hxs hinit j (by rw [initial_length _ _ (by decide)]; exact hj)
    rw [lawAfter_smul,hpre] at hh
    exact hh
  have hm : moment 3 (xs.length+ys.length) (lawAfter ys v)≤26000000 := by
    unfold v
    rw [← lawAfter_append,← List.length_append,← hxy,bStages_eq_gStages,actual_moment_product]
    exact LargeCentreGe13.gMoment3
  have htr := exactRun_truncation uniformRuleRows 48 M hM 26000000 ys xs.length v hys hv hvs hm
  have hrun := run_sound uniformRuleRows ys u acc (fun j=>(10^40:ℝ)*v j) hys (by simpa [hu] using hmass)
  rw [hu,exactRun_smul,hpost] at hrun
  have hl : ys.length≤5000 := by
    have hl := congrArg List.length hxy
    rw [List.length_append] at hl
    have hh : bStages.length≤5000 := by decide +kernel
    omega
  have hr : rowLinearMass uniformRuleRows=4 := by decide
  rw [hr] at htr
  have hlR : (ys.length:ℝ)≤5000 := by exact_mod_cast hl
  norm_num at hrun htr ⊢
  linarith

/-- The full rule sum from the cut onward is bounded by the ordinary
    suffix through 48611 and the independent rigorous continuation. -/
theorem early_ruleTotal_le (hi : ℕ) (hhi : 33554432≤hi) (r : Rule ℕ)
    (xs ys : List Stage) (hxy : bStages=xs++ys) (hsx : 48≤xs.length)
    (A : ℝ) (hA : ∀ M,48≤M → exactRun uniformRuleRows M ys (lawAfter xs delta0)≤A) :
    (∑ k∈range (bStages++ruleTail hi).length,ruleCharge (bStages++ruleTail hi) r k)<
      shortRulePrefix xs.length r+A+(1289:ℝ)/100000 := by
  let zz := ys++ruleTail hi
  let M := xs.length+zz.length+1
  have heq : bStages++ruleTail hi=xs++zz := by simp [hxy,zz,List.append_assoc]
  rw [heq,List.length_append,sum_range_add]
  have hhead : (∑ k∈range xs.length,ruleCharge (xs++zz) r k)=shortRulePrefix xs.length r := by
    unfold shortRulePrefix
    apply sum_congr rfl
    intro k hk
    rw [ruleCharge_append_left _ _ _ _ (mem_range.mp hk)]
    change ruleCharge xs r k=ruleCharge bStages r k
    rw [hxy,ruleCharge_append_left _ _ _ _ (mem_range.mp hk)]
  rw [hhead]
  have htail := ruleCharge_tail_le xs zz (by rw [← heq]; exact ruleTail_good hi) r
  change _≤exactRun uniformRuleRows M zz (lawAfter xs delta0) at htail
  have hM : 48≤M := by unfold M; omega
  have h1 := hA M hM
  have ht := BinomialTail.ordinary_tail_numerical_sharp M hi hhi (by
    rw [← bStages_eq_gStages,hxy,List.length_append]
    simp [M,zz,ruleTail,List.length_map]; omega)
  rw [← bStages_eq_gStages,hxy,lawAfter_append] at ht
  change exactRun uniformRuleRows M (ruleTail hi) (lawAfter ys (lawAfter xs delta0))<_ at ht
  unfold zz at htail
  rw [exactRun_append] at htail
  linarith

end NDCSGeneral
