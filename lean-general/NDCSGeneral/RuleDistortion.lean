/- The three-rule Jensen bound applied to a genuine distortion process
   with no distinguished initial coordinates. -/
import NDCSGeneral.RuleTotal
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
open NDCS.ListProg

section
variable {ι : Type*} {Y : ℕ → Type} [∀ k, Fintype (Y k)]
  [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]

theorem three_rule_stage_hit
    (C : (k : ℕ) → Space PUnit Y k → Finset (Y k))
    (δ : ℕ → ℝ) (ss : List Stage)
    (hδ : ∀ k, 0≤δ k ∧ δ k≤1/2) (hcard : ∀ k, 2≤Fintype.card (Y k))
    (hparam : ∀ k<ss.length, (Fintype.card (Y k):ℝ)*δ k=(ss.getD k (0,2)).1/2 ∧
      atomBound (Y:=Y) δ k=2/(ss.getD k (0,2)).2)
    (s B E₁ E₂ E₃ : Finset ι) (need : ι → ℕ → Bool) (A : ι → (i : ℕ) → Finset (Y i))
    (k : ℕ) (hk : k<ss.length)
    (hA : ∀ l∈s, ∀ i, need l i=true → (A l i).card≤1)
    (hC : ∀ x : Space PUnit Y k, ((C k x).card:ℝ)≤∑ l∈s,cyl (fun _=>1) (A l) k x)
    (hsplit : ∀ v, (∑ l∈s,alignInd (binaryDepth need) l k v)=
      (∑ l∈B,alignInd (binaryDepth need) l k v)+(∑ l∈E₁,alignInd (binaryDepth need) l k v)+
      (∑ l∈E₂,alignInd (binaryDepth need) l k v)+(∑ l∈E₃,alignInd (binaryDepth need) l k v))
    (hB : Set.InjOn (previousKey need k) B)
    (hE₁ : Set.InjOn (previousKey need k) E₁)
    (hE₂ : Set.InjOn (previousKey need k) E₂)
    (hE₃ : Set.InjOn (previousKey need k) E₃)
    (r₁ r₂ r₃ : Rule ℕ) (hr₁ : r₁.Distinct) (hr₂ : r₂.Distinct) (hr₃ : r₃.Distinct)
    (hp₁ : ∀ l∈E₁,r₁.Permits (insert k (previousKey need k l)))
    (hp₂ : ∀ l∈E₂,r₂.Permits (insert k (previousKey need k l)))
    (hp₃ : ∀ l∈E₃,r₃.Permits (insert k (previousKey need k l))) :
    stageHit (fun _ : PUnit=>1) C δ k≤
      (ruleCharge ss r₁ k+ruleCharge ss r₂ k+ruleCharge ss r₃ k)/3 := by
  let a := atomBound (Y:=Y) δ
  let t := (ss.getD k (0,2)).1
  let d := (ss.getD k (0,2)).2
  have ha := atomBound_range (Y:=Y) δ hδ hcard
  have hp := hparam k hk
  have h := squarefree_stage_align (fun _ : PUnit => 1) C δ hδ hcard (fun _=>by norm_num)
    k s (fun _ _=>1) A need (by intro _ _; norm_num) hA hC (fun _=>0)
  simp only [Fintype.sum_unique,one_mul,mul_one] at h
  rw [hp.1,hp.2] at h
  have he : (2:ℝ)*Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k
      (fun v=>pos ((∑ l∈s,alignInd (binaryDepth need) l k v)-(t:ℝ)/2)) (fun _=>0)=
    Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k
      (fun v=>pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        (∑ l∈E₁,alignInd (binaryDepth need) l k v)+(∑ l∈E₂,alignInd (binaryDepth need) l k v)+
        (∑ l∈E₃,alignInd (binaryDepth need) l k v))-t)) (fun _=>0) := by
    rw [← binaryEx_smul]
    congr 2
    funext v
    rw [hsplit v,pos_double]
  have hh := three_rule_ex a ha B E₁ E₂ E₃ need k t d hB hE₁ hE₂ hE₃
    r₁ r₂ r₃ hr₁ hr₂ hr₃ hp₁ hp₂ hp₃
  rw [← he] at hh
  change stageHit (fun _ : PUnit=>1) C δ k≤_
  have heq (r : Rule ℕ) :
      bexp ((List.range k).map fun i=>(a i,ruleRole r i)) (fullRuleCost r k t d)=ruleCharge ss r k := by
    unfold ruleCharge
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [show a i=2/(ss.getD i (0,2)).2 by exact (hparam i ((List.mem_range.mp hi).trans hk)).2]
  rw [heq,heq,heq] at hh
  refine (show _≤_ from h).trans ?_
  convert hh using 1 <;> ring

theorem three_rule_distortion
    (C : (k : ℕ) → Space PUnit Y k → Finset (Y k))
    (δ : ℕ → ℝ) (ss : List Stage)
    (hδ : ∀ k, 0≤δ k ∧ δ k≤1/2) (hcard : ∀ k, 2≤Fintype.card (Y k))
    (hparam : ∀ k<ss.length, (Fintype.card (Y k):ℝ)*δ k=(ss.getD k (0,2)).1/2 ∧
      atomBound (Y:=Y) δ k=2/(ss.getD k (0,2)).2)
    (s B E₁ E₂ E₃ : ℕ → Finset ι) (need : ι → ℕ → Bool) (A : ι → (i : ℕ) → Finset (Y i))
    (hA : ∀ k l, l∈s k → ∀ i, need l i=true → (A l i).card≤1)
    (hC : ∀ k (x : Space PUnit Y k), ((C k x).card:ℝ)≤∑ l∈s k,cyl (fun _=>1) (A l) k x)
    (hsplit : ∀ k v, (∑ l∈s k,alignInd (binaryDepth need) l k v)=
      (∑ l∈B k,alignInd (binaryDepth need) l k v)+(∑ l∈E₁ k,alignInd (binaryDepth need) l k v)+
      (∑ l∈E₂ k,alignInd (binaryDepth need) l k v)+(∑ l∈E₃ k,alignInd (binaryDepth need) l k v))
    (hB : ∀ k<ss.length, Set.InjOn (previousKey need k) (B k))
    (hE₁ : ∀ k<ss.length, Set.InjOn (previousKey need k) (E₁ k))
    (hE₂ : ∀ k<ss.length, Set.InjOn (previousKey need k) (E₂ k))
    (hE₃ : ∀ k<ss.length, Set.InjOn (previousKey need k) (E₃ k))
    (r₁ r₂ r₃ : Rule ℕ) (hr₁ : r₁.Distinct) (hr₂ : r₂.Distinct) (hr₃ : r₃.Distinct)
    (hp₁ : ∀ k<ss.length, ∀ l∈E₁ k,r₁.Permits (insert k (previousKey need k l)))
    (hp₂ : ∀ k<ss.length, ∀ l∈E₂ k,r₂.Permits (insert k (previousKey need k l)))
    (hp₃ : ∀ k<ss.length, ∀ l∈E₃ k,r₃.Permits (insert k (previousKey need k l)))
    (hnum : (∑ k∈range ss.length,ruleCharge ss r₁ k)<1 ∧
      (∑ k∈range ss.length,ruleCharge ss r₂ k)<1 ∧
      (∑ k∈range ss.length,ruleCharge ss r₃ k)<1)
    (hcov : ∀ x, ¬ Unc (fun _ : PUnit=>True) C ss.length x) : False := by
  have hδ' : ∀ k, 0≤δ k ∧ δ k<1 := fun k=>⟨(hδ k).1,by linarith [(hδ k).2]⟩
  have h := distortion_criterion (fun _ : PUnit=>1) (fun _=>True) C δ
    (fun _=>by norm_num) hδ' ss.length hcov
  have hu : uncMass (fun _ : PUnit=>(1:ℝ)) (fun _=>True) C δ 0=1 := by
    simp [uncMass,Unc,mu,Space,spaceFintype]
  rw [hu] at h
  have hs := sum_le_sum (s:=range ss.length) (fun k hk=>
    three_rule_stage_hit C δ ss hδ hcard hparam (s k) (B k) (E₁ k) (E₂ k) (E₃ k)
      need A k (mem_range.mp hk) (hA k) (hC k) (hsplit k)
      (hB k (mem_range.mp hk)) (hE₁ k (mem_range.mp hk)) (hE₂ k (mem_range.mp hk)) (hE₃ k (mem_range.mp hk))
      r₁ r₂ r₃ hr₁ hr₂ hr₃ (hp₁ k (mem_range.mp hk)) (hp₂ k (mem_range.mp hk)) (hp₃ k (mem_range.mp hk)))
  rw [← sum_div,sum_add_distrib,sum_add_distrib] at hs
  linarith [hnum.1,hnum.2.1,hnum.2.2]

end
end NDCSGeneral
