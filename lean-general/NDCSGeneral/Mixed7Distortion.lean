import NDCSGeneral.Mixed7Exception
import NDCSGeneral.ExtraDistortion
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
open NDCS.ListProg
set_option maxHeartbeats 0

noncomputable def tripledTerm {ι : Type*} (a : ℕ→ℝ) (B E : Finset ι) (need : ι→ℕ→Bool) (k t d : ℕ) : ℝ :=
  Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k
      (fun v=>pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        3*(∑ l∈E,alignInd (binaryDepth need) l k v))-t)) (fun _=>0)/(d:ℝ)

theorem tripled_exception_bound {ι : Type*} [DecidableEq ι] (a : ℕ→ℝ) (ha : ∀ i,0≤a i ∧ a i≤1)
    (B E X : Finset ι) (hdis : Disjoint E X) (need : ι→ℕ→Bool) (k t d : ℕ)
    (hparam : a k=2/(d:ℝ)) :
    tripledTerm a B (E∪X) need k t d≤tripledTerm a B E need k t d+
      3*(∑ l∈X,∏ i∈insert k (previousKey need k l),a i) := by
  classical
  let f := fun v=>pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        3*(∑ l∈E∪X,alignInd (binaryDepth need) l k v))-t)
  let g := fun v=>pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        3*(∑ l∈E,alignInd (binaryDepth need) l k v))-t)
  let w := fun v=>∑ l∈X,alignInd (binaryDepth need) l k v
  have hp : ∀ v, BinaryVec v→f v≤g v+6*w v := by
    intro v hv
    unfold f g w
    rw [sum_union hdis]
    have hnon : 0≤∑ l∈X,alignInd (binaryDepth need) l k v := by
      apply sum_nonneg
      intro l hl
      rw [alignInd_binary need l v hv]
      split_ifs <;> norm_num
    have h := pos_add_le_pos_add (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        3*(∑ l∈E,alignInd (binaryDepth need) l k v))-t)
      (6*(∑ l∈X,alignInd (binaryDepth need) l k v)) (by positivity)
    convert h using 2 <;> ring
  have h := binaryEx_mono a ha f (fun v=>g v+6*w v) hp k (fun _=>0) (fun _=>Or.inl rfl)
  rw [binaryEx_add,binaryEx_smul] at h
  have hh := div_le_div_of_nonneg_right h (Nat.cast_nonneg d)
  rw [add_div] at hh
  have he := aligned_exception_expect X need a ha k
  change a k*Ex _ _ _ k w (fun _=>0)=_ at he
  rw [hparam] at he
  change Ex _ _ _ k f (fun _=>0)/(d:ℝ)≤Ex _ _ _ k g (fun _=>0)/(d:ℝ)+_
  have he' : 6 * Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k w (fun _=>0)/(d:ℝ)=3*(∑ l∈X,∏ i∈insert k (previousKey need k l),a i) := by rw [←he]; ring
  rw [he'] at hh
  exact hh

section
variable {ι : Type*} {Y : ℕ→Type} [∀ k,Fintype (Y k)]
  [∀ k,DecidableEq (Y k)] [∀ k,Nonempty (Y k)]

theorem stageHit_three_bounds
    (C : (k : ℕ)→Space PUnit Y k→Finset (Y k))
    (δ : ℕ→ℝ) (ss : List Stage)
    (hδ : ∀ k,0≤δ k ∧ δ k≤1/2) (hcard : ∀ k,2≤Fintype.card (Y k))
    (hparam : ∀ k<ss.length,(Fintype.card (Y k):ℝ)*δ k=(ss.getD k (0,2)).1/2 ∧
      atomBound (Y:=Y) δ k=2/(ss.getD k (0,2)).2)
    (s B E₁ E₂ E₃ : Finset ι) (need : ι→ℕ→Bool) (A : ι→(i : ℕ)→Finset (Y i))
    (k : ℕ) (hk : k<ss.length)
    (hA : ∀ l∈s,∀ i,need l i=true→(A l i).card≤1)
    (hC : ∀ x : Space PUnit Y k,((C k x).card:ℝ)≤∑ l∈s,cyl (fun _=>1) (A l) k x)
    (hsplit : ∀ v,(∑ l∈s,alignInd (binaryDepth need) l k v)=
      (∑ l∈B,alignInd (binaryDepth need) l k v)+(∑ l∈E₁,alignInd (binaryDepth need) l k v)+
      (∑ l∈E₂,alignInd (binaryDepth need) l k v)+(∑ l∈E₃,alignInd (binaryDepth need) l k v))
    (U V W : ℝ)
    (h1 : tripledTerm (atomBound (Y:=Y) δ) B E₁ need k (ss.getD k (0,2)).1 (ss.getD k (0,2)).2≤U)
    (h2 : tripledTerm (atomBound (Y:=Y) δ) B E₂ need k (ss.getD k (0,2)).1 (ss.getD k (0,2)).2≤V)
    (h3 : tripledTerm (atomBound (Y:=Y) δ) B E₃ need k (ss.getD k (0,2)).1 (ss.getD k (0,2)).2≤W) :
    stageHit (fun _ : PUnit=>1) C δ k≤(U+V+W)/3 := by
  let a := atomBound (Y:=Y) δ
  let t := (ss.getD k (0,2)).1
  let d := (ss.getD k (0,2)).2
  have ha := atomBound_range (Y:=Y) δ hδ hcard
  have hp := hparam k hk
  have h := squarefree_stage_align (fun _ : PUnit=>1) C δ hδ hcard (fun _=>by norm_num)
    k s (fun _ _=>1) A need (by intro _ _; norm_num) hA hC (fun _=>0)
  simp only [Fintype.sum_unique,one_mul,mul_one] at h
  rw [hp.1,hp.2] at h
  let f := fun v=>pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
        (∑ l∈E₁,alignInd (binaryDepth need) l k v)+(∑ l∈E₂,alignInd (binaryDepth need) l k v)+
        (∑ l∈E₃,alignInd (binaryDepth need) l k v))-t)
  let g (E : Finset ι) := fun v=>pos (2*((∑ l∈B,alignInd (binaryDepth need) l k v)+
      3*(∑ l∈E,alignInd (binaryDepth need) l k v))-t)
  have he : (2:ℝ)*Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k
      (fun v=>pos ((∑ l∈s,alignInd (binaryDepth need) l k v)-(t:ℝ)/2)) (fun _=>0)=
      Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k f (fun _=>0) := by
    rw [←binaryEx_smul]
    congr 2
    funext v
    unfold f
    rw [hsplit v,pos_double]
  have hpoint : ∀ v : ℕ→ℝ,BinaryVec v→f v≤(1/3:ℝ)*(g E₁ v+g E₂ v+g E₃ v) := by
    intro v hv
    unfold f g
    have h := pos_jensen_three (t:ℝ)
      (∑ l∈B,alignInd (binaryDepth need) l k v) (∑ l∈E₁,alignInd (binaryDepth need) l k v)
      (∑ l∈E₂,alignInd (binaryDepth need) l k v) (∑ l∈E₃,alignInd (binaryDepth need) l k v)
    linarith
  have hJ := binaryEx_mono a ha f (fun v=>(1/3:ℝ)*(g E₁ v+g E₂ v+g E₃ v)) hpoint k (fun _=>0) (fun _=>Or.inl rfl)
  rw [binaryEx_smul,binaryEx_add,binaryEx_add] at hJ
  have hh := div_le_div_of_nonneg_right hJ (Nat.cast_nonneg d)
  rw [mul_div_assoc,add_div,add_div] at hh
  change _≤(1/3:ℝ)*(tripledTerm a B E₁ need k t d+tripledTerm a B E₂ need k t d+tripledTerm a B E₃ need k t d) at hh
  have hbound : Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k f (fun _=>0)/(d:ℝ)≤(U+V+W)/3 := by linarith
  rw [←he] at hbound
  refine h.trans ?_
  change (2/(d:ℝ))*_≤_
  convert hbound using 1 <;> ring
end
end NDCSGeneral
