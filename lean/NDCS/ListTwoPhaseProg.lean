import NDCS.ListOneThreeBound
import NDCS.MixedRunLarge

namespace NDCS.ListInst
open Finset GridCase GridBridge GridCert CertStep Mixed GridRun
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

def phaseBeforeRows (A c k : ℕ) : List MRow :=
  if k<c then [⟨14*A,1,0⟩] else if k=c then [⟨14*A,2,0⟩]
  else [⟨14*(A-1),1,0⟩,⟨14,3,0⟩]
def phaseAtRows (A : ℕ) : List MRow := [⟨14*(A-1),2,0⟩,⟨14,6,0⟩]
def phaseAfterRows (A : ℕ) : List MRow :=
  [⟨13*(A-1),1,0⟩,⟨A-1,3,1⟩,⟨13,3,0⟩,⟨1,9,1⟩]
def phaseRows (A c d k : ℕ) : List MRow :=
  if k<d then phaseBeforeRows A c k else if k=d then phaseAtRows A else phaseAfterRows A

theorem phaseBeforeRows_e (A c k : ℕ) : ∀ r∈phaseBeforeRows A c k,r.e≤2 := by
  unfold phaseBeforeRows
  split_ifs <;> simp
theorem phaseAtRows_e (A : ℕ) : ∀ r∈phaseAtRows A,r.e≤2 := by simp [phaseAtRows]
theorem phaseAfterRows_e (A : ℕ) : ∀ r∈phaseAfterRows A,r.e≤2 := by simp [phaseAfterRows]

abbrev PhaseState := List ℕ × ℕ × ℕ

def phaseGo (A c : ℕ) : List ℕ → ℕ → List ℕ → ℕ → ℕ → PhaseState
  | [], _, a, pb, pa => (a,pb,pa)
  | q::qs,k,a,pb,pa =>
    force (stageP q) fun P =>
    force (stageT schedNs k P) fun t =>
    force (2*P-t) fun D =>
    forceList (shift a) fun a1 =>
    force (mrowsGo a a1 a1 t D (phaseBeforeRows A c k) pb) fun pb' =>
    force (if k<7 then pa else max (mrowsGo a a1 a1 t D (phaseAtRows A) pb)
        (mrowsGo a a1 a1 t D (phaseAfterRows A) pa)) fun pa' =>
    forceList (if k=c then a else step a q P D 2) fun a' =>
    phaseGo A c qs (k+1) a' pb' pa'

noncomputable def phaseEx (A c d L : ℕ) : List ℕ → ℕ → (ℕ→ℝ) → ℝ
  | [], _, _ => 0
  | q::qs,k,v =>
    mrowsEx (phaseRows A c d k) L (stageT schedNs k (stageP q)) (stageD schedNs k q) v+
    phaseEx A c d L qs (k+1) (if k=c then v else conv (lawPt q (stageP q) (stageD schedNs k q)) v)

/-- Rows use at most one geometric factor. Thus the second shift may be replaced by the first. -/
theorem mrowsGo_one_eq (a a1 a2 a2' : List ℕ) (t D : ℕ) :
    ∀ (rows : List MRow), (∀ r∈rows,r.e≤1) → ∀ acc,
    mrowsGo a a1 a2 t D rows acc = mrowsGo a a1 a2' t D rows acc
  | [],_,_ => rfl
  | r::rs,hr,acc => by
    simp only [mrowsGo,force_eq]
    have h := hr r (by simp)
    have he : r.e=0∨r.e=1 := by omega
    have hpick : pick a a1 a2 r.e=pick a a1 a2' r.e := by rcases he with hh|hh <;> rw [hh] <;> rfl
    rw [hpick]
    exact mrowsGo_one_eq a a1 a2 a2' t D rs (fun r hr'=>hr r (by simp [hr'])) _

theorem phaseBeforeRows_e1 (A c k : ℕ) : ∀ r∈phaseBeforeRows A c k,r.e≤1 := by
  unfold phaseBeforeRows
  split_ifs <;> simp
theorem phaseAtRows_e1 (A : ℕ) : ∀ r∈phaseAtRows A,r.e≤1 := by simp [phaseAtRows]
theorem phaseAfterRows_e1 (A : ℕ) : ∀ r∈phaseAfterRows A,r.e≤1 := by simp [phaseAfterRows]

theorem phaseRow_sound (a : List ℕ) (v : ℕ→ℝ) (hv : ∀ i<a.length,v i≤a.getD i 0) (t D : ℕ) (hd : 0<D)
    (rows : List MRow) (hr : ∀ r∈rows,r.e≤1) (acc : ℕ) :
    (acc:ℝ)+mrowsEx rows a.length t D v≤mrowsGo a (shift a) (shift a) t D rows acc := by
  rw [mrowsGo_one_eq a (shift a) (shift a) (shift (shift a)) t D rows hr]
  exact mrowsGo_sound a v hv t D hd rows (fun r h=> (hr r h).trans (by decide)) acc

theorem phaseGo_sound (A c d : ℕ) (hd7 : 7≤d) :
    ∀ (qs : List ℕ) (k : ℕ) (a : List ℕ) (pb pa : ℕ) (v : ℕ→ℝ),
    (∀ q∈qs,2≤q) → (∀ i<a.length,v i≤a.getD i 0) →
    (if k≤d then (pb:ℝ) else pa)+phaseEx A c d a.length qs k v ≤
      ((max (phaseGo A c qs k a pb pa).2.1 (phaseGo A c qs k a pb pa).2.2 : ℕ):ℝ)
  | [],k,a,pb,pa,v,hq,hv => by
    simp only [phaseEx,phaseGo,add_zero]
    split_ifs
    · exact_mod_cast le_max_left pb pa
    · exact_mod_cast le_max_right pb pa
  | q::qs,k,a,pb,pa,v,hq,hv => by
    have hq0 := hq q (by simp)
    have hqs := fun q' h=> hq q' (List.mem_cons_of_mem _ h)
    obtain ⟨hd,hx⟩ := stage_ok schedNs k q hq0
    let t := stageT schedNs k (stageP q)
    let D := stageD schedNs k q
    let a' := if k=c then a else step a q (stageP q) D 2
    let v' := if k=c then v else conv (lawPt q (stageP q) D) v
    let pb' := mrowsGo a (shift a) (shift a) t D (phaseBeforeRows A c k) pb
    let pa' := if k<7 then pa else max (mrowsGo a (shift a) (shift a) t D (phaseAtRows A) pb)
      (mrowsGo a (shift a) (shift a) t D (phaseAfterRows A) pa)
    have hlen : a'.length=a.length := by
      dsimp [a']; split_ifs
      · rfl
      · exact step_length _ _ _ _ _
    have hv' : ∀ j<a'.length,v' j≤a'.getD j 0 := by
      intro j hj
      rw [hlen] at hj
      dsimp only [a',v']
      split_ifs
      · exact hv j hj
      · exact step_dominates q (stageP q) D hq0 hd hx a v hv j hj
    have ih := phaseGo_sound A c d hd7 qs (k+1) a' pb' pa' v' hqs hv'
    rw [hlen] at ih
    simp only [phaseGo,force_eq,forceList_eq,phaseEx]
    change _+(_+phaseEx A c d a.length qs (k+1) v')≤
      ((max (phaseGo A c qs (k+1) a' pb' pa').2.1 (phaseGo A c qs (k+1) a' pb' pa').2.2:ℕ):ℝ)
    have hrow : (if k≤d then (pb:ℝ) else pa)+mrowsEx (phaseRows A c d k) a.length t D v≤
      (if k+1≤d then (pb':ℝ) else pa') := by
      unfold phaseRows
      by_cases hk : k<d
      · rw [if_pos hk,if_pos (by omega : k≤d),if_pos (by omega : k+1≤d)]
        exact phaseRow_sound a v hv t D hd _ (phaseBeforeRows_e1 A c k) pb
      · by_cases hke : k=d
        · rw [if_neg hk,if_pos hke,if_pos (by omega : k≤d),if_neg (by omega : ¬k+1≤d)]
          refine (phaseRow_sound a v hv t D hd _ (phaseAtRows_e1 A) pb).trans ?_
          change (_:ℝ)≤(if k<7 then pa else max _ _:ℕ)
          rw [if_neg (by omega)]
          exact_mod_cast le_max_left _ _
        · rw [if_neg hk,if_neg hke,if_neg (by omega : ¬k≤d),if_neg (by omega : ¬k+1≤d)]
          refine (phaseRow_sound a v hv t D hd _ (phaseAfterRows_e1 A) pa).trans ?_
          change (_:ℝ)≤(if k<7 then pa else max _ _:ℕ)
          rw [if_neg (by omega)]
          exact_mod_cast le_max_right _ _
    linarith

theorem phaseEx_smul (A c d L : ℕ) (s : ℝ) :
    ∀ qs k v, phaseEx A c d L qs k (fun j=>s*v j)=s*phaseEx A c d L qs k v
  | [],_,_ => by simp [phaseEx]
  | q::qs,k,v => by
    simp only [phaseEx,mrowsEx_smul]
    have he : (if k=c then (fun j=>s*v j) else conv (lawPt q (stageP q) (stageD schedNs k q)) (fun j=>s*v j))=
      fun j=>s*(if k=c then v else conv (lawPt q (stageP q) (stageD schedNs k q)) v) j := by
      split_ifs
      · rfl
      · exact conv_smul' _ _ _
    rw [he,phaseEx_smul]
    ring

theorem phase_initial (A c d W L : ℕ) (hd : 7≤d) (hL : 1≤L) (qs : List ℕ) (hq : ∀ q∈qs,2≤q) :
    (W:ℝ)*phaseEx A c d L qs 3 GridCert.delta0≤
      ((max (phaseGo A c qs 3 (initial W L) 0 0).2.1 (phaseGo A c qs 3 (initial W L) 0 0).2.2:ℕ):ℝ) := by
  have h := phaseGo_sound A c d hd qs 3 (initial W L) 0 0 _ hq (initial_dom W L)
  rw [initial_length W L hL,phaseEx_smul] at h
  simpa using h

theorem phaseGo_append (A c : ℕ) : ∀ (qs₁ qs₂ : List ℕ) (k : ℕ) (a : List ℕ) (pb pa : ℕ),
    phaseGo A c (qs₁++qs₂) k a pb pa =
    let s := phaseGo A c qs₁ k a pb pa
    phaseGo A c qs₂ (k+qs₁.length) s.1 s.2.1 s.2.2
  | [],qs₂,k,a,pb,pa => by simp [phaseGo]
  | q::qs,qs₂,k,a,pb,pa => by
    rw [List.cons_append]
    simp only [phaseGo,force_eq,forceList_eq]
    have he : k+(q::qs).length=k+1+qs.length := by simp;omega
    rw [he]
    exact phaseGo_append A c qs qs₂ (k+1) _ _ _

theorem phaseGo_chain (A c : ℕ) (qs₁ qs₂ : List ℕ) (k k' : ℕ) (hk : k+qs₁.length=k')
    (s₀ s₁ s₂ : PhaseState)
    (h₁ : phaseGo A c qs₁ k s₀.1 s₀.2.1 s₀.2.2=s₁)
    (h₂ : phaseGo A c qs₂ k' s₁.1 s₁.2.1 s₁.2.2=s₂) :
    phaseGo A c (qs₁++qs₂) k s₀.1 s₀.2.1 s₀.2.2=s₂ := by
  rw [phaseGo_append,h₁,hk,h₂]

end NDCS.ListInst

