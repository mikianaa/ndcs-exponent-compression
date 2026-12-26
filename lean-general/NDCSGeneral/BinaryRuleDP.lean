/- A binary version of the upstream state maximization. There are no
   pair-subtraction slots and no prescribed actual centre position. -/
import NDCSGeneral.BinaryRuleCanonical

namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
open NDCS.ListProg

def BinaryAllowed (kind : RuleKind) (c b r : ℕ) : Prop :=
  c+xOf r≤kind.nC ∧ b+yOf r≤kind.nL
instance (kind : RuleKind) (c b r : ℕ) : Decidable (BinaryAllowed kind c b r) := by
  unfold BinaryAllowed; infer_instance

def transOneB (kind : RuleKind) (pay : ℕ → ℕ → ℕ → ℕ) (c b v : ℕ) :
    List ℕ → States → States
  | [], acc => acc
  | r::rs, acc => transOneB kind pay c b v rs
      (if BinaryAllowed kind c b r then
        force (v+pay c b r) fun w => insMax (c+xOf r,b+yOf r,0) w acc
      else acc)

def transAllB (kind : RuleKind) (pay : ℕ → ℕ → ℕ → ℕ) : States → States → States
  | [],acc => acc
  | ((c,b,_),v)::st,acc => transAllB kind pay st (transOneB kind pay c b v [0,1,2] acc)

theorem transOneB_dom (kind : RuleKind) (pay : ℕ → ℕ → ℕ → ℕ) (c b v : ℕ) :
    ∀ rs acc, Dom acc (transOneB kind pay c b v rs acc)
  | [],acc => Dom.refl acc
  | r::rs,acc => by
    unfold transOneB
    refine Dom.trans ?_ (transOneB_dom kind pay c b v rs _)
    split_ifs
    · rw [force_eq]; exact insMax_dom _ _ acc
    · exact Dom.refl acc

theorem transOneB_ge (kind : RuleKind) (pay : ℕ → ℕ → ℕ → ℕ) (c b v r : ℕ)
    (hA : BinaryAllowed kind c b r) :
    ∀ rs acc, r∈rs → ∃ w, v+pay c b r≤w ∧
      ((c+xOf r,b+yOf r,0),w)∈transOneB kind pay c b v rs acc
  | [],_,h => absurd h List.not_mem_nil
  | r'::rs,acc,h => by
    unfold transOneB
    rcases List.mem_cons.mp h with h|h
    · subst r'
      rw [if_pos hA,force_eq]
      obtain ⟨w,hw,hm⟩ := insMax_ge (c+xOf r,b+yOf r,0) (v+pay c b r) acc
      obtain ⟨w',hw',hm'⟩ := transOneB_dom kind pay c b v rs _ _ w hm
      exact ⟨w', hw.trans hw', hm'⟩
    · exact transOneB_ge kind pay c b v r hA rs _ h

theorem transAllB_dom (kind : RuleKind) (pay : ℕ → ℕ → ℕ → ℕ) :
    ∀ st acc, Dom acc (transAllB kind pay st acc)
  | [],acc => Dom.refl acc
  | ((c,b,_),v)::st,acc =>
    Dom.trans (transOneB_dom kind pay c b v [0,1,2] acc) (transAllB_dom kind pay st _)

theorem transAllB_ge (kind : RuleKind) (pay : ℕ → ℕ → ℕ → ℕ) (c b u v r : ℕ)
    (hA : BinaryAllowed kind c b r) (hr : r∈[0,1,2]) :
    ∀ st acc, ((c,b,u),v)∈st →
      ∃ w, v+pay c b r≤w ∧ ((c+xOf r,b+yOf r,0),w)∈transAllB kind pay st acc
  | [],_,h => absurd h List.not_mem_nil
  | ((c',b',u'),v')::st,acc,h => by
    unfold transAllB
    rcases List.mem_cons.mp h with h|h
    · obtain ⟨h1,rfl⟩ := Prod.mk.inj h
      obtain ⟨rfl,rfl,rfl⟩ := (show c=c' ∧ b=b' ∧ u=u' by simp only [Prod.mk.injEq] at h1; exact h1)
      obtain ⟨w,hw,hm⟩ := transOneB_ge kind pay c b v r hA [0,1,2] acc hr
      obtain ⟨w',hw',hm'⟩ := transAllB_dom kind pay st _ _ w hm
      exact ⟨w',hw.trans hw',hm'⟩
    · exact transAllB_ge kind pay c b u v r hA hr st _ h

/-- A general finite upper certificate for the three-role placement
    dynamic program. The payoff can be any integer upper bound. -/
def stateRunB (kind : RuleKind) (pay : ℕ → ℕ → ℕ → ℕ → ℕ) :
    ℕ → ℕ → States → States
  | 0,_,st => st
  | n+1,k,st => stateRunB kind pay n (k+1) (transAllB kind (pay k) st [])

theorem stateRunB_sound (kind : RuleKind) (pay : ℕ → ℕ → ℕ → ℕ → ℕ)
    (roles : ℕ → ℕ) (actual : ℕ → ℝ) :
    ∀ (n k c b u v : ℕ) (st : States) (tot : ℝ), ((c,b,u),v)∈st → tot≤(v:ℝ) →
      (∀ j<n,roles (k+j)∈[0,1,2]) →
      (∀ j<n, c+(∑ i∈range (j+1),xOf (roles (k+i)))≤kind.nC ∧
        b+(∑ i∈range (j+1),yOf (roles (k+i)))≤kind.nL) →
      (∀ j<n, actual (k+j)≤pay (k+j)
        (c+∑ i∈range j,xOf (roles (k+i))) (b+∑ i∈range j,yOf (roles (k+i))) (roles (k+j))) →
      tot+∑ j∈range n, actual (k+j)≤(maxV (stateRunB kind pay n k st):ℝ)
  | 0,k,c,b,u,v,st,tot,h,hv,_,_,_ => by
    simp only [stateRunB,sum_range_zero,add_zero]
    exact hv.trans (by exact_mod_cast le_maxV st _ _ h)
  | n+1,k,c,b,u,v,st,tot,h,hv,hr,hcap,hpay => by
    have hc0 := hcap 0 (by omega)
    have hA : BinaryAllowed kind c b (roles k) := by
      simpa [BinaryAllowed,sum_range_succ] using hc0
    have hR : roles k∈[0,1,2] := by simpa using hr 0 (by omega)
    obtain ⟨w,hw,hm⟩ := transAllB_ge kind (pay k) c b u v (roles k) hA hR st [] h
    have hh := hpay 0 (by omega)
    simp only [sum_range_zero,add_zero] at hh
    have htot : tot+actual k≤w := by
      have hw' : (v:ℝ)+pay k c b (roles k)≤w := by exact_mod_cast hw
      linarith
    have hsum (f : ℕ → ℕ) (j : ℕ) :
        (∑ i∈range (j+1), f (k+i)) = (∑ i∈range j, f (k+1+i))+f k := by
      rw [sum_range_succ',add_zero]
      congr 1
      apply sum_congr rfl
      intro i hi
      congr 1
      omega
    have hcap' : ∀ j<n,
        c+xOf (roles k)+(∑ i∈range (j+1),xOf (roles (k+1+i)))≤kind.nC ∧
        b+yOf (roles k)+(∑ i∈range (j+1),yOf (roles (k+1+i)))≤kind.nL := by
      intro j hj
      have h' := hcap (j+1) (by omega)
      rw [hsum (fun i => xOf (roles i)) (j+1),hsum (fun i => yOf (roles i)) (j+1)] at h'
      exact ⟨by omega,by omega⟩
    have hp' : ∀ j<n,actual (k+1+j)≤pay (k+1+j)
        (c+xOf (roles k)+∑ i∈range j,xOf (roles (k+1+i)))
        (b+yOf (roles k)+∑ i∈range j,yOf (roles (k+1+i))) (roles (k+1+j)) := by
      intro j hj
      have h' := hpay (j+1) (by omega)
      rw [hsum (fun i => xOf (roles i)) j,hsum (fun i => yOf (roles i)) j] at h'
      have he : k+(j+1)=k+1+j := by omega
      rw [he] at h'
      convert h' using 3 <;> omega
    have ih := stateRunB_sound kind pay roles actual n (k+1)
      (c+xOf (roles k)) (b+yOf (roles k)) 0 w _ (tot+actual k) hm htot
      (fun j hj => by simpa only [show k+1+j=k+(j+1) by omega] using hr (j+1) (by omega))
      hcap' hp'
    have hsumR : (∑ i∈range (n+1),actual (k+i)) =
        (∑ i∈range n,actual (k+1+i))+actual k := by
      rw [sum_range_succ',add_zero]
      congr 1
      apply sum_congr rfl
      intro i hi
      congr 1
      omega
    rw [stateRunB,hsumR]
    linarith

end NDCSGeneral
