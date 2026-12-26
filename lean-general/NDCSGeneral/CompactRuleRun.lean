import NDCSGeneral.CompactRulePayoff
import NDCSGeneral.BinaryRuleRun
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
open NDCS.ListProg
def dpValueC (kind : RuleKind) (ss : List Stage) (W L : ℕ) : ℕ :=
  maxV (dpRunB kind (numTab kind L) ss ss 3 (initCompact kind W L) [((0,0,0),0)]).2

theorem dpRunC_sound (kind : RuleKind) (ss : List Stage) (hq : GoodB ss)
    (W L : ℕ) (ρ : ℕ → Role)
    (hprob : ∀ m s,3≤m → m≤6 → m<s → s<3+ss.length → probAtB ss s≤probAtB ss m)
    (hcap : ∀ k,3≤k → k<3+ss.length →
      stC ρ k+xOf (codeOf (ρ k))≤kind.nC ∧ stB ρ k+yOf (codeOf (ρ k))≤kind.nL) :
    ∀ (qs : List Stage) (k : ℕ) (store : Store) (st : States), 3≤k →
      ss.drop (k-3)=qs → k+qs.length=3+ss.length → StoreInvC kind ss W L k store →
      (∃ v, ((stC ρ k,stB ρ k,0),v)∈st ∧
        (W:ℝ)*∑ i∈Ico 3 k,stageCostB kind ss L ρ i≤v) →
      (W:ℝ)*∑ i∈Ico 3 (3+ss.length),stageCostB kind ss L ρ i≤
        maxV (dpRunB kind (numTab kind L) ss qs k store st).2
  | [],k,store,st,_,_,hlen,_,⟨v,hv,hb⟩ => by
    simp only [List.length_nil,add_zero] at hlen
    rw [← hlen]
    exact hb.trans (by exact_mod_cast le_maxV st _ v hv)
  | (t,d)::qs,k,store,st,hk,hdrop,hlen,hS,⟨v,hv,hb⟩ => by
    have hkl : k-3<ss.length := by simp at hlen; omega
    have hkK : k<3+ss.length := by simp at hlen; omega
    have htd : ss.getD (k-3) (0,2)=(t,d) := by
      have hh : (ss.drop (k-3))[0]?=some (t,d) := by rw [hdrop]; rfl
      rw [List.getElem?_drop,add_zero] at hh
      rw [List.getD_eq_getElem?_getD,hh]; rfl
    have ht : tAtB ss k=t := by unfold tAtB; rw [htd]
    have hd : dAtB ss k=d := by unfold dAtB; rw [htd]
    have hdrop' : ss.drop (k+1-3)=qs := by
      rw [show k+1-3=k-3+1 by omega,← List.drop_drop,hdrop]
      rfl
    have hstep := storeInvC_step kind ss hq W L k hk hkl store hS
    rw [hd] at hstep
    simp only [dpRunB]
    apply dpRunC_sound kind ss hq W L ρ hprob hcap qs (k+1) _ _ (by omega) hdrop' (by simp at hlen; omega) hstep
    have ha := hcap k hk hkK
    have hA : BinaryAllowed kind (stC ρ k) (stB ρ k) (codeOf (ρ k)) := ha
    have hr : codeOf (ρ k)∈[0,1,2] := by cases ρ k <;> simp [codeOf]
    obtain ⟨w,hw,hm⟩ := transAllB_ge kind (payoffB (numTab kind L) ss store t d)
      _ _ _ v _ hA hr st [] hv
    rw [← stC_succ ρ k hk,← stB_succ ρ k hk] at hm
    refine ⟨w,hm,?_⟩
    have hpay := payoffC_sound kind ss hq W L k hk hkl
      (fun m s hm hm6 hms hs => hprob m s hm hm6 hms (hs.trans hkK)) ρ store hS ha.1 ha.2
    change (W:ℝ)*stageCostB kind ss L ρ k≤_ at hpay
    rw [ht,hd] at hpay
    rw [Finset.sum_Ico_succ_top hk,mul_add]
    have hw' : (v:ℝ)+payoffB (numTab kind L) ss store t d (stC ρ k) (stB ρ k) (codeOf (ρ k))≤w := by exact_mod_cast hw
    linarith

theorem dpValueC_sound (kind : RuleKind) (ss : List Stage) (hq : GoodB ss)
    (W L : ℕ) (hL : 1≤L) (ρ : ℕ → Role)
    (hprob : ∀ m s,3≤m → m≤6 → m<s → s<3+ss.length → probAtB ss s≤probAtB ss m)
    (hcap : ∀ k,3≤k → k<3+ss.length →
      stC ρ k+xOf (codeOf (ρ k))≤kind.nC ∧ stB ρ k+yOf (codeOf (ρ k))≤kind.nL) :
    (W:ℝ)*∑ i∈Ico 3 (3+ss.length), stageCostB kind ss L ρ i≤dpValueC kind ss W L := by
  exact dpRunC_sound kind ss hq W L ρ hprob hcap ss 3 (initCompact kind W L) [((0,0,0),0)] le_rfl rfl
    rfl (storeInvC_init kind ss W L hL) ⟨0,by simp [stC,stB,before],by simp⟩

end NDCSGeneral
