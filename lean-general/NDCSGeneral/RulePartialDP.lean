import NDCSGeneral.CompactRuleRun
import NDCSGeneral.RulePrefix
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
open NDCS.ListProg BinaryRuleCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 300000
attribute [local irreducible] bStages
def dpValuePartialC (kind : RuleKind) (ss : List Stage) (W L N : ℕ) : ℕ :=
  maxV (dpRunB kind (numTab kind L) ss (ss.take N) 3 (initCompact kind W L) [((0,0,0),0)]).2

theorem dpRunC_partial_sound (kind : RuleKind) (ss : List Stage) (hq : GoodB ss)
    (W L N : ℕ) (hN : N≤ss.length) (ρ : ℕ → Role)
    (hprob : ∀ m s,3≤m → m≤6 → m<s → s<3+ss.length → probAtB ss s≤probAtB ss m)
    (hcap : ∀ k,3≤k → k<3+ss.length →
      stC ρ k+xOf (codeOf (ρ k))≤kind.nC ∧ stB ρ k+yOf (codeOf (ρ k))≤kind.nL) :
    ∀ (qs : List Stage) (k : ℕ) (store : Store) (st : States), 3≤k →
      (ss.take N).drop (k-3)=qs → k+qs.length=3+N → StoreInvC kind ss W L k store →
      (∃ v, ((stC ρ k,stB ρ k,0),v)∈st ∧
        (W:ℝ)*∑ i∈Ico 3 k,stageCostB kind ss L ρ i≤v) →
      (W:ℝ)*∑ i∈Ico 3 (3+N),stageCostB kind ss L ρ i≤
        maxV (dpRunB kind (numTab kind L) ss qs k store st).2
  | [],k,store,st,_,_,hlen,_,⟨v,hv,hb⟩ => by
    simp only [List.length_nil,add_zero] at hlen
    rw [← hlen]
    exact hb.trans (by exact_mod_cast le_maxV st _ v hv)
  | (t,d)::qs,k,store,st,hk,hdrop,hlen,hS,⟨v,hv,hb⟩ => by
    have hkl : k-3<ss.length := by simp at hlen; omega
    have hkK : k<3+ss.length := by simp at hlen; omega
    have htd : ss.getD (k-3) (0,2)=(t,d) := by
      have hh : ((ss.take N).drop (k-3))[0]?=some (t,d) := by rw [hdrop]; rfl
      rw [List.getElem?_drop,add_zero,List.getElem?_take] at hh
      simp [show k-3<N by simp at hlen; omega] at hh
      rw [List.getD_eq_getElem?_getD,hh]; rfl
    have ht : tAtB ss k=t := by unfold tAtB; rw [htd]
    have hd : dAtB ss k=d := by unfold dAtB; rw [htd]
    have hdrop' : (ss.take N).drop (k+1-3)=qs := by
      rw [show k+1-3=k-3+1 by omega,← List.drop_drop,hdrop]
      rfl
    have hstep := storeInvC_step kind ss hq W L k hk hkl store hS
    rw [hd] at hstep
    simp only [dpRunB]
    apply dpRunC_partial_sound kind ss hq W L N hN ρ hprob hcap qs (k+1) _ _ (by omega) hdrop' (by simp at hlen; omega) hstep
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

theorem dpValuePartialC_sound (kind : RuleKind) (ss : List Stage) (hq : GoodB ss)
    (W L N : ℕ) (hN : N≤ss.length) (hL : 1≤L) (ρ : ℕ → Role)
    (hprob : ∀ m s,3≤m → m≤6 → m<s → s<3+ss.length → probAtB ss s≤probAtB ss m)
    (hcap : ∀ k,3≤k → k<3+ss.length →
      stC ρ k+xOf (codeOf (ρ k))≤kind.nC ∧ stB ρ k+yOf (codeOf (ρ k))≤kind.nL) :
    (W:ℝ)*∑ i∈Ico 3 (3+N),stageCostB kind ss L ρ i≤dpValuePartialC kind ss W L N := by
  exact dpRunC_partial_sound kind ss hq W L N hN ρ hprob hcap (ss.take N) 3
    (initCompact kind W L) [((0,0,0),0)] le_rfl rfl (by rw [List.length_take,min_eq_left hN])
    (storeInvC_init kind ss W L hL) ⟨0,by simp [stC,stB,before],by simp⟩

noncomputable def shortRulePrefix (N : ℕ) (r : Rule ℕ) : ℝ :=
  ∑ k∈range N,
    bexp ((List.range k).map fun i=>((2:ℝ)/(bStages.getD i (0,2)).2,ruleRole r i))
      (fullRuleCost r k (bStages.getD k (0,2)).1 (bStages.getD k (0,2)).2)

theorem shortRulePrefix_le (N : ℕ) (hN : N≤bStages.length) (r : Rule ℕ) (hr : r.Distinct) :
    shortRulePrefix N r≤
      (∑ i∈Ico 3 (3+N),stageCostB r.kind bStages 48 (ruleShift r) i)
      +(1:ℝ)/10^12 := by
  unfold shortRulePrefix
  rw [sum_Ico_eq_sum_range,show 3+N-3=N by omega]
  let a := fun i => (2:ℝ)/(bStages.getD i (0,2)).2
  have ha : ∀ i, 0≤a i ∧ a i≤1 := by
    intro i
    have h := probAtB_mem bStages bStages_den (i+3)
    simpa [a,probAtB,dAtB] using h
  calc _ ≤ ∑ k∈range N, (stageCostB r.kind bStages 48 (ruleShift r) (3+k) +
         (26000000:ℝ)*4/4^48) := by
        apply sum_le_sum
        intro k hk
        have hd : 2≤(bStages.getD k (0,2)).2 := by
          simpa [dAtB] using dAtB_ge bStages bStages_den (k+3)
        have h := fullRuleCost_trunc_expect a ha r k (bStages.getD k (0,2)).1 (bStages.getD k (0,2)).2 48 (ruleRole r) hd
          (roleSuccess_centre_le_one r k)
        rw [show 3+k=k+3 by omega,ruleShift_stageCost r hr]
        refine h.trans (add_le_add le_rfl ?_)
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (rulePrefixMoment k ((mem_range.mp hk).le.trans hN)) (by norm_num)
    _ = (∑ x∈range N, stageCostB r.kind bStages 48 (ruleShift r) (3+x))+
        (N:ℝ)*(26000000*4/4^48) := by
        rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    _ ≤ _ := by
      apply add_le_add le_rfl
      have hlen : bStages.length≤5001 := by decide +kernel
      have hlenR : (N:ℝ)≤5001 := by exact_mod_cast hN.trans hlen
      have h := mul_le_mul_of_nonneg_right hlenR (by positivity : (0:ℝ)≤26000000*4/4^48)
      norm_num at h ⊢
      linarith

theorem shortRulePrefix_dp (N : ℕ) (hN : N≤bStages.length) (r : Rule ℕ) (hr : r.Distinct) :
    shortRulePrefix N r≤(dpValuePartialC r.kind bStages (10^40) 48 N:ℝ)/10^40+(1:ℝ)/10^12 := by
  refine (shortRulePrefix_le N hN r hr).trans (add_le_add ?_ le_rfl)
  have h := dpValuePartialC_sound r.kind bStages bStages_den (10^40) 48 N hN (by decide) (ruleShift r)
    bStages_topProb (fun k hk _=>ruleShift_cap r hr k hk)
  apply (le_div_iff₀ (by positivity)).mpr
  norm_num at h ⊢
  linarith

end NDCSGeneral
