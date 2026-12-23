import NDCS.ListMixed7Sat

namespace NDCS.ListInst
open Finset GridCase GridBridge CaseInst Slice SatInst
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem supportAtTag_erase_singleton (I : Finset ℕ) (tag : ℕ→Fin 4) (n q : ℕ→ℕ) (K c k l₀ : ℕ)
    (S : Finset ℕ) (u : Fin 4) (hc : c<K) (hqc : (q c).Prime) (hq : ∀ i<K,(q i).Prime)
    (hqinj : ∀ i<K,∀ j<K,q i=q j→i=j) (hn₀ : n l₀=q c) :
    supportAtTag I tag n q K k S u≤supportAtTag (I.erase l₀) tag n q K k S u+
      (if k=c∧S=∅∧u=tag l₀ then 1 else 0) := by
  classical
  by_cases hh : k=c∧S=∅∧u=tag l₀
  · rw [if_pos hh]
    have := supportAtTag_le I tag n q K k S u
    omega
  · rw [if_neg hh,add_zero]
    unfold supportAtTag
    split_ifs with h
    · exact le_rfl
    · obtain ⟨e,he,hS⟩ := h
      obtain ⟨l,hl,heq⟩ := mem_image.1 he
      obtain ⟨hlI,hst⟩ := mem_filter.1 hl
      have hne : l≠l₀ := by
        intro he'
        subst l
        have ⟨hk,hdiv⟩ := stg_spec q K hst
        rw [hn₀] at hdiv
        have hqk : q k=q c := ((Nat.dvd_prime hqc).1 hdiv).resolve_left (hq k hk).ne_one
        have hec : k=c := hqinj k hk c hc hqk
        have hS0 : S=∅ := by
          have hf : (fun i=>if i<k then (n l₀).factorization (q i) else 0)=e := congrArg Prod.snd heq
          rw [← hS,← hf,filter_eq_empty_iff]
          intro i hi
          have hi' := mem_range.1 hi
          have hne' : q i≠q c := fun he=>by have := hqinj i (by omega) c hc he; omega
          change ¬ (if i<k then (n l₀).factorization (q i) else 0) ≠ 0
          rw [if_pos hi',hn₀,hqc.factorization,Finsupp.single_apply,if_neg (Ne.symm hne')]
          simp
        exact hh ⟨hec,hS0,(congrArg Prod.fst heq).symm⟩
      have hh' : (u,e)∈listKeys (I.erase l₀) tag n q K k :=
        mem_image.2 ⟨l,mem_filter.2 ⟨mem_erase.2 ⟨hne,hlI⟩,hst⟩,heq⟩
      exact False.elim (by rename_i hn; exact hn ⟨e,hh',hS⟩)
    · omega
    · omega

theorem supportWeight_erase_singleton (I : Finset ℕ) (tag : ℕ→Fin 4) (n q : ℕ→ℕ) (K c k l₀ : ℕ)
    (S : Finset ℕ) (hc : c<K) (hqc : (q c).Prime) (hq : ∀ i<K,(q i).Prime)
    (hqinj : ∀ i<K,∀ j<K,q i=q j→i=j) (hn₀ : n l₀=q c) :
    supportWeight (listKeys I tag n q K k) (range k) S≤
      supportWeight (listKeys (I.erase l₀) tag n q K k) (range k) S+(if k=c∧S=∅ then 1 else 0) := by
  classical
  rw [supportWeight_tag_decompose,supportWeight_tag_decompose]
  have hs := sum_le_sum (s:=Finset.univ) (fun u _=>supportAtTag_erase_singleton I tag n q K c k l₀ S u hc hqc hq hqinj hn₀)
  rw [sum_add_distrib] at hs
  by_cases he : k=c∧S=∅
  · simp only [he.1,he.2,true_and,if_true] at hs ⊢
    simpa using hs
  · have h0 : ∀ u : Fin 4,¬(k=c∧S=∅∧u=tag l₀) := fun u h=>he ⟨h.1,h.2.1⟩
    simp only [he,if_false,h0,sum_const_zero,add_zero] at hs ⊢
    exact hs

theorem singleton_delta_poly (c k : ℕ) (v : ℕ→ℝ) :
    listPoly (fun S=>if k=c∧S=∅ then 1 else 0) (range k) v=if k=c then 1 else 0 := by
  classical
  unfold listPoly
  by_cases hk : k=c
  · simp only [hk,true_and,if_true]
    rw [sum_eq_single ∅]
    · simp
    · intro S _ hS; simp [hS]
    · simp
  · simp [hk]

theorem allX_stage_delete (I : Finset ℕ) (tag : ℕ→Fin 4) (n : ℕ→ℕ) (q e P t R : ℕ→ℕ)
    (K c k l₀ : ℕ) (hc : c<K) (hqc : (q c).Prime) (hqP : ∀ i<K,(q i).Prime)
    (hqinj : ∀ i<K,∀ j<K,q i=q j→i=j) (hn₀ : n l₀=q c)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) (hPc : P c=7) (htc : t c=2) :
    hybridStageCost q e P t R (fun _=>true) (supportWeight (listKeys I tag n q K k) (range k)) k≤
    (if k=c then 1/6 else 0)+hybridStageCost q e P t R (fun _=>true)
      (supportWeight (listKeys (I.erase l₀) tag n q K k) (range k)) k := by
  let π := hybLaw q e R (aq q (deltaS P t)) (fun _=>true)
  let B := hybB e R (fun _=>true)
  let val := hybVal (fun _=>true)
  let w := supportWeight (listKeys I tag n q K k) (range k)
  let w' := supportWeight (listKeys (I.erase l₀) tag n q K k) (range k)
  let charge : ℝ := if k=c then 1/6 else 0
  have hsum : ∀ i,∑ b∈range (B i),π i b=1 := by
    intro i
    simp only [B,π,hybB,hybLaw,if_true,lawX]
    exact lawX_tail_total _ _ _
  have hconst : Ex π B val k (fun _=>charge) (fun _=>1)=charge :=
    Ex_const π B val hsum charge k _
  change Ex π B val k (fun v=>phi (P k) (t k) (listPoly w (range k) v)) _ ≤ charge+Ex π B val k (fun v=>phi (P k) (t k) (listPoly w' (range k) v)) _
  rw [← hconst,← Ex_add]
  apply Ex_mono_pt
  · intro i b _; exact hybLaw_nonneg q e P t R _ hq hp ht i b
  · intro β _
    let v := fillv val β k (fun _=>1)
    have hv : ∀ i<k,1≤v i := by
      intro i hi; rw [show v i=1+(β i:ℝ) by unfold v;rw [fillv_lt _ _ _ _ hi];simp [val,hybVal]]
      have hb : (0:ℝ) ≤ β i := by positivity
      linarith
    have hpoly := listPoly_le_weight w (fun S=>w' S+(if k=c∧S=∅ then 1 else 0)) k v
      (fun S _=>supportWeight_erase_singleton I tag n q K c k l₀ S hc hqc hqP hqinj hn₀) hv
    rw [listPoly_add,singleton_delta_poly] at hpoly
    refine (phi_mono _ _ (den_pos _ _ (hp k) (ht k)) hpoly).trans ?_
    change phi (P k) (t k) (listPoly w' (range k) v + (if k=c then 1 else 0)) ≤ charge+phi (P k) (t k) (listPoly w' (range k) v)
    by_cases hk : k=c
    · have hPc' : P k=7 := hk ▸ hPc
      have htc' : t k=2 := hk ▸ htc
      simp only [hk, hPc, htc, charge, if_true]
      have hh := MixedInst.phi_add_le 7 2 (by norm_num) (listPoly w' (range c) v) 1 (by norm_num)
      norm_num at hh ⊢
      simpa only [add_comm] using hh
    · simp [hk,charge]

end NDCS.ListInst
