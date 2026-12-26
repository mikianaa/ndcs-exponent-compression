import NDCSGeneral.TwoCoreArithmetic
import NDCSGeneral.RectangleDistortion
import NDCSGeneral.RectangleBareKeys
namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid

def RectangleCaps (two : Bool) (T₁ T₂ T₃ : Finset ℕ) : Prop :=
  if two then T₁.card≤0 ∧ T₂.card≤2 ∧ T₃.card≤4
  else T₁.card≤2 ∧ ((T₂.card≤2 ∧ T₃.card≤6) ∨ (T₂.card≤3 ∧ T₃.card≤3))

noncomputable def prefixBareSet {ι : Type*} (J : Finset ι) (n : ι→ℕ) (q : ℕ→ℕ) (P c : ℕ) : Finset ℕ := by
  classical
  exact (range P).filter (fun k=>∃ l∈J,n l=c*q (k+2))

noncomputable def rectangleFlag (P : ℕ) (T : Finset ℕ) (k : ℕ) : Bool :=
  decide (P≤k ∨ k∈T)

theorem rectangle_arithmetic_noncover {ι : Type*}
    (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (two : Bool) (N P : ℕ)
    (q : ℕ → ℕ) (δ : ℕ → ℝ) (ss : List Stage)
    (hq0 : q 0=3) (hq1 : q 1=5) (hqall : ∀ i, 2≤q i)
    (hδ : ∀ k, 0≤δ k ∧ δ k≤1/2) (hδ0 : δ 0=0) (hδ1 : δ 1=0)
    (hprime : ∀ i<ss.length+2, (q i).Prime)
    (hinj : Set.InjOn q (Set.Iio (ss.length+2)))
    (hparam : ∀ k<ss.length, (q (k+2):ℝ)*δ (k+2)=(ss.getD k (0,2)).1/2 ∧
      1/((q (k+2):ℝ)*(1-δ (k+2)))=2/(ss.getD k (0,2)).2)
    (hden : ∀ s∈ss, 2≤s.2)
    (hgt : ∀ l∈I, 1<n l) (hsq : ∀ l∈I, Squarefree (n l))
    (hall : ∀ l∈I, ∀ p∈(n l).primeFactors, ∃ i<ss.length+2, q i=p)
    (hsing₁ : (I.filter (fun l => n l=3)).card≤1)
    (hsing₂ : (I.filter (fun l => n l=5)).card≤2)
    (hpair : (I.filter (fun l => n l=15)).card≤N)
    (hcount : ∀ z, z≠3 → (I.filter (fun l => n l=z)).card ≤
      typeWeight (rectW₁ two) 2 2 (decide (3∣z),decide (5∣z)))
    (hP : P≤ss.length)
    (hcap : ∀ (a₁ : Fin 2→Fin 3) (a₂ : Fin 3→Fin 5),
      Function.Injective a₁ → Function.Injective a₂ →
      (∀ l∈I,n l=3 → residue 3 (by decide) (b l)∉Set.range a₁) →
      (∀ l∈I,n l=5 → residue 5 (by decide) (b l)∉Set.range a₂) →
      let J := surviving2 I n b a₁ a₂
      RectangleCaps two (prefixBareSet J n q P 3) (prefixBareSet J n q P 5) (prefixBareSet J n q P 15))
    (hnum : ∀ T₁ T₂ T₃ : Finset ℕ, RectangleCaps two T₁ T₂ T₃ →
      T₁⊆range P → T₂⊆range P → T₃⊆range P →
      (N:ℝ)/6+(∑ k∈range ss.length,selectedChord two
        (rectangleFlag P T₁ k) (rectangleFlag P T₂ k) (rectangleFlag P T₃ k)
        (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (ss.length+1) (lawAfter (ss.take k) delta0)/60)<1) :
    ¬ CoversFam I n b := by
  classical
  intro hcov
  let r₁ := 2
  let r₂ := 3
  let c₁ := 3
  let c₂ := 5
  let w₁ := rectW₁ two
  let w₂ := 2
  let w₃ := 2
  have hc : c₁≠c₂ := by decide
  have hr₁ : 2≤r₁ := by decide
  have hr₂ : 2≤r₂ := by decide
  haveI : NeZero r₁ := ⟨by decide⟩
  haveI : NeZero r₂ := ⟨by decide⟩
  haveI : NeZero c₁ := ⟨by decide⟩
  haveI : NeZero c₂ := ⟨by decide⟩
  obtain ⟨a₁,ha₁,havoid₁⟩ := choose_core_digitsR I n b r₁ c₁ (by decide) hsing₁
  obtain ⟨a₂,ha₂,havoid₂⟩ := choose_core_digitsR I n b r₂ c₂ (by decide) hsing₂
  let K := ss.length+2
  let J := surviving2 I n b a₁ a₂
  let last := fun l => lastIndex q K (n l)
  let need := wordNeed q n
  let digit := wordDigit2 q (fun i => by have := hqall i; omega) b a₁ a₂
  have hlast (l : ι) (hl : l∈J) :
      1≤last l ∧ last l<K ∧ need l (last l)=true := by
    have hI := (mem_filter.mp hl).1
    obtain ⟨h1,h2,h3⟩ := lastIndex_ordinaryR q K (n l) c₁ hq0 (hgt l hI) (hsq l hI)
      (surviving2_ne_core1 I n b a₁ a₂ havoid₁ l hl) (hall l hI)
    exact ⟨h1,h2,decide_eq_true h3⟩
  have hcore (l : ι) (hl : l∈atStage J last 1) : n l=c₁*c₂ := by
    obtain ⟨hlJ,hl1⟩ := mem_filter.mp hl
    have hI := (mem_filter.mp hlJ).1
    have hd : q (last l)∣n l := of_decide_eq_true (hlast l hlJ).2.2
    rw [hl1] at hd
    exact core_pair_of_last_one q K (n l) c₁ c₂ (by simp [K]) hq0 hq1 hc hprime
      (hgt l hI) (hsq l hI) (hall l hI) (surviving2_ne_core2 I n b a₁ a₂ havoid₂ l hlJ)
      hl1 hd
  haveI hnon (i : ℕ) : Nonempty (alphabet2 r₁ r₂ q i) := by
    unfold alphabet2
    split_ifs
    · exact Fin.pos_iff_nonempty.mp (by omega)
    · exact Fin.pos_iff_nonempty.mp (by omega)
    · exact Fin.pos_iff_nonempty.mp (by have := hqall i; omega)
  have hcard (i : ℕ) : 2≤Fintype.card (alphabet2 r₁ r₂ q i) := by
    change 2≤Fintype.card (Fin (if i=0 then r₁ else if i=1 then r₂ else q i))
    rw [Fintype.card_fin]
    split_ifs
    · exact hr₁
    · exact hr₂
    · exact hqall i
  have hcard0 : Fintype.card (alphabet2 r₁ r₂ q 0)=r₁ := by
    change Fintype.card (Fin r₁)=r₁
    simp
  have hcard1 : Fintype.card (alphabet2 r₁ r₂ q 1)=r₂ := by
    change Fintype.card (Fin r₂)=r₂
    simp
  have ha0 : atomBound (Y:=alphabet2 r₁ r₂ q) δ 0=1/(r₁:ℝ) := by
    unfold atomBound
    rw [hcard0,hδ0]
    simp
  have ha1 : atomBound (Y:=alphabet2 r₁ r₂ q) δ 1=1/(r₂:ℝ) := by
    unfold atomBound
    rw [hcard1,hδ1]
    simp
  have hparam' : ∀ k<ss.length, (Fintype.card (alphabet2 r₁ r₂ q (k+2)):ℝ)*δ (k+2) =
      (ss.getD k (0,2)).1/2 ∧ atomBound (Y:=alphabet2 r₁ r₂ q) δ (k+2)=2/(ss.getD k (0,2)).2 := by
    intro k hk
    unfold atomBound
    change (Fintype.card (Fin (if k+2=0 then r₁ else if k+2=1 then r₂ else q (k+2))):ℝ)*δ (k+2)=_ ∧
      1/((Fintype.card (Fin (if k+2=0 then r₁ else if k+2=1 then r₂ else q (k+2))):ℝ)*(1-δ (k+2)))=_
    simp only [show k+2≠0 by omega,show k+2≠1 by omega,if_false,Fintype.card_fin]
    exact hparam k hk
  let C := patternHit J last need digit
  let S := fun k => atStage J last (k+2)
  let A := fun (_k : ℕ) => patternDigits need digit
  let W := fun (_k : ℕ) => need
  let G := fun k mask T => (S k).filter (fun l => (need l 0,need l 1)=mask ∧ ordinarySupport2 need k l=T)
  have hginfo (k : ℕ) (mask : Bool×Bool) (T : Finset ℕ) {l : ι} (hl : l∈G k mask T) :
      l∈J ∧ last l=k+2 ∧ (need l 0,need l 1)=mask ∧ ordinaryKey2 q k (n l)=T := by
    obtain ⟨hst,hc,hs⟩ := mem_filter.mp hl
    obtain ⟨hJ,hk⟩ := mem_filter.mp hst
    exact ⟨hJ,hk,hc,(word_ordinarySupport_eq2 q n k l).symm.trans hs⟩
  have hgEq (k : ℕ) (mask : Bool×Bool) (T : Finset ℕ) {l e : ι}
      (hl : l∈G k mask T) (he : e∈G k mask T) : n l=n e := by
    obtain ⟨hlJ,hlk,hlc,hlkey⟩ := hginfo k mask T hl
    obtain ⟨heJ,hek,hec,hekey⟩ := hginfo k mask T he
    have hld : q (last l)∣n l := of_decide_eq_true (hlast l hlJ).2.2
    have hed : q (last e)∣n e := of_decide_eq_true (hlast e heJ).2.2
    rw [hlk] at hld
    rw [hek] at hed
    have hlI := (mem_filter.mp hlJ).1
    have heI := (mem_filter.mp heJ).1
    have hmask := hlc.trans hec.symm
    refine stage_key_modulus_eq2 q K k (n l) (n e) (by have := hgt l hlI; omega)
      (by have := hgt e heI; omega) (hsq l hlI) (hsq e heI) hprime (hall l hlI) (hall e heI)
      hlk hek hld hed (decide_eq_decide.mp (congrArg Prod.fst hmask))
      (decide_eq_decide.mp (congrArg Prod.snd hmask)) (hlkey.trans hekey.symm)
  have hgcount (k : ℕ) (mask : Bool×Bool) (T : Finset ℕ) :
      (G k mask T).card ≤ typeWeight w₁ w₂ w₃ mask := by
    by_cases hg : (G k mask T).Nonempty
    · obtain ⟨l,hl⟩ := hg
      have hsub : G k mask T ⊆ I.filter (fun e => n e=n l) := by
        intro e he
        exact mem_filter.mpr ⟨(mem_filter.mp (hginfo k mask T he).1).1,hgEq k mask T he hl⟩
      have h := (card_le_card hsub).trans (hcount (n l) (surviving2_ne_core1 I n b a₁ a₂ havoid₁ l (hginfo k mask T hl).1))
      have hmask := (hginfo k mask T hl).2.2.1
      simp only [need,wordNeed,hq0,hq1] at hmask
      rwa [hmask] at h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hg,card_empty]
      exact Nat.zero_le _
  have hcharge : stageHit (fun _ : PUnit => 1) C δ 0 + stageHit (fun _ : PUnit => 1) C δ 1 ≤
      (N:ℝ)/((r₁:ℝ)*r₂) := by
    have hneed : ∀ l∈atStage J last 1, need l 0=true := by
      intro l hl
      have hh := hcore l hl
      simp [need,wordNeed,hq0,hh,c₁,c₂]
    have hsub : atStage J last 1 ⊆ I.filter (fun l => n l=c₁*c₂) := by
      intro l hl
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hl).1).1,hcore l hl⟩
    exact core_pair_charge J last need digit δ r₁ r₂ N hcard0 hcard1 hδ0 hδ1
      (fun l hl => (hlast l hl).1) hneed ((card_le_card hsub).trans hpair)
  let T₁ := prefixBareSet J n q P 3
  let T₂ := prefixBareSet J n q P 5
  let T₃ := prefixBareSet J n q P 15
  have hcaps := hcap a₁ a₂ ha₁ ha₂ havoid₁ havoid₂
  have hnum' := hnum T₁ T₂ T₃ hcaps (filter_subset _ _) (filter_subset _ _) (filter_subset _ _)
  have hflag (k : ℕ) (mask : Bool×Bool) (hk : k<ss.length)
      (h : bareAllowed (rectangleFlag P T₁ k) (rectangleFlag P T₂ k) (rectangleFlag P T₃ k) mask=false) :
      supportMultiplicity2 (S k) need k mask ∅=0 := by
    classical
    have hP' : k<P := by
      by_contra hn
      obtain ⟨x,y⟩ := mask
      cases x <;> cases y <;> simp [bareAllowed,rectangleFlag,hn] at h
    have hempty : G k mask ∅=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      obtain ⟨hJ,hstage,hmask,hkey⟩ := hginfo k mask ∅ hl
      have hI := (mem_filter.mp hJ).1
      have hdiv : q (k+2)∣n l := by
        have := of_decide_eq_true (hlast l hJ).2.2
        rw [hstage] at this
        exact this
      have he := bare_modulus_of_key q K k (n l) (by dsimp [K]; omega)
        (by have := hgt l hI; omega) (hsq l hI) hprime hinj (hall l hI) hstage hdiv hkey
      have hb0 : decide (3∣n l)=mask.1 := by
        simpa [need,wordNeed,hq0] using congrArg Prod.fst hmask
      have hb1 : decide (5∣n l)=mask.2 := by
        simpa [need,wordNeed,hq1] using congrArg Prod.snd hmask
      have he0 : (if 3∣n l then 3 else 1)=(if mask.1 then 3 else 1) := by
        by_cases h : 3∣n l <;> simp [h] at hb0 <;> simp [h,←hb0]
      have he1 : (if 5∣n l then 5 else 1)=(if mask.2 then 5 else 1) := by
        by_cases h : 5∣n l <;> simp [h] at hb1 <;> simp [h,←hb1]
      rw [hq0,hq1,he0,he1] at he
      obtain ⟨x,y⟩ := mask
      cases x <;> cases y
      · simp [bareAllowed] at h
      · simp [bareAllowed,rectangleFlag,hP'] at h
        apply h
        exact mem_filter.mpr ⟨mem_range.mpr hP',⟨l,hJ,by simpa using he⟩⟩
      · simp [bareAllowed,rectangleFlag,hP'] at h
        apply h
        exact mem_filter.mpr ⟨mem_range.mpr hP',⟨l,hJ,by simpa using he⟩⟩
      · simp [bareAllowed,rectangleFlag,hP'] at h
        apply h
        exact mem_filter.mpr ⟨mem_range.mpr hP',⟨l,hJ,by simpa using he⟩⟩
    change (G k mask ∅).card=0
    rw [hempty,card_empty]
  refine rectangle_distortion_contradiction two (rectangleFlag P T₁) (rectangleFlag P T₂) (rectangleFlag P T₃)
    C δ ss hδ hcard ha0 ha1 hparam' hden ((N:ℝ)/6) (by norm_num [r₁,r₂] at hcharge ⊢; exact hcharge) S A W ?_ ?_ ?_ hnum' ?_
  · intro k l hl i hi
    exact patternDigits_card need digit l i hi
  · intro k x
    exact patternHit_count J last need digit (k+2) x
  · intro k hk v hv
    exact two_core_count_bare_envelope (S k) need k w₁ w₂ w₃ _ _ _ v hv
      (fun mask T _ => hgcount k mask T) (fun mask h=>hflag k mask hk h)
  · intro x
    exact pattern_cover_unc J last need digit K (fun l hl => (hlast l hl).2.2)
      (fun l hl => (hlast l hl).2.1)
      (surviving_words_cover2 I n b hcov hgt hsq q K (by simp [K]) hq0 hq1
        (fun i => by have := hqall i; omega) hprime hinj a₁ a₂ ha₁ ha₂) x

end NDCSGeneral
