import NDCSGeneral.Mixed7RouteHelpers
import NDCSGeneral.RectangleRouting
import NDCSGeneral.ExtraArithmetic
import NDCSGeneral.RemainingCases
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid BinaryRuleCheck
open NDCS.ListProg
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] bStages ruleSchedule Average7Prefix.stages

theorem mixed7_arithmetic_noncover {ι : Type*} (I : Finset ι) (n : ι→ℕ) (b : ι→ℤ)
    (tag : ι→ℕ) (htag : ∀ l∈I,tag l≤3)
    (hgt : ∀ l∈I,1<n l) (hsq : ∀ l∈I,Squarefree (n l))
    (hcop : ∀ l∈I,¬2∣n l ∧ ¬3∣n l)
    (hinj : ∀ c,Set.InjOn n (I.filter fun l=>tag l=c))
    (hH : ShortIntersecting ((I.filter fun l=>tag l=2).image fun l=>(n l).primeFactors))
    (hK : ∀ l∈I,tag l=2→2≤(n l).primeFactors.card)
    (hC : ∀ l∈I,tag l=3→2≤(n l).primeFactors.card)
    (hstar : ∀ l∈I,tag l=1∨tag l=3→7∣n l)
    (pairs : Finset ℕ) (hpairs : ∀ p∈pairs,p.Prime∧7<p∧p≤I.sup n)
    (hpair : ∀ l∈I,tag l=3→∀ p, p.Prime→7<p→n l=7*p→p∈pairs)
    (hcross : ∀ l∈I,tag l=2→¬7∣n l→∀ p∈pairs,p∣n l) :
    ¬ CoversFam I n b := by
  classical
  intro hcov
  let hi := max 33554432 (max 7 (I.sup n))
  let ss := ruleSchedule hi
  let K := ss.length
  let q := rulePrime ss
  let δ := ruleDelta ss
  have hqall : ∀ i,2≤q i := rulePrime_ge_two hi
  have hq : ∀ i<K,(q i).Prime := ruleSchedule_prime hi
  have hqi : Set.InjOn q (Set.Iio K) := ruleSchedule_inj hi
  have hsup : I.sup n≤hi := (le_max_right 7 (I.sup n)).trans (le_max_right 33554432 (max 7 (I.sup n)))
  have hall : ∀ l∈I,∀ p∈(n l).primeFactors,∃ i<K,q i=p := by
    intro l hl p hp
    obtain ⟨hP,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hc := hcop l hl
    have h5 : 5≤p := by
      by_contra! hh
      have hp2 := hP.two_le
      rcases (show p=2 ∨ p=3 ∨ p=4 by omega) with rfl|rfl|rfl
      · exact hc.1 hd
      · exact hc.2 hd
      · norm_num at hP
    exact ruleSchedule_contains hi p hP h5
      ((Nat.le_of_dvd (by have := hgt l hl; omega) hd).trans ((le_sup (f:=n) hl).trans hsup))
  let last := fun l=>lastIndex q K (n l)
  let need := wordNeed q n
  let r := q 0
  haveI : NeZero r := ⟨by have := hqall 0; omega⟩
  let allowed : Fin r → Fin r := id
  let digit := wordDigitR q (fun i=>by have := hqall i; omega) b allowed
  have hlast : ∀ l∈I,last l<K ∧ need l (last l)=true := by
    intro l hl
    have h := primeIndices_last q K (n l) (hgt l hl) (hall l hl)
    exact ⟨h.1,decide_eq_true h.2⟩
  haveI hnon (i : ℕ) : Nonempty (alphabetR r q i) := by
    unfold alphabetR
    split_ifs
    · exact Fin.pos_iff_nonempty.mp (by have := hqall 0; omega)
    · exact Fin.pos_iff_nonempty.mp (by have := hqall i; omega)
  have hcard_eq (i : ℕ) : Fintype.card (alphabetR r q i)=q i := by
    change Fintype.card (Fin (if i=0 then r else q i))=q i
    rw [Fintype.card_fin]
    split_ifs with h
    · subst i; rfl
    · rfl
  have hcard : ∀ i,2≤Fintype.card (alphabetR r q i) := fun i => hcard_eq i ▸ hqall i
  have hparam : ∀ k<ss.length, (Fintype.card (alphabetR r q k):ℝ)*δ k=(ss.getD k (0,2)).1/2 ∧
    atomBound (Y:=alphabetR r q) δ k=2/(ss.getD k (0,2)).2 := by
    intro k hk
    unfold atomBound
    rw [hcard_eq]
    exact ruleDelta_param hi k hk
  let C := patternHit I last need digit
  let S := fun k=>atStage I last k
  let G := fun k c=>(S k).filter (fun l=>tag l=c)
  have hGsub (k c : ℕ) : G k c⊆I.filter (fun l=>tag l=c) := by
    intro l hl
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hl).1).1,(mem_filter.mp hl).2⟩
  have hGkey (k c : ℕ) (hk : k<K) : Set.InjOn (previousKey need k) (G k c) := by
    intro l hl m hm he
    have hlI := (mem_filter.mp (hGsub k c hl)).1
    have hmI := (mem_filter.mp (hGsub k c hm)).1
    have hlk := (mem_filter.mp (mem_filter.mp hl).1).2
    have hmk := (mem_filter.mp (mem_filter.mp hm).1).2
    have hld : q k∣n l := by have hh := of_decide_eq_true (hlast l hlI).2; simpa [need,wordNeed,last,hlk] using hh
    have hmd : q k∣n m := by have hh := of_decide_eq_true (hlast m hmI).2; simpa [need,wordNeed,last,hmk] using hh
    have hlkey := primeIndices_stage_key q K n l k hk hlk hld
    have hmkey := primeIndices_stage_key q K n m k hk hmk hmd
    have heq : primeIndices q K (n l)=primeIndices q K (n m) := by rw [hlkey,hmkey,he]
    apply hinj c (hGsub k c hl) (hGsub k c hm)
    apply squarefree_eq_of_support (hsq l hlI) (hsq m hmI)
    rw [← primeIndices_support q K _ (by have := hgt l hlI; omega) hq (hall l hlI),
      ← primeIndices_support q K _ (by have := hgt m hmI; omega) hq (hall m hmI),heq]
  have h17 : q 1=7 := by
    change rulePrime ss 1=7
    unfold ss ruleSchedule rulePrime
    rw [List.map_append,List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [List.length_map]; decide +kernel)]
    decide +kernel
  have h05 : q 0=5 := by
    change rulePrime ss 0=5
    unfold ss ruleSchedule rulePrime
    rw [List.map_append,List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [List.length_map]; decide +kernel)]
    decide +kernel
  have hK2 : 2≤K := by
    have hh : 2≤bStages.length := by decide +kernel
    simp [K,ss,ruleSchedule]; omega
  have hP : bStages.length≤K := by simp [K,ss,ruleSchedule]
  have hP2 : 2≤bStages.length := by decide +kernel
  let supp := fun l=>primeIndices q K (n l)
  have hSupp (l : ι) (hl : l∈I) : (supp l).image q=(n l).primeFactors :=
    primeIndices_support q K _ (by have := hgt l hl; omega) hq (hall l hl)
  have hGmem (k c : ℕ) (l : ι) (hl : l∈G k c) : l∈I ∧ tag l=c ∧ last l=k := by
    exact ⟨(mem_filter.mp (hGsub k c hl)).1,(mem_filter.mp hl).2,(mem_filter.mp (mem_filter.mp hl).1).2⟩
  have hkey (k c : ℕ) (hk : k<K) (l : ι) (hl : l∈G k c) :
      supp l=insert k (previousKey need k l) := by
    obtain ⟨hli,_,hlk⟩ := hGmem k c l hl
    have hld : q k∣n l := by
      have hh := of_decide_eq_true (hlast l hli).2
      simpa [need,wordNeed,last,hlk] using hh
    exact primeIndices_stage_key q K n l k hk hlk hld
  have hstarG (k c : ℕ) (hk : k<K) (hc : c=1∨c=3) (l : ι) (hl : l∈G k c) :
      1∈insert k (previousKey need k l) := by
    rw [←hkey k c hk l hl]
    obtain ⟨hli,ht,_⟩ := hGmem k c l hl
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [h17]; exact hstar l hli (by rw [ht]; exact hc)⟩
  have hno (k c : ℕ) (hk : k<K) (hc : c=2∨c=3) (l : ι) (hl : l∈G k c) (hk1 : k=1) :
      previousKey need k l≠∅ := by
    intro hm
    obtain ⟨hli,ht,_⟩ := hGmem k c l hl
    have he := hSupp l hli
    rw [hkey k c hk l hl,hm,hk1] at he
    simp [h17] at he
    have hc' : 2≤(n l).primeFactors.card := by
      rcases hc with rfl|rfl
      · exact hK l hli ht
      · exact hC l hli ht
    rw [←he] at hc'
    simp at hc'
  have hbare (k : ℕ) (hk : k<K) (hk2 : 2≤k) (l : ι) (hl : l∈G k 3)
      (h : previousKey need k l={1}) : q k∈pairs := by
    obtain ⟨hli,ht,_⟩ := hGmem k 3 l hl
    have hp := hq k hk
    have hq7 : q k≠7 := by
      intro hh
      have hc := hqi (show k∈Set.Iio K from hk) (show 1∈Set.Iio K from (show 1<K by omega)) (hh.trans h17.symm)
      omega
    have hq5 : q k≠5 := by
      intro hh
      have hc := hqi (show k∈Set.Iio K from hk) (show 0∈Set.Iio K from (show 0<K by omega)) (hh.trans h05.symm)
      omega
    have hqgt : 7<q k := by
      have hmem := rulePrime_mem ss k hk
      have hge : 5≤q k := by
        change 5≤rulePrime ss k
        rw [show ss=ruleSchedule hi from rfl,ruleSchedule_eq] at hmem ⊢
        exact fullSchedule_ge5 _ (fun p hp=>(mem_Ioc.mp (mem_filter.mp ((Finset.mem_sort _).mp hp)).1).1) hmem
      rcases prime_ge5_cases hp hge with h|h|h
      · exact (hq5 h).elim
      · exact (hq7 h).elim
      · omega
    have hsq' : Squarefree (7*q k) := (Nat.squarefree_mul ((Nat.coprime_primes Nat.prime_seven hp).mpr (Ne.symm hq7))).mpr
      ⟨Nat.prime_seven.squarefree,hp.squarefree⟩
    have he := hSupp l hli
    rw [hkey k 3 hk l hl,h] at he
    have he' : (7*q k).primeFactors=(n l).primeFactors := by
      rw [Nat.primeFactors_mul (by decide : (7:ℕ)≠0) hp.ne_zero,Nat.prime_seven.primeFactors,hp.primeFactors,←he]
      simp [h17]
      exact Finset.insert_comm 7 (q k) ∅
    exact hpair l hli ht (q k) hp hqgt (squarefree_eq_of_support (hsq l hli) hsq' he'.symm)
  obtain ⟨rule,hrule,hperm⟩ := classify_index_supports q K (I.filter fun l=>tag l=2) n
    (fun l hl=>hgt l (mem_filter.mp hl).1) hq (fun l hl=>hall l (mem_filter.mp hl).1) hqi hH
    (fun l hl=>hK l (mem_filter.mp hl).1 (mem_filter.mp hl).2)
  have hpermG (k : ℕ) (hk : k<K) (l : ι) (hl : l∈G k 2) :
      rule.Permits (insert k (previousKey need k l)) := by
    rw [←hkey k 2 hk l hl]
    exact hperm l (hGsub k 2 hl)
  let a := atomBound (Y:=alphabetR r q) δ
  have ha := atomBound_range (Y:=alphabetR r q) δ (ruleDelta_range hi) hcard
  have hpa : ∀ k<K,a k=2/(ss.getD k (0,2)).2 := fun k hk=>(hparam k hk).2
  have hfirst (k : ℕ) (hk : k<K) :
      tripledTerm a (G k 0) (G k 1) need k (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 ≤
        mixed7Charge ss true k+(if k=1 then (1:ℝ)/2 else 0) := by
    have hh := mixed7_full_charge_le a ha (G k 0) (G k 1) need k
      (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (hGkey k 0 hk) (hGkey k 1 hk)
      (hstarG k 1 hk (Or.inl rfl))
    rw [roleProb_eq ss a k (fun i hi=>hpa i (hi.trans hk))] at hh
    change tripledTerm a (G k 0) (G k 1) need k _ _≤mixed7Charge ss true k+_ at hh
    by_cases he : k=1
    · subst k
      have hd : (ss.getD 1 (0,2)).2=12 := by rw [show ss=ruleSchedule hi from rfl,mixed7_schedule_form]; rfl
      rw [hd] at hh ⊢
      norm_num at hh ⊢
      exact hh
    · simpa [he] using hh
  have hsecond (k : ℕ) (hk : k<K) (bare : Bool)
      (hb : bare=false→∀ l∈G k 3,previousKey need k l≠{1}) :
      tripledTerm a (G k 0) (G k 3) need k (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 ≤mixed7Charge ss bare k := by
    have hh := tripled_mixed7_ex a ha (G k 0) (G k 3) need k
      (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (hGkey k 0 hk) (hGkey k 3 hk)
      (hstarG k 3 hk (Or.inr rfl)) (hno k 3 hk (Or.inr rfl)) bare hb
    rw [roleProb_eq ss a k (fun i hi=>hpa i (hi.trans hk))] at hh
    exact hh
  have hthird (k : ℕ) (hk : k<K) :
      tripledTerm a (G k 0) (G k 2) need k (ss.getD k (0,2)).1 (ss.getD k (0,2)).2≤ruleCharge ss rule k := by
    have hh := tripled_rule_ex a ha (G k 0) (G k 2) need k
      (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (hGkey k 0 hk) (hGkey k 2 hk)
      rule hrule (hpermG k hk)
    rw [roleProb_eq ss a k (fun i hi=>hpa i (hi.trans hk))] at hh
    exact hh
  have hdist : (∑ k∈range K,stageHit (fun _ : PUnit=>1) C δ k)≥1 := by
    have hcovered : ∀ x,¬Unc (fun _ : PUnit=>True) C K x := by
      apply pattern_cover_unc I last need digit K (fun l hl=>(hlast l hl).2) (fun l hl=>(hlast l hl).1)
      intro x
      obtain ⟨l,hl,hm⟩ := surviving_words_coverR I n b hcov hgt hsq q K (by omega) rfl
        (fun i=>by have := hqall i; omega) hq hqi allowed (fun _ _ h=>h) x
      exact ⟨l,(mem_filter.mp hl).1,hm⟩
    have hh := distortion_criterion (fun _ : PUnit=>1) (fun _=>True) C δ
      (fun _=>by norm_num) (fun k=>⟨(ruleDelta_range hi k).1,by linarith [(ruleDelta_range hi k).2]⟩) K hcovered
    have hu : uncMass (fun _ : PUnit=>(1:ℝ)) (fun _=>True) C δ 0=1 := by
      simp [uncMass,Unc,mu,Space,spaceFintype]
    rw [hu] at hh
    exact hh
  have hstage (k : ℕ) (hk : k<K) (U V W : ℝ)
      (h1 : tripledTerm a (G k 0) (G k 1) need k (ss.getD k (0,2)).1 (ss.getD k (0,2)).2≤U)
      (h2 : tripledTerm a (G k 0) (G k 2) need k (ss.getD k (0,2)).1 (ss.getD k (0,2)).2≤V)
      (h3 : tripledTerm a (G k 0) (G k 3) need k (ss.getD k (0,2)).1 (ss.getD k (0,2)).2≤W) :
      stageHit (fun _ : PUnit=>1) C δ k≤(U+V+W)/3 :=
    stageHit_three_bounds C δ ss (ruleDelta_range hi) hcard hparam (S k)
      (G k 0) (G k 1) (G k 2) (G k 3) need (patternDigits need digit)
      k hk (fun l _ i h=>patternDigits_card need digit l i h)
      (patternHit_count I last need digit k)
      (fun v=>sum_tag_split (S k) tag _ (fun l hl=>htag l (mem_filter.mp hl).1))
      U V W h1 h2 h3
  have hsumfirst : (∑ k∈range K,(mixed7Charge ss true k+(if k=1 then (1:ℝ)/2 else 0))) < (1296:ℝ)/1000 := by
    rw [sum_add_distrib]
    have he : (∑ k∈range K,if k=1 then (1:ℝ)/2 else 0)=1/2 := by simp [show 1<K by omega]
    rw [he]
    have hn := mixed7_full_numerical hi (le_max_left _ _)
    linarith
  by_cases hsmall : pairs.card≤3
  · let T := (range Average7Prefix.stages.tail.length).filter (fun j=>q (j+2)∈pairs)
    have hT : T⊆range Average7Prefix.stages.tail.length := filter_subset _ _
    have hTcard : T.card≤3 := by
      have hl : ∀ j∈T,j+2<K := by
        intro j hj
        have hj' := mem_range.mp (hT hj)
        have hh := mixed7_schedule_form hi
        have hlen : K=2+Average7Prefix.stages.tail.length+(ruleTail hi).length := by
          change (ruleSchedule hi).length=_
          rw [hh]; simp; omega
        omega
      have hi' : Set.InjOn (fun j=>q (j+2)) T := by
        intro i hi j hj he
        have he' := hqi (show i+2∈Set.Iio K from hl i hi) (show j+2∈Set.Iio K from hl j hj) he
        omega
      have hsub : T.image (fun j=>q (j+2))⊆pairs := by
        intro p hp
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
        exact (mem_filter.mp hj).2
      have hc := card_le_card hsub
      rw [card_image_of_injOn hi'] at hc
      omega
    let flag := fun k=>decide (k<2∨Average7Prefix.stages.tail.length≤k-2∨k-2∈T)
    have hf (k : ℕ) (hk : k<K) : flag k=false→∀ l∈G k 3,previousKey need k l≠{1} := by
      intro he l hl hm
      have hh : ¬(k<2∨Average7Prefix.stages.tail.length≤k-2∨k-2∈T) := by simpa [flag] using he
      have hk2 : 2≤k := by omega
      have hmem := hbare k hk hk2 l hl hm
      apply hh
      right; right
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (by omega),by simpa [show k-2+2=k by omega] using hmem⟩
    have hle := sum_le_sum (s:=range K) (fun k hk=>hstage k (mem_range.mp hk) _ _ _
      (hfirst k (mem_range.mp hk)) (hthird k (mem_range.mp hk)) (hsecond k (mem_range.mp hk) (flag k) (hf k (mem_range.mp hk))))
    rw [←sum_div,sum_add_distrib,sum_add_distrib] at hle
    have hn := mixed7_C_numerical hi (le_max_left _ _) T hTcard hT
    have hr := all_six_rules_verified hi (le_max_left _ _) rule hrule
    change (∑ k∈range K,mixed7Charge ss (flag k) k)<_ at hn
    change (∑ k∈range K,ruleCharge ss rule k)<_ at hr
    linarith
  · have hlarge : 4≤pairs.card := by omega
    obtain ⟨Q,hQ,hQc⟩ := exists_subset_card_eq hlarge
    have hchoose : ∀ p∈pairs,∃ i<K,q i=p := by
      intro p hp
      obtain ⟨hpp,hp7,hpl⟩ := hpairs p hp
      exact ruleSchedule_contains hi p hpp (by omega) (hpl.trans hsup)
    let idx := fun p : ℕ=>if hp:p∈pairs then Classical.choose (hchoose p hp) else 0
    have hidx (p : ℕ) (hp : p∈pairs) : idx p<K ∧ q (idx p)=p := by
      simpa [idx,hp] using Classical.choose_spec (hchoose p hp)
    let Q' := Q.image idx
    have hQ'c : Q'.card=4 := by
      rw [show Q'.card=(Q.image idx).card from rfl,card_image_of_injOn]
      · exact hQc
      · intro p hp p' hp' he
        have h := (hidx p (hQ hp)).2
        have h' := (hidx p' (hQ hp')).2
        rw [he] at h
        exact h.symm.trans h'
    have hQprob : ∀ i∈Q',a i≤1/7 := by
      intro i hiQ
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hiQ
      have hh := hidx p (hQ hp)
      have hp7 := (hpairs p (hQ hp)).2.1
      have hi2 : 2 ≤ idx p := by
        by_contra! hl
        have he : idx p=0∨idx p=1 := by omega
        rcases he with he|he
        · rw [he,h05] at hh; omega
        · rw [he,h17] at hh; omega
      have hd := ruleSchedule_d_ge14 hi (idx p) hi2 hh.1
      rw [hpa _ hh.1]
      have hd' : (14:ℝ)≤(ss.getD (idx p) (0,2)).2 := by exact_mod_cast hd
      apply (div_le_iff₀ (by linarith : (0:ℝ)<(ss.getD (idx p) (0,2)).2)).mpr
      linarith
    have hprodQ : (∏ i∈Q',a i)≤(1/7:ℝ)^4 := by
      calc
        _ ≤ ∏ _i∈Q',(1/7:ℝ) := prod_le_prod (fun i _=>(ha i).1) hQprob
        _ = _ := by rw [prod_const,hQ'c]
    let E := fun k=>(G k 2).filter (fun l=>7∣n l)
    let X := fun k=>(G k 2).filter (fun l=>¬7∣n l)
    let I' := (I.filter (fun l=>tag l=2∧¬7∣n l)).filter (fun l=>last l<bStages.length)
    have hI' (l : ι) (hl : l∈I') : l∈I ∧ tag l=2 ∧ ¬7∣n l ∧ last l<bStages.length := by
      obtain ⟨hl',hP⟩ := mem_filter.mp hl
      obtain ⟨hli,ht,h7⟩ := mem_filter.mp hl'
      exact ⟨hli,ht,h7,hP⟩
    have hkeys : Set.InjOn supp I' := by
      intro l hl m hm he
      obtain ⟨hli,ht,_,_⟩ := hI' l hl
      obtain ⟨hmi,ht',_,_⟩ := hI' m hm
      apply hinj 2 (mem_filter.mpr ⟨hli,ht⟩) (mem_filter.mpr ⟨hmi,ht'⟩)
      apply squarefree_eq_of_support (hsq l hli) (hsq m hmi)
      rw [←hSupp l hli,←hSupp m hmi,he]
    have hksp : ∀ l∈I',supp l⊆range bStages.length := by
      intro l hl i hi'
      have hh := hI' l hl
      have hle : i≤last l := le_sup (f:=id) hi'
      exact mem_range.mpr (hle.trans_lt hh.2.2.2)
    have hQsp : ∀ l∈I',Q'⊆supp l := by
      intro l hl i hi'
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi'
      obtain ⟨hli,ht,h7,hP'⟩ := hI' l hl
      obtain ⟨hidxK,he⟩ := hidx p (hQ hp)
      exact mem_filter.mpr ⟨mem_range.mpr hidxK,by rw [he]; exact hcross l hli ht h7 p (hQ hp)⟩
    have hweight := exceptional_support_sum I' supp hkeys Q' (range bStages.length) hksp hQsp a (fun i=>(ha i).1)
    have hprod := ruleSchedule_prob_prod hi a hpa
    have hweights : (∑ l∈I',∏ i∈supp l,a i)≤50*(1/7:ℝ)^4 := by
      refine hweight.trans ?_
      calc
        _ ≤ (1/7:ℝ)^4*(∏ i∈range bStages.length,(1+a i)) :=
          mul_le_mul_of_nonneg_right hprodQ (prod_nonneg fun i _=>by linarith [(ha i).1])
        _ ≤ (1/7:ℝ)^4*50 := mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = _ := by ring
    let W := fun k=>∑ l∈X k,∏ i∈insert k (previousKey need k l),a i
    have hWsum : (∑ k∈range bStages.length,W k)≤50*(1/7:ℝ)^4 := by
      have he : (∑ k∈range bStages.length,W k)=∑ l∈I',∏ i∈supp l,a i := by
        rw [←sum_fiberwise_of_maps_to (s:=I') (t:=range bStages.length) (g:=last)
          (fun l hl=>mem_range.mpr (hI' l hl).2.2.2) (fun l=>∏ i∈supp l,a i)]
        apply sum_congr rfl
        intro k hk
        have hk' := mem_range.mp hk
        have he' : X k=I'.filter (fun l=>last l=k) := by
          ext l
          simp only [X,G,S,atStage,I',mem_filter]
          constructor
          · rintro ⟨⟨⟨hli,hlast⟩,htag⟩,hn⟩
            exact ⟨⟨⟨hli,htag,hn⟩,hlast ▸ hk'⟩,hlast⟩
          · rintro ⟨⟨⟨hli,htag,hn⟩,_⟩,hlast⟩
            exact ⟨⟨⟨hli,hlast⟩,htag⟩,hn⟩
        unfold W
        rw [←he']
        apply sum_congr rfl
        intro l hl
        rw [←hkey k 2 (hk'.trans_le hP) l (mem_filter.mp hl).1]
      rw [he]
      exact hweights
    have hKprefix (k : ℕ) (hk : k<K) :
        tripledTerm a (G k 0) (G k 2) need k (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 ≤
          mixed7Charge ss true k+3*W k := by
      have he : E k∪X k=G k 2 := filter_union_filter_neg_eq _ _
      have hd : Disjoint (E k) (X k) := disjoint_filter_filter_neg _ _ _
      have hle := tripled_exception_bound a ha (G k 0) (E k) (X k) hd need k
        (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (hpa k hk)
      rw [he] at hle
      have he' := tripled_mixed7_ex a ha (G k 0) (E k) need k
        (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (hGkey k 0 hk)
        ((hGkey k 2 hk).mono (filter_subset _ _))
        (fun l hl=>by
          rw [←hkey k 2 hk l (mem_filter.mp hl).1]
          exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [h17]; exact (mem_filter.mp hl).2⟩)
        (fun l hl=>hno k 2 hk (Or.inl rfl) l (mem_filter.mp hl).1)
        true (by simp)
      rw [roleProb_eq ss a k (fun i hi=>hpa i (hi.trans hk))] at he'
      change tripledTerm a (G k 0) (E k) need k _ _≤mixed7Charge ss true k at he'
      change _≤_+3*W k at hle
      linarith
    let V := fun k=>if k<bStages.length then mixed7Charge ss true k+3*W k else ruleCharge ss rule k
    have hV (k : ℕ) (hk : k<K) :
        tripledTerm a (G k 0) (G k 2) need k (ss.getD k (0,2)).1 (ss.getD k (0,2)).2≤V k := by
      unfold V
      split_ifs
      · exact hKprefix k hk
      · exact hthird k hk
    have hle := sum_le_sum (s:=range K) (fun k hk=>hstage k (mem_range.mp hk) _ _ _
      (hfirst k (mem_range.mp hk)) (hV k (mem_range.mp hk)) 
      (hsecond k (mem_range.mp hk) true (by simp)))
    rw [←sum_div,sum_add_distrib,sum_add_distrib] at hle
    have hVs : (∑ k∈range K,V k) =
        (∑ k∈range bStages.length,mixed7Charge ss true k)+3*(∑ k∈range bStages.length,W k)+
        (∑ k∈range (ruleTail hi).length,ruleCharge ss rule (bStages.length+k)) := by
      have hlen : K=bStages.length+(ruleTail hi).length := by simp [K,ss,ruleSchedule]
      rw [hlen,sum_range_add]
      have he' : (∑ k∈range bStages.length,V k)=∑ k∈range bStages.length,(mixed7Charge ss true k+3*W k) := by
        apply sum_congr rfl
        intro k hk; simp [V,mem_range.mp hk]
      have he'' : (∑ k∈range (ruleTail hi).length,V (bStages.length+k))=
          ∑ k∈range (ruleTail hi).length,ruleCharge ss rule (bStages.length+k) := by
        apply sum_congr rfl
        intro k hk; simp [V]
      rw [he',he'',sum_add_distrib,←mul_sum]
    have hnonneg (k : ℕ) : 0≤mixed7Charge ss true k := by
      unfold mixed7Charge
      apply bexp_nonneg
      · intro x hx
        obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hx
        exact ⟨by positivity,by
          by_cases hh : i<K
          · rw [←hpa i hh]; exact (ha i).2
          · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (show ss.length ≤ i by omega)]
            norm_num⟩
      · intro c b j
        unfold mixed7Cost pos
        positivity
    have hpre : (∑ k∈range bStages.length,mixed7Charge ss true k)≤∑ k∈range K,mixed7Charge ss true k :=
      sum_le_sum_of_subset_of_nonneg (range_mono hP) (fun k _ _=>hnonneg k)
    have htail := ruleSchedule_prefix_tail hi (le_max_left _ _) rule
    have hU := mixed7_full_numerical hi (le_max_left _ _)
    change (∑ k∈range K,mixed7Charge ss true k)<_ at hU
    change (∑ k∈range (ruleTail hi).length,ruleCharge ss rule (bStages.length+k))<_ at htail
    rw [hVs] at hle
    norm_num at hWsum
    linarith

end NDCSGeneral
