import NDCSGeneral.ExtraDistortion
import NDCSGeneral.RuleArithmetic
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid BinaryRuleCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 300000
attribute [local irreducible] bStages ruleSchedule
theorem extra_arithmetic_noncover {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (tag : ι → ℕ) (htag : ∀ l∈I,tag l≤3)
    (hgt : ∀ l∈I,1<n l) (hsq : ∀ l∈I,Squarefree (n l))
    (hcop : ∀ l∈I,¬2∣n l ∧ ¬3∣n l)
    (hinj : ∀ c, Set.InjOn n (I.filter fun l=>tag l=c))
    (p : ℕ) (hp : p.Prime) (hp11 : 11≤p) (other : ℕ)
    (hH : ShortIntersecting ((I.filter fun l=>tag l=other).image fun l=>(n l).primeFactors))
    (h2 : ∀ l∈I,tag l=other → 2≤(n l).primeFactors.card)
    (hstar : ∀ l∈I,tag l≠0 → tag l≠other → p∣n l)
    (hnum : ∀ hi,33554432≤hi → ∀ r : Rule ℕ,r.Distinct →
      (∑ k∈range (ruleSchedule hi).length,ruleCharge (ruleSchedule hi) r k)<1)
    (hmarked : ∀ hi : ℕ, 33554432 ≤ hi → ∀ idx : ℕ, 2 ≤ idx → idx < (ruleSchedule hi).length →
      (∑ k∈range (ruleSchedule hi).length,extraCharge (ruleSchedule hi) (.marked idx) k)<1) :
    ¬ CoversFam I n b := by
  classical
  intro hcov
  let hi := max 33554432 (max p (I.sup n))
  let ss := ruleSchedule hi
  let K := ss.length
  let q := rulePrime ss
  let δ := ruleDelta ss
  have hqall : ∀ i,2≤q i := rulePrime_ge_two hi
  have hq : ∀ i<K,(q i).Prime := ruleSchedule_prime hi
  have hqi : Set.InjOn q (Set.Iio K) := ruleSchedule_inj hi
  have hsup : I.sup n≤hi := (le_max_right p (I.sup n)).trans (le_max_right 33554432 (max p (I.sup n)))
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
  obtain ⟨idx,hiK,hiq⟩ := ruleSchedule_contains hi p hp (by omega) ((le_max_left p (I.sup n)).trans (le_max_right 33554432 (max p (I.sup n))))
  have h05 : rulePrime ss 0=5 := by
    unfold ss ruleSchedule rulePrime
    rw [List.map_append,List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [List.length_map]; decide +kernel)]
    decide +kernel
  have h17 : rulePrime ss 1=7 := by
    unfold ss ruleSchedule rulePrime
    rw [List.map_append,List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [List.length_map]; decide +kernel)]
    decide +kernel
  have hi2 : 2 ≤ idx := by
    by_contra! hn
    rcases (show idx=0 ∨ idx=1 by omega) with rfl|rfl <;> change rulePrime ss _=p at hiq <;> omega
  have hrule (c : ℕ) (hc1 : 1≤c) (hc3 : c≤3) :
      ∃ r : ExtraEnvelope,r.Valid ∧ (∀ l∈I.filter (fun l=>tag l=c),r.Permits (primeIndices q K (n l))) ∧
      (∑ k∈range ss.length,extraCharge ss r k)<1 := by
    by_cases he : c=other
    · subst c
      obtain ⟨r,hr,hp'⟩ := classify_index_supports q K (I.filter fun l=>tag l=other) n
        (fun l hl=>hgt l (mem_filter.mp hl).1) hq (fun l hl=>hall l (mem_filter.mp hl).1) hqi hH
        (fun l hl=>h2 l (mem_filter.mp hl).1 (mem_filter.mp hl).2)
      exact ⟨.rule r,hr,hp',by simpa only [extraCharge_rule] using hnum hi (le_max_left _ _) r hr⟩
    · refine ⟨.marked idx,trivial,?_,hmarked hi (le_max_left _ _) idx hi2 hiK⟩
      intro l hl
      change idx∈primeIndices q K (n l)
      have hh := mem_filter.mp hl
      exact mem_filter.mpr ⟨mem_range.mpr hiK,by change rulePrime ss idx∣n l; rw [hiq]; exact hstar l hh.1 (by omega) (hh.2 ▸ he)⟩
  obtain ⟨r1,hr1,hp1,hn1⟩ := hrule 1 (by decide) (by decide)
  obtain ⟨r2,hr2,hp2,hn2⟩ := hrule 2 (by decide) (by decide)
  obtain ⟨r3,hr3,hp3,hn3⟩ := hrule 3 (by decide) (by decide)
  have hperm (c : ℕ) (R : ExtraEnvelope)
      (hp : ∀ l∈I.filter (fun l=>tag l=c),R.Permits (primeIndices q K (n l))) :
      ∀ k<K,∀ l∈G k c,R.Permits (insert k (previousKey need k l)) := by
    intro k hk l hl
    have hlI := (mem_filter.mp (hGsub k c hl)).1
    have hlk := (mem_filter.mp (mem_filter.mp hl).1).2
    have hld : q k∣n l := by have hh := of_decide_eq_true (hlast l hlI).2; simpa [need,wordNeed,last,hlk] using hh
    rw [← primeIndices_stage_key q K n l k hk hlk hld]
    exact hp l (hGsub k c hl)
  have hK : 1≤K := by
    have hh : 1≤bStages.length := by decide +kernel
    simp [K,ss,ruleSchedule]; omega
  refine three_extra_distortion C δ ss (ruleDelta_range hi) hcard hparam S
    (fun k=>G k 0) (fun k=>G k 1) (fun k=>G k 2) (fun k=>G k 3) need (patternDigits need digit)
    (fun _ l _ i h=>patternDigits_card need digit l i h)
    (patternHit_count I last need digit)
    (fun k v=>sum_tag_split (S k) tag _ (fun l hl=>htag l (mem_filter.mp hl).1))
    (fun k hk=>hGkey k 0 hk) (fun k hk=>hGkey k 1 hk)
    (fun k hk=>hGkey k 2 hk) (fun k hk=>hGkey k 3 hk)
    r1 r2 r3 hr1 hr2 hr3 (hperm 1 r1 hp1) (hperm 2 r2 hp2) (hperm 3 r3 hp3)
    ⟨hn1,hn2,hn3⟩ ?_
  apply pattern_cover_unc I last need digit K (fun l hl=>(hlast l hl).2) (fun l hl=>(hlast l hl).1)
  intro x
  obtain ⟨l,hl,hm⟩ := surviving_words_coverR I n b hcov hgt hsq q K hK rfl
    (fun i=>by have := hqall i; omega) hq hqi allowed (fun _ _ h=>h) x
  exact ⟨l,(mem_filter.mp hl).1,hm⟩


end NDCSGeneral
