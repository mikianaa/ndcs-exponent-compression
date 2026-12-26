/- CRT instantiation of the three-rule comparison, for four disjoint
   lists with individually distinct moduli and short-intersecting extras. -/
import NDCSGeneral.RuleDistortion
import NDCSGeneral.RulePrimeSchedule
import NDCSGeneral.GeneralCoreWords
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid BinaryRuleCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 300000
attribute [local irreducible] bStages ruleSchedule

theorem primeIndices_subset (q : ℕ → ℕ) (K n : ℕ) : primeIndices q K n ⊆ range K :=
  filter_subset _ _

theorem primeIndices_card (q : ℕ → ℕ) (K n : ℕ) (hn : n≠0)
    (hq : ∀ i<K,(q i).Prime) (hall : ∀ p∈n.primeFactors, ∃ i<K,q i=p)
    (hinj : Set.InjOn q (Set.Iio K)) :
    (primeIndices q K n).card=n.primeFactors.card := by
  rw [← primeIndices_support q K n hn hq hall,card_image_of_injOn]
  intro i hi j hj he
  exact hinj (by have := (mem_filter.mp hi).1; simpa using this)
    (by have := (mem_filter.mp hj).1; simpa using this) he

theorem primeIndices_last (q : ℕ → ℕ) (K n : ℕ) (hgt : 1<n)
    (hall : ∀ p∈n.primeFactors, ∃ i<K,q i=p) :
    lastIndex q K n<K ∧ q (lastIndex q K n)∣n := by
  have hn : n.primeFactors.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    have := Nat.primeFactors_eq_empty.mp h
    omega
  obtain ⟨p,hp⟩ := hn
  obtain ⟨i,hi,he⟩ := hall p hp
  have hm : i∈primeIndices q K n := mem_filter.mpr ⟨mem_range.mpr hi,he ▸ (Nat.mem_primeFactors.mp hp).2.1⟩
  obtain ⟨hk,hd⟩ := mem_filter.mp (lastIndex_mem q K n ⟨i,hm⟩)
  exact ⟨mem_range.mp hk,hd⟩

theorem primeIndices_stage_key {ι : Type*} (q : ℕ → ℕ) (K : ℕ) (n : ι → ℕ) (l : ι)
    (k : ℕ) (hk : k<K) (hl : lastIndex q K (n l)=k) (hd : q k∣n l) :
    primeIndices q K (n l)=insert k (previousKey (wordNeed q n) k l) := by
  ext i
  simp only [primeIndices,previousKey,wordNeed,mem_filter,mem_range,decide_eq_true_eq,mem_insert]
  constructor
  · rintro ⟨hi,hi'⟩
    have hh := le_lastIndex q K (n l) i hi hi'
    rw [hl] at hh
    by_cases he : i=k
    · exact Or.inl he
    · exact Or.inr ⟨by omega,hi'⟩
  · rintro (rfl|⟨h,hd'⟩)
    · exact ⟨hk,hd⟩
    · exact ⟨h.trans hk,hd'⟩

theorem short_indices_transfer {ι : Type*} (q : ℕ → ℕ) (K : ℕ)
    (I : Finset ι) (n : ι → ℕ) (hgt : ∀ l∈I,1<n l)
    (hq : ∀ i<K,(q i).Prime) (hall : ∀ l∈I,∀ p∈(n l).primeFactors,∃ i<K,q i=p)
    (hinj : Set.InjOn q (Set.Iio K))
    (hs : ShortIntersecting (I.image fun l=>(n l).primeFactors)) :
    ShortIntersecting (I.image fun l=>primeIndices q K (n l)) := by
  intro S hS T hT hS3
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hS
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hT
  have hc : (primeIndices q K (n l)).card=(n l).primeFactors.card :=
    primeIndices_card q K _ (by have := hgt l hl; omega) hq (hall l hl) hinj
  have hS' : (n l).primeFactors∈I.image (fun l=>(n l).primeFactors) := mem_image.mpr ⟨l,hl,rfl⟩
  have hT' : (n m).primeFactors∈I.image (fun l=>(n l).primeFactors) := mem_image.mpr ⟨m,hm,rfl⟩
  obtain ⟨p,hp⟩ := hs _ hS' _ hT' (hc ▸ hS3)
  obtain ⟨ipl,hpl⟩ := hall l hl p (mem_inter.mp hp).1
  obtain ⟨ipm,hpm⟩ := hall m hm p (mem_inter.mp hp).2
  have he : ipl=ipm := hinj hpl.1 hpm.1 (hpl.2.trans hpm.2.symm)
  refine ⟨ipl,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hpl.1,?_⟩,mem_filter.mpr ⟨mem_range.mpr hpl.1,?_⟩⟩⟩
  · rw [hpl.2]; exact (Nat.mem_primeFactors.mp (mem_inter.mp hp).1).2.1
  · rw [hpl.2]; exact (Nat.mem_primeFactors.mp (mem_inter.mp hp).2).2.1

theorem classify_index_supports {ι : Type*} (q : ℕ → ℕ) (K : ℕ)
    (I : Finset ι) (n : ι → ℕ) (hgt : ∀ l∈I,1<n l)
    (hq : ∀ i<K,(q i).Prime) (hall : ∀ l∈I,∀ p∈(n l).primeFactors,∃ i<K,q i=p)
    (hinj : Set.InjOn q (Set.Iio K))
    (hs : ShortIntersecting (I.image fun l=>(n l).primeFactors))
    (h2 : ∀ l∈I,2≤(n l).primeFactors.card) :
    ∃ r : Rule ℕ,r.Distinct ∧ ∀ l∈I,r.Permits (primeIndices q K (n l)) := by
  obtain ⟨r,hr,hperm⟩ := classify_short (I.image fun l=>primeIndices q K (n l))
    (short_indices_transfer q K I n hgt hq hall hinj hs) (by
      intro S hS
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hS
      rw [primeIndices_card q K _ (by have := hgt l hl; omega) hq (hall l hl) hinj]
      exact h2 l hl)
  exact ⟨r,hr,fun l hl=>hperm _ (mem_image.mpr ⟨l,hl,rfl⟩)⟩

theorem sum_tag_split {ι : Type*} (I : Finset ι) (tag : ι → ℕ) (f : ι → ℝ)
    (h : ∀ l∈I,tag l≤3) :
    (∑ l∈I,f l)=(∑ l∈I.filter (fun l=>tag l=0),f l)+
      (∑ l∈I.filter (fun l=>tag l=1),f l)+(∑ l∈I.filter (fun l=>tag l=2),f l)+
      (∑ l∈I.filter (fun l=>tag l=3),f l) := by
  classical
  simp only [sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro l hl
  have ht := h l hl
  rcases (show tag l=0 ∨ tag l=1 ∨ tag l=2 ∨ tag l=3 by omega) with ht|ht|ht|ht <;> simp [ht]

theorem rule_arithmetic_noncover {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (tag : ι → ℕ) (htag : ∀ l∈I,tag l≤3)
    (hgt : ∀ l∈I,1<n l) (hsq : ∀ l∈I,Squarefree (n l))
    (hcop : ∀ l∈I,¬2∣n l ∧ ¬3∣n l)
    (hinj : ∀ c, Set.InjOn n (I.filter fun l=>tag l=c))
    (hH : ∀ c,1≤c → c≤3 → ShortIntersecting
      ((I.filter fun l=>tag l=c).image fun l=>(n l).primeFactors))
    (h2 : ∀ l∈I,tag l≠0 → 2≤(n l).primeFactors.card)
    (hnum : ∀ hi,33554432≤hi → ∀ r : Rule ℕ,r.Distinct →
      (∑ k∈range (ruleSchedule hi).length,ruleCharge (ruleSchedule hi) r k)<1) :
    ¬ CoversFam I n b := by
  classical
  intro hcov
  let hi := max 33554432 (I.sup n)
  let ss := ruleSchedule hi
  let K := ss.length
  let q := rulePrime ss
  let δ := ruleDelta ss
  have hqall : ∀ i,2≤q i := rulePrime_ge_two hi
  have hq : ∀ i<K,(q i).Prime := ruleSchedule_prime hi
  have hqi : Set.InjOn q (Set.Iio K) := ruleSchedule_inj hi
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
      ((Nat.le_of_dvd (by have := hgt l hl; omega) hd).trans ((le_sup (f:=n) hl).trans (le_max_right _ _)))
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
  have hrule (c : ℕ) (hc1 : 1≤c) (hc3 : c≤3) :
      ∃ r : Rule ℕ,r.Distinct ∧ ∀ l∈I.filter (fun l=>tag l=c),r.Permits (primeIndices q K (n l)) := by
    apply classify_index_supports q K _ n
      (fun l hl=>hgt l (mem_filter.mp hl).1) hq (fun l hl=>hall l (mem_filter.mp hl).1) hqi (hH c hc1 hc3)
    intro l hl
    exact h2 l (mem_filter.mp hl).1 (by have := (mem_filter.mp hl).2; omega)
  obtain ⟨r1,hr1,hp1⟩ := hrule 1 (by decide) (by decide)
  obtain ⟨r2,hr2,hp2⟩ := hrule 2 (by decide) (by decide)
  obtain ⟨r3,hr3,hp3⟩ := hrule 3 (by decide) (by decide)
  have hperm (c : ℕ) (R : Rule ℕ)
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
  refine three_rule_distortion C δ ss (ruleDelta_range hi) hcard hparam S
    (fun k=>G k 0) (fun k=>G k 1) (fun k=>G k 2) (fun k=>G k 3) need (patternDigits need digit)
    (fun _ l _ i h=>patternDigits_card need digit l i h)
    (patternHit_count I last need digit)
    (fun k v=>sum_tag_split (S k) tag _ (fun l hl=>htag l (mem_filter.mp hl).1))
    (fun k hk=>hGkey k 0 hk) (fun k hk=>hGkey k 1 hk)
    (fun k hk=>hGkey k 2 hk) (fun k hk=>hGkey k 3 hk)
    r1 r2 r3 hr1 hr2 hr3 (hperm 1 r1 hp1) (hperm 2 r2 hp2) (hperm 3 r3 hp3)
    ⟨hnum hi (le_max_left _ _) r1 hr1,hnum hi (le_max_left _ _) r2 hr2,hnum hi (le_max_left _ _) r3 hr3⟩ ?_
  apply pattern_cover_unc I last need digit K (fun l hl=>(hlast l hl).2) (fun l hl=>(hlast l hl).1)
  intro x
  obtain ⟨l,hl,hm⟩ := surviving_words_coverR I n b hcov hgt hsq q K hK rfl
    (fun i=>by have := hqall i; omega) hq hqi allowed (fun _ _ h=>h) x
  exact ⟨l,(mem_filter.mp hl).1,hm⟩

end NDCSGeneral
