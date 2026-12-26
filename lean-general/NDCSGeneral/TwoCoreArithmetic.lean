/- Two-core arithmetic noncoverage from exact numerical certificate and
   source support multiplicities. No distortion hypothesis is given. -/
import NDCSGeneral.TwoCoreKeys
import NDCSGeneral.TwoCoreCharge

namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid

theorem surviving2_ne_core1 {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    {r₁ r₂ c₁ c₂ : ℕ} [NeZero r₁] [NeZero r₂] [NeZero c₁] [NeZero c₂]
    (a₁ : Fin r₁ → Fin c₁) (a₂ : Fin r₂ → Fin c₂)
    (havoid : ∀ l∈I, n l=c₁ → residue c₁ (Nat.pos_of_ne_zero (NeZero.ne c₁)) (b l)∉Set.range a₁)
    (l : ι) (hl : l∈surviving2 I n b a₁ a₂) : n l≠c₁ := by
  intro h
  obtain ⟨hlI,hgood,_⟩ := mem_filter.mp hl
  exact havoid l hlI h (hgood.resolve_left (by simp [h]))

theorem surviving2_ne_core2 {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    {r₁ r₂ c₁ c₂ : ℕ} [NeZero r₁] [NeZero r₂] [NeZero c₁] [NeZero c₂]
    (a₁ : Fin r₁ → Fin c₁) (a₂ : Fin r₂ → Fin c₂)
    (havoid : ∀ l∈I, n l=c₂ → residue c₂ (Nat.pos_of_ne_zero (NeZero.ne c₂)) (b l)∉Set.range a₂)
    (l : ι) (hl : l∈surviving2 I n b a₁ a₂) : n l≠c₂ := by
  intro h
  obtain ⟨hlI,_,hgood⟩ := mem_filter.mp hl
  exact havoid l hlI h (hgood.resolve_left (by simp [h]))

theorem two_core_arithmetic_noncover {ι : Type*}
    (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (r₁ r₂ c₁ c₂ w₁ w₂ w₃ N : ℕ) (hr₁ : 2≤r₁) (hr₂ : 2≤r₂)
    (hrc₁ : r₁≤c₁) (hrc₂ : r₂≤c₂) (hc : c₁≠c₂)
    (q : ℕ → ℕ) (δ : ℕ → ℝ) (ss : List Stage)
    (hq0 : q 0=c₁) (hq1 : q 1=c₂) (hqall : ∀ i, 2≤q i)
    (hδ : ∀ k, 0≤δ k ∧ δ k≤1/2) (hδ0 : δ 0=0) (hδ1 : δ 1=0)
    (hprime : ∀ i<ss.length+2, (q i).Prime)
    (hinj : Set.InjOn q (Set.Iio (ss.length+2)))
    (hparam : ∀ k<ss.length, (q (k+2):ℝ)*δ (k+2)=(ss.getD k (0,2)).1/2 ∧
      1/((q (k+2):ℝ)*(1-δ (k+2)))=2/(ss.getD k (0,2)).2)
    (hden : ∀ s∈ss, 2≤s.2)
    (hgt : ∀ l∈I, 1<n l) (hsq : ∀ l∈I, Squarefree (n l))
    (hall : ∀ l∈I, ∀ p∈(n l).primeFactors, ∃ i<ss.length+2, q i=p)
    (hsing₁ : (I.filter (fun l => n l=c₁)).card≤c₁-r₁)
    (hsing₂ : (I.filter (fun l => n l=c₂)).card≤c₂-r₂)
    (hpair : (I.filter (fun l => n l=c₁*c₂)).card≤N)
    (hcount : ∀ z, (I.filter (fun l => n l=z)).card ≤
      typeWeight w₁ w₂ w₃ (decide (c₁∣z),decide (c₂∣z)))
    (hnum : (N:ℝ)/((r₁:ℝ)*r₂)+exactRun (twoCoreRows r₁ r₂ w₁ w₂ w₃)
      (ss.length+1) ss delta0/((r₁:ℝ)*r₂)<1) :
    ¬ CoversFam I n b := by
  classical
  intro hcov
  haveI : NeZero r₁ := ⟨by omega⟩
  haveI : NeZero r₂ := ⟨by omega⟩
  haveI : NeZero c₁ := ⟨by omega⟩
  haveI : NeZero c₂ := ⟨by omega⟩
  obtain ⟨a₁,ha₁,havoid₁⟩ := choose_core_digitsR I n b r₁ c₁ hrc₁ hsing₁
  obtain ⟨a₂,ha₂,havoid₂⟩ := choose_core_digitsR I n b r₂ c₂ hrc₂ hsing₂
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
      have h := (card_le_card hsub).trans (hcount (n l))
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
      simp [need,wordNeed,hq0,hh]
    have hsub : atStage J last 1 ⊆ I.filter (fun l => n l=c₁*c₂) := by
      intro l hl
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hl).1).1,hcore l hl⟩
    exact core_pair_charge J last need digit δ r₁ r₂ N hcard0 hcard1 hδ0 hδ1
      (fun l hl => (hlast l hl).1) hneed ((card_le_card hsub).trans hpair)
  refine two_core_distortion_contradiction r₁ r₂ w₁ w₂ w₃ hr₁ hr₂ C δ ss hδ hcard ha0 ha1 hparam'
    hden _ hcharge S A W ?_ ?_ ?_ hnum ?_
  · intro k l hl i hi
    exact patternDigits_card need digit l i hi
  · intro k x
    exact patternHit_count J last need digit (k+2) x
  · intro k hk v hv
    exact two_core_count_envelope (S k) need k w₁ w₂ w₃ v hv (fun mask T _ => hgcount k mask T)
  · intro x
    exact pattern_cover_unc J last need digit K (fun l hl => (hlast l hl).2.2)
      (fun l hl => (hlast l hl).2.1)
      (surviving_words_cover2 I n b hcov hgt hsq q K (by simp [K]) hq0 hq1
        (fun i => by have := hqall i; omega) hprime hinj a₁ a₂ ha₁ ha₂) x

end NDCSGeneral
