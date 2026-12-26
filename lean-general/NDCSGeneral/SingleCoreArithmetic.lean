/- Generic arithmetic application of the one-core criterion. The numerical
   certificate is supplied separately; all support and CRT plumbing is reusable. -/
import NDCSGeneral.GeneralCoreWords
import NDCSGeneral.SingleCoreDistortion

namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid

theorem choose_core_digitsR {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (r c : ℕ) [NeZero r] [NeZero c] (hrc : r≤c)
    (h : (I.filter (fun l => n l=c)).card≤c-r) :
    ∃ allowed : Fin r → Fin c, Function.Injective allowed ∧
      ∀ l∈I, n l=c → residue c (Nat.pos_of_ne_zero (NeZero.ne c)) (b l) ∉ Set.range allowed := by
  classical
  let R := (I.filter (fun l => n l=c)).image (fun l => residue c (Nat.pos_of_ne_zero (NeZero.ne c)) (b l))
  have hR : R.card≤c-r := card_image_le.trans h
  have hc : r≤Rᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq hc
  let e : T ≃ Fin r := T.equivFinOfCardEq hcard
  let allowed : Fin r → Fin c := fun j => (e.symm j).val
  refine ⟨allowed,?_ ,?_⟩
  · intro i j he
    exact e.symm.injective (Subtype.ext he)
  · intro l hl hnl hg
    obtain ⟨j,hj⟩ := hg
    have hr : residue c (Nat.pos_of_ne_zero (NeZero.ne c)) (b l)∈R :=
      mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,hnl⟩,rfl⟩
    have ht : allowed j ∈ Rᶜ := hT (e.symm j).property
    exact (mem_compl.mp ht) (hj ▸ hr)

theorem surviving_ne_core {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    {r c : ℕ} [NeZero r] [NeZero c] (allowed : Fin r → Fin c)
    (havoid : ∀ l∈I, n l=c → residue c (Nat.pos_of_ne_zero (NeZero.ne c)) (b l)∉Set.range allowed)
    (l : ι) (hl : l∈survivingR I n b allowed) : n l≠c := by
  intro h
  obtain ⟨hlI,hgood⟩ := mem_filter.mp hl
  exact havoid l hlI h (hgood.resolve_left (by simp [h]))

theorem single_core_arithmetic_noncover {ι : Type*}
    (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (r c m : ℕ) (hr : 2≤r) (hrc : r≤c)
    (q : ℕ → ℕ) (δ : ℕ → ℝ) (ss : List Stage)
    (hq0 : q 0=c) (hqall : ∀ i, 2≤q i) (hδ : ∀ k, 0≤δ k ∧ δ k≤1/2) (hδ0 : δ 0=0)
    (hprime : ∀ i<ss.length+1, (q i).Prime)
    (hinj : Set.InjOn q (Set.Iio (ss.length+1)))
    (hparam : ∀ k<ss.length, (q (k+1):ℝ)*δ (k+1)=(ss.getD k (0,2)).1/2 ∧
      1/((q (k+1):ℝ)*(1-δ (k+1)))=2/(ss.getD k (0,2)).2)
    (hden : ∀ s∈ss, 2≤s.2)
    (hgt : ∀ l∈I, 1<n l) (hsq : ∀ l∈I, Squarefree (n l))
    (hall : ∀ l∈I, ∀ p∈(n l).primeFactors, ∃ i<ss.length+1, q i=p)
    (hsing : (I.filter (fun l => n l=c)).card≤c-r)
    (hcount : ∀ z, (I.filter (fun l => n l=z)).card ≤ if c∣z then m else 1)
    (hnum : exactRun (singleCoreRows r (m+1)) (ss.length+1) ss delta0/(r:ℝ)<1) :
    ¬ CoversFam I n b := by
  classical
  intro hcov
  haveI : NeZero r := ⟨by omega⟩
  haveI : NeZero c := ⟨by omega⟩
  obtain ⟨allowed,haInj,havoid⟩ := choose_core_digitsR I n b r c hrc hsing
  let K := ss.length+1
  let J := survivingR I n b allowed
  let last := fun l => lastIndex q K (n l)
  let need := wordNeed q n
  let digit := wordDigitR q (fun i => by have := hqall i; omega) b allowed
  have hlast (l : ι) (hl : l∈J) :
      1≤last l ∧ last l<K ∧ need l (last l)=true := by
    have hI := (mem_filter.mp hl).1
    obtain ⟨h1,h2,h3⟩ := lastIndex_ordinaryR q K (n l) c hq0 (hgt l hI) (hsq l hI)
      (surviving_ne_core I n b allowed havoid l hl) (hall l hI)
    exact ⟨h1,h2,decide_eq_true h3⟩
  haveI hnon (i : ℕ) : Nonempty (alphabetR r q i) := by
    unfold alphabetR
    split_ifs
    · exact Fin.pos_iff_nonempty.mp (by omega)
    · exact Fin.pos_iff_nonempty.mp (by have := hqall i; omega)
  have hcard (i : ℕ) : 2≤Fintype.card (alphabetR r q i) := by
    change 2≤Fintype.card (Fin (if i=0 then r else q i))
    rw [Fintype.card_fin]
    split_ifs
    · exact hr
    · exact hqall i
  have ha0 : atomBound (Y:=alphabetR r q) δ 0=1/(r:ℝ) := by
    unfold atomBound
    change 1/((Fintype.card (Fin r):ℝ)*(1-δ 0))=1/(r:ℝ)
    simp [hδ0]
  have hparam' : ∀ k<ss.length, (Fintype.card (alphabetR r q (k+1)):ℝ)*δ (k+1) =
      (ss.getD k (0,2)).1/2 ∧ atomBound (Y:=alphabetR r q) δ (k+1)=2/(ss.getD k (0,2)).2 := by
    intro k hk
    unfold atomBound
    change (Fintype.card (Fin (if k+1=0 then r else q (k+1))):ℝ)*δ (k+1)=_ ∧
      1/((Fintype.card (Fin (if k+1=0 then r else q (k+1))):ℝ)*(1-δ (k+1)))=_
    simp only [Nat.succ_ne_zero,if_false,Fintype.card_fin]
    exact hparam k hk
  let C := patternHit J last need digit
  let S := fun k => atStage J last (k+1)
  let A := fun (_k : ℕ) => patternDigits need digit
  let N := fun (_k : ℕ) => need
  let G := fun k core T => (S k).filter (fun l => need l 0=core ∧ ordinarySupport need k l=T)
  have hginfo (k : ℕ) (core : Bool) (T : Finset ℕ) {l : ι} (hl : l∈G k core T) :
      l∈J ∧ last l=k+1 ∧ need l 0=core ∧ ordinaryKey q k (n l)=T := by
    obtain ⟨hst,hc,hs⟩ := mem_filter.mp hl
    obtain ⟨hJ,hk⟩ := mem_filter.mp hst
    exact ⟨hJ,hk,hc,(word_ordinarySupport_eq q n k l).symm.trans hs⟩
  have hgEq (k : ℕ) (core : Bool) (T : Finset ℕ) {l e : ι}
      (hl : l∈G k core T) (he : e∈G k core T) : n l=n e := by
    obtain ⟨hlJ,hlk,hlc,hlkey⟩ := hginfo k core T hl
    obtain ⟨heJ,hek,hec,hekey⟩ := hginfo k core T he
    have hld : q (last l)∣n l := of_decide_eq_true (hlast l hlJ).2.2
    have hed : q (last e)∣n e := of_decide_eq_true (hlast e heJ).2.2
    rw [hlk] at hld
    rw [hek] at hed
    have hlI := (mem_filter.mp hlJ).1
    have heI := (mem_filter.mp heJ).1
    refine stage_key_modulus_eq q K k (n l) (n e) (by have := hgt l hlI; omega)
      (by have := hgt e heI; omega) (hsq l hlI) (hsq e heI) hprime (hall l hlI) (hall e heI)
      hlk hek hld hed ?_ (hlkey.trans hekey.symm)
    have h := hlc.trans hec.symm
    exact decide_eq_decide.mp h
  have hgcount (k : ℕ) (core : Bool) (T : Finset ℕ) :
      (G k core T).card ≤ (if core then m else 1) := by
    by_cases hg : (G k core T).Nonempty
    · obtain ⟨l,hl⟩ := hg
      have hsub : G k core T ⊆ I.filter (fun e => n e=n l) := by
        intro e he
        exact mem_filter.mpr ⟨(mem_filter.mp (hginfo k core T he).1).1,hgEq k core T he hl⟩
      have h := (card_le_card hsub).trans (hcount (n l))
      have hc := (hginfo k core T hl).2.2.1
      cases core
      · have hn : ¬c∣n l := by simpa [need,wordNeed,hq0] using hc
        simpa [hn] using h
      · have hn : c∣n l := by simpa [need,wordNeed,hq0] using hc
        simpa [hn] using h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hg,card_empty]
      exact Nat.zero_le _
  refine single_core_distortion_contradiction r (m+1) hr C δ ss hδ hcard ha0 hparam' hden ?_ S A N
    ?_ ?_ ?_ hnum ?_
  · intro x
    exact patternHit_zero J last need digit (fun l hl => (hlast l hl).1) x
  · intro k l hl i hi
    exact patternDigits_card need digit l i hi
  · intro k x
    exact patternHit_count J last need digit (k+1) x
  · intro k hk v hv
    apply single_core_count_envelope (S k) need k m
    · intro T hT
      exact hgcount k false T
    · intro T hT
      exact hgcount k true T
    · exact hv
  · intro x
    exact pattern_cover_unc J last need digit K (fun l hl => (hlast l hl).2.2)
      (fun l hl => (hlast l hl).2.1)
      (surviving_words_coverR I n b hcov hgt hsq q K (by simp [K]) hq0
        (fun i => by have := hqall i; omega) hprime hinj allowed haInj) x

end NDCSGeneral
