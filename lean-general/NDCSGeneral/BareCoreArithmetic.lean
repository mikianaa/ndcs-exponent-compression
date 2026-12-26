/- Bound the number of stages supporting a bare class after core restriction. -/
import NDCSGeneral.ShiftedCore
import NDCSGeneral.SingleCoreArithmetic

namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid

theorem bare_stage_modulus (q : ℕ → ℕ) (K k n : ℕ) (hn : 1<n) (hsq : Squarefree n)
    (hprime : ∀ i<K,(q i).Prime) (hinj : Set.InjOn q (Set.Iio K))
    (hall : ∀ p∈n.primeFactors, ∃ i<K,q i=p)
    (hlast : lastIndex q K n=k+1) (hK : k+1<K) (hc : q 0∣n)
    (hd : q (k+1)∣n) (hkey : ordinaryKey q k n=∅) :
    n=q 0*q (k+1) := by
  have hp0 := hprime 0 (by omega)
  have hpk := hprime (k+1) hK
  have hne : q 0≠q (k+1) := by
    intro h
    have := hinj (show 0<K by omega) hK h
    omega
  have he : n.primeFactors={q 0,q (k+1)} := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,rfl⟩ := hall p hp
      have hd' := (Nat.mem_primeFactors.mp hp).2.1
      have hi' := le_lastIndex q K n i hi hd'
      rw [hlast] at hi'
      by_cases h0 : i=0
      · simp [h0]
      by_cases h1 : i=k+1
      · simp [h1]
      have hiK : i-1<k := by omega
      have hmem : i-1∈ordinaryKey q k n := mem_filter.mpr ⟨mem_range.mpr hiK,by simpa [show i-1+1=i by omega] using hd'⟩
      simp [hkey] at hmem
    · intro hp
      rcases mem_insert.mp hp with h|h
      · subst p; exact Nat.mem_primeFactors.mpr ⟨hp0,hc,by omega⟩
      · rw [mem_singleton] at h
        subst p; exact Nat.mem_primeFactors.mpr ⟨hpk,hd,by omega⟩
  have h := Nat.prod_primeFactors_of_squarefree hsq
  rw [he,prod_insert (by simp [hne]),prod_singleton] at h
  exact h.symm

theorem bare_core_arithmetic_noncover {ι : Type*}
    (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (r c m P : ℕ) (hr : 2≤r) (hrc : r≤c)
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
    (hP : P≤ss.length)
    (hbareDist : ∀ l∈I, ∀ e∈I, ∀ i<ss.length, ∀ j<ss.length, i≠j →
      n l=c*q (i+1) → n e=c*q (j+1) →
      ¬ b l ≡ b e [ZMOD c])
    (hnum : ∀ T : Finset ℕ, T.card≤r → (∀ k∈T,k<P) →
      (∑ k ∈ range ss.length,
        rowsExactOn (shiftedCoreRows r (m+1) (if k<P ∧ k∉T then m else 0))
          (ss.getD k (0,2)).1 (ss.getD k (0,2)).2
          (range (ss.length+1)) (lawAfter (ss.take k) delta0)/(r:ℝ))<1) :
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
  let T := (range P).filter (fun k => (G k true ∅).Nonempty)
  have hinfo (k : ℕ) (hk : k∈T) : k<P ∧ (G k true ∅).Nonempty := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hk
    exact ⟨mem_range.mp h1,h2⟩
  have hbare_mod (k : ℕ) (hk : k<ss.length) (l : ι) (hl : l∈G k true ∅) :
      n l=c*q (k+1) := by
    obtain ⟨hlJ,hlk,hlc,hlkey⟩ := hginfo k true ∅ hl
    have hlI := (mem_filter.mp hlJ).1
    have hld : q (last l)∣n l := of_decide_eq_true (hlast l hlJ).2.2
    rw [hlk] at hld
    have hc : q 0∣n l := by simpa [need,wordNeed] using hlc
    rw [← hq0]
    exact bare_stage_modulus q K k (n l) (hgt l hlI) (hsq l hlI) hprime hinj (hall l hlI) hlk
      (by dsimp [K]; omega) hc hld hlkey
  have hchoose (k : T) : ∃ z : Fin r, ∃ l∈G k.val true ∅,
      residue c (Nat.pos_of_ne_zero (NeZero.ne c)) (b l)=allowed z := by
    obtain ⟨l,hl⟩ := (hinfo k.val k.property).2
    have hJ := (hginfo k.val true ∅ hl).1
    have hnc : c∣n l := by rw [hbare_mod k.val (by have := (hinfo k.val k.property).1; omega) l hl]; exact dvd_mul_right _ _
    obtain ⟨z,hz⟩ := (mem_filter.mp hJ).2.resolve_left (not_not.mpr hnc)
    exact ⟨z,l,hl,hz.symm⟩
  choose f l hfmem hf using hchoose
  have hfInj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hne' : i.val≠j.val := fun h => hne (Subtype.ext h)
    have hiP := (hinfo i.val i.property).1
    have hjP := (hinfo j.val j.property).1
    have hiJ := (mem_filter.mp (hginfo i.val true ∅ (hfmem i)).1).1
    have hjJ := (mem_filter.mp (hginfo j.val true ∅ (hfmem j)).1).1
    have he : residue c (Nat.pos_of_ne_zero (NeZero.ne c)) (b (l i)) =
        residue c (Nat.pos_of_ne_zero (NeZero.ne c)) (b (l j)) := by rw [hf i,hf j,hij]
    have hmod : b (l i) ≡ b (l j) [ZMOD c] := by
      have h1 := residue_modEq c (Nat.pos_of_ne_zero (NeZero.ne c)) (b (l i))
      have h2 := residue_modEq c (Nat.pos_of_ne_zero (NeZero.ne c)) (b (l j))
      rw [he] at h1
      exact h1.symm.trans h2
    exact hbareDist (l i) hiJ (l j) hjJ i.val (by omega) j.val (by omega) hne'
      (hbare_mod i.val (by omega) _ (hfmem i)) (hbare_mod j.val (by omega) _ (hfmem j)) hmod
  have hT : T.card≤r := by
    have h := Fintype.card_le_of_injective f hfInj
    simpa using h
  let w := fun k => if k<P ∧ k∉T then m else 0
  refine shifted_core_distortion_contradiction r (m+1) w hr C δ ss hδ hcard ha0 hparam' hden ?_ S A N
    ?_ ?_ ?_ (hnum T hT (fun k hk => (hinfo k hk).1)) ?_
  · intro x
    exact patternHit_zero J last need digit (fun l hl => (hlast l hl).1) x
  · intro k l hl i hi
    exact patternDigits_card need digit l i hi
  · intro k x
    exact patternHit_count J last need digit (k+1) x
  · intro k hk v hv
    apply shifted_core_count_envelope (S k) need k m (w k)
    · dsimp [w]; split_ifs <;> omega
    · intro U hU; exact hgcount k false U
    · intro U hU; exact hgcount k true U
    · dsimp [w]
      split_ifs with h
      · have hem : ¬ (G k true ∅).Nonempty := by
          intro hne
          exact h.2 (mem_filter.mpr ⟨mem_range.mpr h.1,hne⟩)
        change (G k true ∅).card≤m-m
        simp [Finset.not_nonempty_iff_eq_empty.mp hem]
      · simpa using hgcount k true ∅
    · exact hv
  · intro x
    exact pattern_cover_unc J last need digit K (fun l hl => (hlast l hl).2.2)
      (fun l hl => (hlast l hl).2.1)
      (surviving_words_coverR I n b hcov hgt hsq q K (by simp [K]) hq0
        (fun i => by have := hqall i; omega) hprime hinj allowed haInj) x

end NDCSGeneral
