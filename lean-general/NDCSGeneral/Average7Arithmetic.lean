/- Instantiate the average7 finite-word theorem on arithmetic ternary
   slices, given the explicit ordinary-prime stage schedule. -/
import NDCSGeneral.Average7Patterns
import NDCSGeneral.PrimeWordKeys

namespace NDCSGeneral
open NDCS Finset

/-- Select four unused residues from the singleton classes of one slice. -/
theorem choose_core_digits (I : Finset ℕ) (n : ℕ → ℕ) (b : ℕ → ℤ)
    (h : (I.filter (fun l => n l=7)).card ≤ 3) :
    ∃ allowed : Fin 4 → Fin 7, Function.Injective allowed ∧
      ∀ l ∈ I, n l=7 → residue 7 (by decide) (b l) ∉ Set.range allowed := by
  classical
  let R := (I.filter (fun l => n l=7)).image (fun l => residue 7 (by decide) (b l))
  have hR : R.card ≤ 3 := card_image_le.trans h
  obtain ⟨T,hT,hcard⟩ := seven_residual_four R hR
  let e : T ≃ Fin 4 := T.equivFinOfCardEq hcard
  let allowed : Fin 4 → Fin 7 := fun j => (e.symm j).val
  refine ⟨allowed,?_ ,?_⟩
  · intro i j he
    have hsub : e.symm i = e.symm j := Subtype.ext he
    exact e.symm.injective hsub
  · intro l hl hnl hg
    obtain ⟨j,hj⟩ := hg
    have hr : residue 7 (by decide) (b l) ∈ R := mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,hnl⟩,rfl⟩
    have ht : allowed j ∈ Rᶜ := hT (e.symm j).property
    exact (mem_compl.mp ht) (hj ▸ hr)

/-- A singleton modulo 7 is never a surviving pattern, because the four
    allowed digits avoid its residue. -/
theorem surviving_ne_seven (I : Finset ℕ) (n : ℕ → ℕ) (b : ℕ → ℤ)
    (allowed : Fin 4 → Fin 7)
    (havoid : ∀ l ∈ I, n l=7 → residue 7 (by decide) (b l) ∉ Set.range allowed)
    (l : ℕ) (hl : l ∈ surviving I n b allowed) :
    n l ≠ 7 := by
  intro h
  obtain ⟨hlI,hgood⟩ := mem_filter.mp hl
  exact havoid l hlI h (hgood.resolve_left (by simp [h]))

/-- Under the source assumptions, every word retained after choosing core
    digits has an ordinary last coordinate. -/
theorem surviving_last_valid (I : Finset ℕ) (n : ℕ → ℕ) (b : ℕ → ℤ)
    (allowed : Fin 4 → Fin 7) (q : ℕ → ℕ) (K : ℕ) (hq0 : q 0=7)
    (hgt : ∀ l ∈ I, 1 < n l) (hsq : ∀ l ∈ I, Squarefree (n l))
    (hall : ∀ l ∈ I, ∀ p ∈ (n l).primeFactors, ∃ i<K, q i=p)
    (havoid : ∀ l ∈ I, n l=7 → residue 7 (by decide) (b l) ∉ Set.range allowed)
    (l : ℕ) (hl : l ∈ surviving I n b allowed) :
    1 ≤ lastIndex q K (n l) ∧ lastIndex q K (n l) < K ∧
      wordNeed q n l (lastIndex q K (n l))=true := by
  have hI := (mem_filter.mp hl).1
  obtain ⟨h1,h2,h3⟩ := lastIndex_ordinary q K (n l) hq0 (hgt l hI) (hsq l hI)
    (surviving_ne_seven I n b allowed havoid l hl) (hall l hI)
  exact ⟨h1,h2,decide_eq_true h3⟩

/-- The ordinary-stage key groups of two slices, including only words
    retained after the four-digit restriction. -/
noncomputable def keyGroup (I : Finset ℕ) (n : ℕ → ℕ) (b : ℕ → ℤ)
    (allowed : Fin 4 → Fin 7) (q : ℕ → ℕ) (K k : ℕ) (core : Bool) (S : Finset ℕ) : Finset ℕ :=
  (atStage (surviving I n b allowed) (fun l => lastIndex q K (n l)) (k+1)).filter
    (fun l => wordNeed q n l 0=core ∧ ordinarySupport (wordNeed q n) k l=S)

theorem keyGroup_info {I : Finset ℕ} {n : ℕ → ℕ} {b : ℕ → ℤ}
    {allowed : Fin 4 → Fin 7} {q : ℕ → ℕ} {K k : ℕ} {core : Bool} {S : Finset ℕ}
    {l : ℕ} (hl : l ∈ keyGroup I n b allowed q K k core S) :
    l ∈ surviving I n b allowed ∧ lastIndex q K (n l)=k+1 ∧
      wordNeed q n l 0=core ∧ ordinaryKey q k (n l)=S := by
  obtain ⟨hstage,hc,hs⟩ := mem_filter.mp hl
  obtain ⟨hI,hk⟩ := mem_filter.mp hstage
  exact ⟨hI,hk,hc,(word_ordinarySupport_eq q n k l).symm.trans hs⟩

/-- Even across the two slices, indices in the same key group have the
    same arithmetic residual modulus. -/
theorem keyGroup_modulus_eq (q : ℕ → ℕ) (K k : ℕ) (n : ℕ → ℕ)
    (I J : Finset ℕ) (b b' : ℕ → ℤ) (allowed allowed' : Fin 4 → Fin 7)
    (core : Bool) (S : Finset ℕ) (hq : ∀ i<K, (q i).Prime)
    (hgt : ∀ l ∈ I ∪ J, 1 < n l) (hsq : ∀ l ∈ I ∪ J, Squarefree (n l))
    (hall : ∀ l ∈ I ∪ J, ∀ p ∈ (n l).primeFactors, ∃ i<K, q i=p)
    (hvalid : ∀ l ∈ surviving I n b allowed ∪ surviving J n b' allowed',
      q (lastIndex q K (n l)) ∣ n l)
    {l l' : ℕ}
    (hl : l ∈ keyGroup I n b allowed q K k core S)
    (hl' : l' ∈ keyGroup J n b' allowed' q K k core S) : n l=n l' := by
  obtain ⟨hlS,hlk,hlc,hlkey⟩ := keyGroup_info hl
  obtain ⟨hlS',hlk',hlc',hlkey'⟩ := keyGroup_info hl'
  have hI : l ∈ I ∪ J := mem_union_left _ (mem_filter.mp hlS).1
  have hJ : l' ∈ I ∪ J := mem_union_right _ (mem_filter.mp hlS').1
  have hd := hvalid l (mem_union_left _ hlS)
  have hd' := hvalid l' (mem_union_right _ hlS')
  rw [hlk] at hd
  rw [hlk'] at hd'
  refine stage_key_modulus_eq q K k (n l) (n l') (by have := hgt l hI; omega)
    (by have := hgt l' hJ; omega) (hsq l hI) (hsq l' hJ) hq
    (hall l hI) (hall l' hJ) hlk hlk' hd hd' ?_ (hlkey.trans hlkey'.symm)
  have he := hlc.trans hlc'.symm
  unfold wordNeed at he
  exact decide_eq_decide.mp he

/-- Arithmetic two-slice noncoverage for the average7 case with an explicit
    ordinary-prime schedule. The hypotheses are precisely the coverage,
    residual squarefreeness, centre-free single-copy property and the
    existence of a ternary source of residual modulus 7 in each slice.
    No abstract numerical bound remains assumed. -/
theorem average7_arithmetic_bounds_noncover
    (D : Finset ℕ) (b : ℕ → ℤ) (v w : ℤ)
    (bres : Bool → ℕ → ℤ)
    (qs : List ℕ) (hi : ℕ) (hhi : 48611 ≤ hi)
    (hqs : qs.Pairwise (· < ·)) (hqmem : ∀ q ∈ qs, q ∈ primesBetween 48611 hi)
    (q : ℕ → ℕ) (δ : ℕ → ℝ) (hq0 : q 0=7) (hqall : ∀ i, 2 ≤ q i)
    (hδ : ∀ k, 0 ≤ δ k ∧ δ k ≤ 1/2) (hδ0 : δ 0=0)
    (hthree : ∀ side : Bool, (residualIndices D b (if side then w else v) 7).card ≤ 3)
    (hfour : ∀ (side : Bool) m, (residualIndices D b (if side then w else v) m).card ≤ 4)
    (hsix : ∀ m, (residualIndices D b v m).card + (residualIndices D b w m).card ≤ 6) :
    let ss := Average7Prefix.stages ++ qs.map (fun q => (q,q))
    let K := ss.length+1
    let I := fun side : Bool => slice D b (if side then w else v)
    let n := fun d => red 3 (half d)
    (∀ i<K, (q i).Prime) → Set.InjOn q (Set.Iio K) →
    (∀ k < ss.length, (q (k+1):ℝ)*δ (k+1) = (ss.getD k (0,2)).1/2 ∧
      1/((q (k+1):ℝ)*(1-δ (k+1))) = 2/(ss.getD k (0,2)).2) →
    (∀ side l, l∈I side → 1<n l) →
    (∀ side l, l∈I side → Squarefree (n l)) →
    (∀ side l, l∈I side → ∀ p∈(n l).primeFactors, ∃ i<K, q i=p) →
    (∀ (side : Bool) m, ¬ 7∣m → (residualIndices D b (if side then w else v) m).card ≤ 1) →
    ¬ (∀ side, CoversFam (I side) n (bres side)) := by
  classical
  intro ss K I n hprime hinj hparam hgt hsq hall hfree hcov
  choose allowed haInj havoid using fun side => choose_core_digits (I side) n (bres side) (hthree side)
  let J := fun side => surviving (I side) n (bres side) (allowed side)
  let last := fun (_side : Bool) l => lastIndex q K (n l)
  let need := fun (_side : Bool) => wordNeed q n
  let digit := fun side => wordDigit q (fun i => by have := hqall i; omega) (bres side) (allowed side)
  have hlast (side : Bool) (l : ℕ) (hl : l ∈ J side) :=
    surviving_last_valid (I side) n (bres side) (allowed side) q K hq0
      (hgt side) (hsq side) (hall side) (havoid side) l hl
  haveI hnon (i : ℕ) : Nonempty (alphabet q i) := by
    unfold alphabet
    split_ifs
    · exact Fin.pos_iff_nonempty.mp (by decide)
    · exact Fin.pos_iff_nonempty.mp (by have := hqall i; omega)
  have hcard (i : ℕ) : 2 ≤ Fintype.card (alphabet q i) := by
    change 2 ≤ Fintype.card (Fin (if i=0 then 4 else q i))
    rw [Fintype.card_fin]
    split_ifs
    · decide
    · exact hqall i
  have ha0 : atomBound (Y:=alphabet q) δ 0=1/4 := by
    unfold atomBound
    change 1/((Fintype.card (Fin 4):ℝ)*(1-δ 0))=1/4
    rw [Fintype.card_fin,hδ0]
    norm_num
  have hparam' : ∀ k < ss.length,
      (Fintype.card (alphabet q (k+1)):ℝ)*δ (k+1) = (ss.getD k (0,2)).1/2 ∧
      atomBound (Y:=alphabet q) δ (k+1) = 2/(ss.getD k (0,2)).2 := by
    intro k hk
    unfold atomBound
    change (Fintype.card (Fin (if k+1=0 then 4 else q (k+1))):ℝ)*δ (k+1) = _ ∧
      1/((Fintype.card (Fin (if k+1=0 then 4 else q (k+1))):ℝ)*(1-δ (k+1)))=_
    simp only [Nat.succ_ne_zero,if_false,Fintype.card_fin]
    exact hparam k hk
  let G := fun side k core S => keyGroup (I side) n (bres side) (allowed side) q K k core S
  have hgSame (side side' : Bool) (k : ℕ) (core : Bool) (S : Finset ℕ)
      {l l' : ℕ} (hl : l ∈ G side k core S) (hl' : l' ∈ G side' k core S) : n l=n l' := by
    apply keyGroup_modulus_eq q K k n (I side) (I side') (bres side) (bres side') (allowed side) (allowed side')
      core S hprime _ _ _ _ hl hl'
    · intro l hl
      rcases mem_union.mp hl with h | h
      · exact hgt side l h
      · exact hgt side' l h
    · intro l hl
      rcases mem_union.mp hl with h | h
      · exact hsq side l h
      · exact hsq side' l h
    · intro l hl
      rcases mem_union.mp hl with h | h
      · exact hall side l h
      · exact hall side' l h
    · intro l hl
      rcases mem_union.mp hl with h | h
      · exact of_decide_eq_true (hlast side l h).2.2
      · exact of_decide_eq_true (hlast side' l h).2.2
  have hgSub (side side' : Bool) (k : ℕ) (core : Bool) (S : Finset ℕ)
      {l : ℕ} (hl : l ∈ G side' k core S) :
      G side k core S ⊆ residualIndices D b (if side then w else v) (n l) := by
    intro e he
    have heS := (keyGroup_info he).1
    have heI := (mem_filter.mp heS).1
    exact mem_filter.mpr ⟨heI,hgSame side side' k core S he hl⟩
  have hbCount (side : Bool) (k : ℕ) (S : Finset ℕ) : (G side k false S).card ≤ 1 := by
    by_cases h : (G side k false S).Nonempty
    · obtain ⟨l,hl⟩ := h
      have hcore := (keyGroup_info hl).2.2.1
      have hn7 : ¬ 7 ∣ n l := by simpa [wordNeed,hq0] using hcore
      exact (card_le_card (hgSub side side k false S hl)).trans (hfree side (n l) hn7)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp
  have hcCount (side : Bool) (k : ℕ) (S : Finset ℕ) : (G side k true S).card ≤ 4 := by
    by_cases h : (G side k true S).Nonempty
    · obtain ⟨l,hl⟩ := h
      exact (card_le_card (hgSub side side k true S hl)).trans (hfour side (n l))
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp
  have hpCount (k : ℕ) (S : Finset ℕ) : (G false k true S).card+(G true k true S).card ≤ 6 := by
    by_cases h : (G false k true S ∪ G true k true S).Nonempty
    · obtain ⟨l,hl⟩ := h
      rcases mem_union.mp hl with hlf | hlt
      · have hf := card_le_card (hgSub false false k true S hlf)
        have ht := card_le_card (hgSub true false k true S hlf)
        exact (add_le_add hf ht).trans (hsix (n l))
      · have hf := card_le_card (hgSub false true k true S hlt)
        have ht := card_le_card (hgSub true true k true S hlt)
        exact (add_le_add hf ht).trans (hsix (n l))
    · have hh := Finset.not_nonempty_iff_eq_empty.mp h
      obtain ⟨hf,ht⟩ := Finset.union_eq_empty.mp hh
      simp [hf,ht]
  refine average7_patterns_noncover δ qs hi hhi hqs hqmem hδ hcard ha0 J last need digit
    (fun side l hl => ⟨(hlast side l hl).1,(hlast side l hl).2.2⟩)
    hparam' (fun side l hl => (hlast side l hl).2.1)
    (fun k _ side S _ => hbCount side k S)
    (fun k _ side S _ => hcCount side k S)
    (fun k _ S _ => hpCount k S) ?_
  intro side x
  exact surviving_words_cover (I side) n (bres side) (hcov side) (hgt side) (hsq side)
    q K (by simp [K]) hq0 (fun i => by have := hqall i; omega) hprime hinj
    (allowed side) (haInj side) x

theorem average7_arithmetic_noncover
    (D : Finset ℕ) (b : ℕ → ℤ) (v w : ℤ) (hvw : ¬ v ≡ w [ZMOD 3])
    (bres : Bool → ℕ → ℤ)
    (qs : List ℕ) (hi : ℕ) (hhi : 48611 ≤ hi)
    (hqs : qs.Pairwise (· < ·)) (hqmem : ∀ q ∈ qs, q ∈ primesBetween 48611 hi)
    (q : ℕ → ℕ) (δ : ℕ → ℝ) (hq0 : q 0=7) (hqall : ∀ i, 2 ≤ q i)
    (hδ : ∀ k, 0 ≤ δ k ∧ δ k ≤ 1/2) (hδ0 : δ 0=0)
    (hternv : (ternaryIndices D b v 7).Nonempty)
    (hternw : (ternaryIndices D b w 7).Nonempty) :
    let ss := Average7Prefix.stages ++ qs.map (fun q => (q,q))
    let K := ss.length+1
    let I := fun side : Bool => slice D b (if side then w else v)
    let n := fun d => red 3 (half d)
    (∀ i<K, (q i).Prime) → Set.InjOn q (Set.Iio K) →
    (∀ k < ss.length, (q (k+1):ℝ)*δ (k+1) = (ss.getD k (0,2)).1/2 ∧
      1/((q (k+1):ℝ)*(1-δ (k+1))) = 2/(ss.getD k (0,2)).2) →
    (∀ side l, l∈I side → 1<n l) →
    (∀ side l, l∈I side → Squarefree (n l)) →
    (∀ side l, l∈I side → ∀ p∈(n l).primeFactors, ∃ i<K, q i=p) →
    (∀ (side : Bool) m, ¬ 7∣m → (residualIndices D b (if side then w else v) m).card ≤ 1) →
    ¬ (∀ side, CoversFam (I side) n (bres side)) := by
  have hthree (side : Bool) : (residualIndices D b (if side then w else v) 7).card ≤ 3 := by
    have h := singleton_three_each D b v w 7 hvw hternv hternw
    cases side
    · exact h.1
    · exact h.2
  exact average7_arithmetic_bounds_noncover D b v w bres qs hi hhi hqs hqmem
    q δ hq0 hqall hδ hδ0 hthree
    (fun side m => residual_count_le_four D b (if side then w else v) m)
    (fun m => residual_two_slices_le_six D b v w m hvw)

end NDCSGeneral
