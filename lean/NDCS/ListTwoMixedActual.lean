import NDCS.ListTwoMixedFamily

namespace NDCS.ListInst
open Finset Assembly InstOne
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem two_tags_actual {D : Finset ℕ} {a b : ℕ→ℤ} {v : ℤ} {p r : ℕ}
    (ctx : SliceCtx D a b v) (h : TwoCase D b v p r) :
    (∀ l∈slice D b v,finTag (sliceTag D b v l)=1→ p∣proj l) ∧
    (∀ l∈slice D b v,finTag (sliceTag D b v l)=2→ r∣proj l) ∧
    (∀ l∈slice D b v,finTag (sliceTag D b v l)=3→ p∣proj l∧r∣proj l) := by
  have hAc := MixedInst.twoCase_A_centred ctx h
  obtain ⟨_,_,_,_,_,_,_,_,_,hBC,hCp⟩ := h
  have htag := sliceTag_four D b v
  have ht : ∀ d∈slice D b v,(finTag (sliceTag D b v d)).val=sliceTag D b v d :=
    fun d hd=>finTag_val _ (htag d hd)
  constructor
  · intro l hl he
    have hval := congrArg Fin.val he
    rw [ht l hl] at hval
    rcases sliceTag_cases D b v l hl with hh|hh|hh|hh
    · simp [hh.1] at hval
    · exact hAc l hl hh.2
    · simp [hh.1] at hval
    · simp [hh.1] at hval
  constructor
  · intro l hl he
    have hval := congrArg Fin.val he
    rw [ht l hl] at hval
    rcases sliceTag_cases D b v l hl with hh|hh|hh|hh
    · simp [hh.1] at hval
    · simp [hh.1] at hval
    · exact hBC l hl (Or.inl hh.2)
    · simp [hh.1] at hval
  · intro l hl he
    have hval := congrArg Fin.val he
    rw [ht l hl] at hval
    rcases sliceTag_cases D b v l hl with hh|hh|hh|hh
    · simp [hh.1] at hval
    · simp [hh.1] at hval
    · simp [hh.1] at hval
    · exact ⟨hCp l hl hh.2,hBC l hl (Or.inr hh.2)⟩

def PhaseCert (p : ℕ) : Prop :=
  ∀ d≥7,phaseEx (if p=5 then 4 else 6) (if p=5 then 3 else 4) d 24 GridRun.stagePrimes 3 GridCert.delta0≤
      (14*(if p=5 then 4 else 6:ℕ):ℝ)*(95/100)

theorem case_two_mixed_small_first {D : Finset ℕ} {a b : ℕ→ℤ} {v : ℤ} {p r : ℕ}
    (ctx : SliceCtx D a b v) (hp : p=5∨p=7) (hr : 17≤r) (h : TwoCase D b v p r)
    (hcert : PhaseCert p) : False := by
  classical
  obtain ⟨b',_,hND,hcov,_⟩ := ctx.facts
  obtain ⟨hA,hB,hC⟩ := two_tags_actual ctx h
  have htag := sliceTag_four D b v
  exact two_mixed_family_contra (slice D b v) proj b' (fun l=>finTag (sliceTag D b v l)) hcov ctx.one_lt
    (slice_small_exp ctx) (slice_prime_ge ctx)
    (fun l hl l' hl' heq hn=>sliceTag_inj ctx l hl l' hl' (finTag_inj _ _ (htag l hl) (htag l' hl') heq) hn)
    p r hp h.2.2.1 hr hA hB hC hcert

theorem case_two_mixed_small_second {D : Finset ℕ} {a b : ℕ→ℤ} {v : ℤ} {p r : ℕ}
    (ctx : SliceCtx D a b v) (hr : r=5∨r=7) (hp : 17≤p) (h : TwoCase D b v p r)
    (hcert : PhaseCert r) : False := by
  classical
  obtain ⟨b',_,hND,hcov,_⟩ := ctx.facts
  obtain ⟨hA,hB,hC⟩ := two_tags_actual ctx h
  have htag := sliceTag_four D b v
  let sw := Equiv.swap (1:Fin 4) 2
  let raw := fun l=>finTag (sliceTag D b v l)
  let tag := fun l=>sw (raw l)
  have hs1 : sw 2=1 := by decide
  have hs2 : sw 1=2 := by decide
  have hs3 : sw 3=3 := by decide
  refine two_mixed_family_contra (slice D b v) proj b' tag hcov ctx.one_lt
    (slice_small_exp ctx) (slice_prime_ge ctx)
    (fun l hl l' hl' heq hn=>sliceTag_inj ctx l hl l' hl' (finTag_inj _ _ (htag l hl) (htag l' hl') (sw.injective heq)) hn)
    r p hr h.2.1 hp ?_ ?_ ?_ hcert
  · intro l hl he
    apply hB l hl
    apply sw.injective
    exact he.trans hs1.symm
  · intro l hl he
    apply hA l hl
    apply sw.injective
    exact he.trans hs2.symm
  · intro l hl he
    have hraw : raw l=3 := sw.injective (he.trans hs3.symm)
    exact ⟨(hC l hl hraw).2,(hC l hl hraw).1⟩

end NDCS.ListInst

