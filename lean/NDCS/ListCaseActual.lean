import NDCS.ListFamilyContra

namespace NDCS.ListInst
open Finset Assembly InstOne Inst35
set_option maxHeartbeats 3000000

def finTag (x : ℕ) : Fin 4 := ⟨x%4,Nat.mod_lt _ (by decide)⟩
theorem finTag_val (x : ℕ) (h : x∈range 4) : (finTag x).val=x := Nat.mod_eq_of_lt (mem_range.1 h)
theorem finTag_inj (x y : ℕ) (hx : x∈range 4) (hy : y∈range 4) (he : finTag x=finTag y) : x=y := by
  have h := congrArg Fin.val he
  rwa [finTag_val x hx,finTag_val y hy] at h

theorem list_family_contra_raw (I : Finset ℕ) (n : ℕ→ℕ) (b : ℕ→ℤ) (tag : ℕ→Fin 4)
    (hND : IsNDFam I n b) (hcov : CoversFam I n b)
    (hn : ∀ l∈I,1<n l)
    (hsmall : ∀ l∈I,∀ p,p.Prime→p<17→(n l).factorization p≤1)
    (hfac : ∀ l∈I,∀ p∈(n l).primeFactors,5≤p)
    (htag : ∀ l∈I,∀ l'∈I,tag l=tag l'→n l=n l'→l=l')
    (hsing : ∀ p,p.Prime→p<17→(allPairPrimes I n p).Nonempty→∃ j∈I,n j=p)
    (rA rB rC : Rule ℕ)
    (hrA : rA.Distinct) (hrB : rB.Distinct) (hrC : rC.Distinct)
    (hsA : Assembly.StarOK rA) (hsB : Assembly.StarOK rB) (hsC : Assembly.StarOK rC)
    (hpermA : ∀ l∈I,tag l=1→ rA.Permits (n l).primeFactors)
    (hpermB : ∀ l∈I,tag l=2→ rB.Permits (n l).primeFactors)
    (hpermC : ∀ l∈I,tag l=3→ rC.Permits (n l).primeFactors) : False := by
  obtain ⟨A,hA,hAs,_,hAp,hAr⟩ := repairRule rA hrA hsA
  obtain ⟨B,hB,hBs,_,hBp,hBr⟩ := repairRule rB hrB hsB
  obtain ⟨C,hC,hCs,_,hCp,hCr⟩ := repairRule rC hrC hsC
  have hprime : ∀ l∈I,∀ p∈(n l).primeFactors,p.Prime ∧ 5≤p := fun l hl p hp=>
    ⟨(Nat.mem_primeFactors.1 hp).1,hfac l hl p hp⟩
  exact list_family_contra I n b tag hND hcov hn hsmall hfac htag hsing A B C hA hB hC hAs hBs hCs hAp hBp hCp
    (fun l hl ht=>hAr _ (hprime l hl) (hpermA l hl ht))
    (fun l hl ht=>hBr _ (hprime l hl) (hpermB l hl ht))
    (fun l hl ht=>hCr _ (hprime l hl) (hpermC l hl ht))

theorem case_lists {D : Finset ℕ} {a b : ℕ→ℤ} {v : ℤ} {kA kB kC : ListKey}
    (ctx : SliceCtx D a b v) (h : ListsCase D b v kA kB kC) : False := by
  classical
  obtain ⟨b',_,hND,hcov,_⟩ := ctx.facts
  obtain ⟨⟨_,rA,hA,hAs,_,hAp⟩,⟨_,rB,hB,hBs,_,hBp⟩,⟨_,rC,hC,hCs,_,hCp⟩⟩ := h
  let tag := fun d=>finTag (sliceTag D b v d)
  have htag := sliceTag_four D b v
  have ht : ∀ d∈slice D b v, (tag d).val=sliceTag D b v d := fun d hd=>finTag_val _ (htag d hd)
  refine list_family_contra_raw (slice D b v) proj b' tag hND hcov ctx.one_lt
    (slice_small_exp ctx) (slice_prime_ge ctx)
    (fun l hl l' hl' heq hn=>sliceTag_inj ctx l hl l' hl' (finTag_inj _ _ (htag l hl) (htag l' hl') heq) hn)
    (fun p hp _ he=>slice_pair_singleton ctx p hp he) rA rB rC hA hB hC hAs hBs hCs ?_ ?_ ?_
  · intro l hl he
    apply hAp l hl
    have hn := congrArg Fin.val he
    rw [ht l hl] at hn
    rcases sliceTag_cases D b v l hl with h|h|h|h <;> first | exact h.2 | omega
  · intro l hl he
    apply hBp l hl
    have hn := congrArg Fin.val he
    rw [ht l hl] at hn
    rcases sliceTag_cases D b v l hl with h|h|h|h <;> first | exact h.2 | omega
  · intro l hl he
    apply hCp l hl
    have hn := congrArg Fin.val he
    rw [ht l hl] at hn
    rcases sliceTag_cases D b v l hl with h|h|h|h <;> first | exact h.2 | omega

theorem case_35b_lists {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ} {k3 kF kS : ListKey}
    (hS : Slice35 D a b w u) (_ : C35b D b) (h : Lists35 D b w u k3 kF kS) : False := by
  classical
  obtain ⟨I,c,hI,hND,hcov,hx,hbase⟩ := family35b_base_survives hS
  obtain ⟨⟨_,rA,hA,hAs,_,hAp⟩,⟨_,rB,hB,hBs,_,hBp⟩,⟨_,rC,hC,hCs,_,hCp⟩⟩ := h
  let tag := fun d=>finTag (tag35b d)
  have htag : ∀ d∈I,tag35b d∈range 4 := fun d hd=>family35b_tag_range hS (hI hd) (hx d hd)
  have ht : ∀ d∈I,(tag d).val=tag35b d := fun d hd=>finTag_val _ (htag d hd)
  refine list_family_contra_raw I proj35 c tag hND hcov
    (fun l hl=>(family35b_shape hS (hI hl) (hx l hl)).1)
    (fun l hl=>family35b_small_exp hS (hI hl) (hx l hl))
    (fun l hl p hp=>by have := family35b_prime_ge hS (hI hl) (hx l hl) p hp; omega)
    (fun l hl l' hl' heq hn=>family35b_tag_inj hS hI hx l hl l' hl' (finTag_inj _ _ (htag l hl) (htag l' hl') heq) hn)
    (fun p hp _ he=>family35b_pair_singleton hS hI hx hbase p hp he) rA rB rC hA hB hC hAs hBs hCs ?_ ?_ ?_
  · intro l hl he
    have hn := congrArg Fin.val he
    rw [ht l hl] at hn
    change tag35b l=1 at hn
    rcases hx l hl with h|h
    · simp [tag35b,h.1] at hn
    · rcases h with h|h
      · rw [(proj35_L3 hS (hI hl) h).1]
        exact hAp l (hI hl) h
      · have h3 : 3∣half l := (by decide : 3∣15).trans h.1
        have h5 : 5∣half l := (by decide : 5∣15).trans h.1
        by_cases h2 : 2∣l <;> simp [tag35b,h3,h5,h2] at hn
  · intro l hl he
    have hn := congrArg Fin.val he
    rw [ht l hl] at hn
    change tag35b l=2 at hn
    rcases hx l hl with h|h
    · simp [tag35b,h.1] at hn
    · rcases h with h|h
      · simp [tag35b,h.1,h.2.1] at hn
      · have h3 : 3∣half l := (by decide : 3∣15).trans h.1
        have h5 : 5∣half l := (by decide : 5∣15).trans h.1
        have h2 : ¬2∣l := by intro h2; simp [tag35b,h3,h5,h2] at hn
        rw [(proj35_L15 hS (hI hl) h).1]
        exact hBp l (hI hl) ⟨h,h2⟩
  · intro l hl he
    have hn := congrArg Fin.val he
    rw [ht l hl] at hn
    change tag35b l=3 at hn
    rcases hx l hl with h|h
    · simp [tag35b,h.1] at hn
    · rcases h with h|h
      · simp [tag35b,h.1,h.2.1] at hn
      · have h3 : 3∣half l := (by decide : 3∣15).trans h.1
        have h5 : 5∣half l := (by decide : 5∣15).trans h.1
        have h2 : 2∣l := by by_contra h2; simp [tag35b,h3,h5,h2] at hn
        rw [(proj35_L15 hS (hI hl) h).1]
        exact hCp l (hI hl) ⟨h,h2⟩

end NDCS.ListInst


