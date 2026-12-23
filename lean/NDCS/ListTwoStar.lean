import NDCS.ListMultiStar

namespace NDCS.ListInst
open Finset Assembly InstOne
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem two_star_generic {D : Finset ℕ} {a b : ℕ→ℤ} {v : ℤ} {p r : ℕ}
    (ctx : SliceCtx D a b v) (h : TwoCase D b v p r)
    (hbp : CentreBound p) (hbr : CentreBound r) : False := by
  classical
  obtain ⟨b',_,hND,hcov,_⟩ := ctx.facts
  have hAc := MixedInst.twoCase_A_centred ctx h
  obtain ⟨_,hp,hr,_,hp7,hr5,_,_,_,hBC,hCp⟩ := h
  let tag := fun d=>finTag (sliceTag D b v d)
  let cen := fun u : Fin 4=>if u=1 then p else r
  have htag := sliceTag_four D b v
  have ht : ∀ d∈slice D b v, (tag d).val=sliceTag D b v d := fun d hd=>finTag_val _ (htag d hd)
  refine multi_star_family_contra (slice D b v) proj b' tag hND hcov ctx.one_lt
    (slice_small_exp ctx) (slice_prime_ge ctx)
    (fun l hl l' hl' heq hn=>sliceTag_inj ctx l hl l' hl' (finTag_inj _ _ (htag l hl) (htag l' hl') heq) hn)
    (fun p hp _ he=>slice_pair_singleton ctx p hp he) cen ?_ ?_
  · intro u hu
    unfold cen
    split_ifs
    · exact ⟨hp,by omega,hbp⟩
    · exact ⟨hr,hr5,hbr⟩
  · intro u hu l hl he
    have hval := congrArg Fin.val he
    rw [ht l hl] at hval
    rcases sliceTag_cases D b v l hl with hh|hh|hh|hh
    · have hz : u=0 := by apply Fin.ext; simpa [hh.1] using hval.symm
      exact (hu hz).elim
    · have hz : u=1 := by apply Fin.ext; simpa [hh.1] using hval.symm
      rw [hz]
      simpa [cen] using hAc l hl hh.2
    · have hz : u=2 := by apply Fin.ext; simpa [hh.1] using hval.symm
      rw [hz]
      simpa [cen] using hBC l hl (Or.inl hh.2)
    · have hz : u=3 := by apply Fin.ext; simpa [hh.1] using hval.symm
      rw [hz]
      simpa [cen] using hBC l hl (Or.inr hh.2)

theorem case_bigbig {D : Finset ℕ} {a b : ℕ→ℤ} {v : ℤ} {p r : ℕ}
    (ctx : SliceCtx D a b v) (hp : 17≤p) (hr : 17≤r) (h : TwoCase D b v p r) : False :=
  two_star_generic ctx h (large_centre_is_bound p hp) (large_centre_is_bound r hr)

end NDCS.ListInst

