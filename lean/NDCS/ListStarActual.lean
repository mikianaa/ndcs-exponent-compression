import NDCS.ListStarFamily

namespace NDCS.ListInst
open Finset Assembly InstOne Inst35
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem tagRule_of_status {D : Finset ℕ} {b : ℕ→ℤ} {v : ℤ} {p : ℕ} {s : Status}
    (X : ℕ→Prop) (u : Fin 4) (h : StatusOK D b v X p s)
    (ht : ∀ d∈slice D b v,finTag (sliceTag D b v d)=u→X d) :
    TagRule (slice D b v) (fun d=>finTag (sliceTag D b v d)) proj p u := by
  cases s with
  | centred =>
    exact Or.inl (fun d hd he=>h d hd (ht d hd he))
  | free k =>
    obtain ⟨_,r,hr,hs,_,hp⟩ := h
    exact Or.inr ⟨r,hr,hs,fun d hd he=>hp d hd (ht d hd he)⟩

theorem case_star_generic {D : Finset ℕ} {a b : ℕ→ℤ} {v : ℤ} {p : ℕ} {sA sB sC : Status}
    (ctx : SliceCtx D a b v) (hb : CentreBound p) (h : LargeCase D b v p sA sB sC) : False := by
  classical
  obtain ⟨b',_,hND,hcov,_⟩ := ctx.facts
  obtain ⟨hpp,hp11,_,hA,hB,hC⟩ := h
  let tag := fun d=>finTag (sliceTag D b v d)
  have htag := sliceTag_four D b v
  have ht : ∀ d∈slice D b v, (tag d).val=sliceTag D b v d := fun d hd=>finTag_val _ (htag d hd)
  refine star_family_contra (slice D b v) proj b' tag hND hcov ctx.one_lt
    (slice_small_exp ctx) (slice_prime_ge ctx)
    (fun l hl l' hl' heq hn=>sliceTag_inj ctx l hl l' hl' (finTag_inj _ _ (htag l hl) (htag l' hl') heq) hn)
    (fun p hp _ he=>slice_pair_singleton ctx p hp he) p hpp (by omega) hb ?_
  intro u hu
  have hue : u=1∨u=2∨u=3 := by
    fin_cases u <;> simp_all
  rcases hue with rfl|rfl|rfl
  · apply tagRule_of_status _ _ hA
    intro l hl he
    have hn := congrArg Fin.val he
    change (tag l).val=1 at hn
    rw [ht l hl] at hn
    rcases sliceTag_cases D b v l hl with h|h|h|h <;> first | exact h.2 | omega
  · apply tagRule_of_status _ _ hB
    intro l hl he
    have hn := congrArg Fin.val he
    change (tag l).val=2 at hn
    rw [ht l hl] at hn
    rcases sliceTag_cases D b v l hl with h|h|h|h <;> first | exact h.2 | omega
  · apply tagRule_of_status _ _ hC
    intro l hl he
    have hn := congrArg Fin.val he
    change (tag l).val=3 at hn
    rw [ht l hl] at hn
    rcases sliceTag_cases D b v l hl with h|h|h|h <;> first | exact h.2 | omega

theorem case_star_large {D : Finset ℕ} {a b : ℕ→ℤ} {v : ℤ} {p : ℕ} {sA sB sC : Status}
    (ctx : SliceCtx D a b v) (hp : 17≤p) (h : LargeCase D b v p sA sB sC) : False :=
  case_star_generic ctx (large_centre_is_bound p hp) h

theorem case_35b_star_generic {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ} {p : ℕ}
    (hS : Slice35 D a b w u) (_ : C35b D b) (hb : CentreBound p) (h : Centre35 D b w u p) : False := by
  classical
  obtain ⟨I,c,hI,hND,hcov,hx,hbase⟩ := family35b_base_survives hS
  let tag := fun d=>finTag (tag35b d)
  have htag : ∀ d∈I,tag35b d∈range 4 := fun d hd=>family35b_tag_range hS (hI hd) (hx d hd)
  have ht : ∀ d∈I,(tag d).val=tag35b d := fun d hd=>finTag_val _ (htag d hd)
  refine star_family_contra I proj35 c tag hND hcov
    (fun l hl=>(family35b_shape hS (hI hl) (hx l hl)).1)
    (fun l hl=>family35b_small_exp hS (hI hl) (hx l hl))
    (fun l hl p hp=>by have := family35b_prime_ge hS (hI hl) (hx l hl) p hp; omega)
    (fun l hl l' hl' heq hn=>family35b_tag_inj hS hI hx l hl l' hl' (finTag_inj _ _ (htag l hl) (htag l' hl') heq) hn)
    (fun p hp _ he=>family35b_pair_singleton hS hI hx hbase p hp he) p h.1 (by have := h.2.1; omega) hb ?_
  intro v hv
  left
  intro l hl he
  by_contra hn
  have hh := family35b_centre hS hI hx p h l hl hn
  apply hv
  rw [← he]
  apply Fin.ext
  simpa [ht l hl] using hh

theorem case_35b_star_large {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ} {p : ℕ}
    (hS : Slice35 D a b w u) (h35 : C35b D b) (hp : 17≤p) (h : Centre35 D b w u p) : False :=
  case_35b_star_generic hS h35 (large_centre_is_bound p hp) h

end NDCS.ListInst

