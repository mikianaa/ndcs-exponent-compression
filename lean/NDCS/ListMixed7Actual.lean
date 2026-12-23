import NDCS.ListMixed7Family

namespace NDCS.ListInst
open Finset Assembly InstOne
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem slice_prime_base {D : Finset ℕ} {a b : ℕ→ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (p d : ℕ) (hp : p.Prime) (hd : d∈slice D b v)
    (hdiv : p∣proj d) :
    p∈slice D b v ∧ proj p=p ∧ finTag (sliceTag D b v p)=0 := by
  classical
  have hpf : p∈(proj d).primeFactors := Nat.mem_primeFactors.2 ⟨hp,hdiv,by have:=ctx.one_lt d hd;omega⟩
  have h5 := slice_prime_ge ctx d hd p hpf
  have hpD : p∈D := ctx.counter.primes p hp (Or.inr ⟨d,(mem_erase.1 (mem_erase_of_slice hd)).2,
    (Nat.le_of_dvd (by have := ctx.one_lt d hd;omega) hdiv).trans
      (Nat.le_of_dvd (by have:=ctx.counter.ndcs.1 d (mem_erase.1 (mem_erase_of_slice hd)).2;omega) (proj_dvd d))⟩)
  have hh := prime_half_proj p hp h5
  have h3 : ¬3∣p := fun h=>by have:=(Nat.dvd_prime hp).1 h;omega
  have h2 : ¬2∣p := fun h=>by have:=(Nat.dvd_prime hp).1 h;omega
  have hbase : InBase D p := by simp [InBase,hh.1,h3,h2]
  refine ⟨mem_filter.2 ⟨mem_erase.2 ⟨by omega,hpD⟩,Or.inl (by rwa [hh.1])⟩,hh.2,?_⟩
  simp [sliceTag,hbase,finTag]

theorem case_mixed7 {D : Finset ℕ} {a b : ℕ→ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (h : Mixed7Case D b v) : False := by
  classical
  obtain ⟨_,⟨l₀,hl₀,hExtra,hl₇,huniq⟩,hCases⟩ := h
  obtain ⟨b',_,hND,hcov,_⟩ := ctx.facts
  let tag := fun d=>finTag (sliceTag D b v d)
  have htag := sliceTag_four D b v
  have ht : ∀ d∈slice D b v,(tag d).val=sliceTag D b v d := fun d hd=>finTag_val _ (htag d hd)
  have hExtraTag : ∀ l∈slice D b v,Extra D b v l↔tag l≠0 := by
    intro l hl
    have hbase : InBase D l→¬Extra D b v l := by
      intro hb he
      rcases he with he|he|he
      · exact hb.2.elim (fun hh=>hh he.2.1) (fun hh=>hh he.2.2)
      · exact hb.1 he.1
      · exact hb.1 he.1
    rcases sliceTag_cases D b v l hl with h|h|h|h
    · have hzero : tag l=0 := by apply Fin.ext; rw [ht l hl,h.1];rfl
      simp [hzero,hbase h.2]
    · have hn : tag l≠0 := by intro he;have hh:=congrArg Fin.val he;rw [ht l hl,h.1] at hh;omega
      simp [hn,Extra,h.2]
    · have hn : tag l≠0 := by intro he;have hh:=congrArg Fin.val he;rw [ht l hl,h.1] at hh;omega
      simp [hn,Extra,h.2]
    · have hn : tag l≠0 := by intro he;have hh:=congrArg Fin.val he;rw [ht l hl,h.1] at hh;omega
      simp [hn,Extra,h.2]
  have hA : ∀ l∈slice D b v,tag l=1→InA D l := by
    intro l hl he
    have hv:=congrArg Fin.val he
    rw [ht l hl] at hv
    rcases sliceTag_cases D b v l hl with h|h|h|h <;> first | exact h.2 | omega
  have hB : ∀ l∈slice D b v,tag l=2→InB D b v l := by
    intro l hl he
    have hv:=congrArg Fin.val he
    rw [ht l hl] at hv
    rcases sliceTag_cases D b v l hl with h|h|h|h <;> first | exact h.2 | omega
  have hC : ∀ l∈slice D b v,tag l=3→InC D b v l := by
    intro l hl he
    have hv:=congrArg Fin.val he
    rw [ht l hl] at hv
    rcases sliceTag_cases D b v l hl with h|h|h|h <;> first | exact h.2 | omega
  have hsing : ∀ p,p.Prime→p<17→(allPairPrimes (slice D b v) proj p).Nonempty→
      ∃ j∈slice D b v,tag j=0∧proj j=p := by
    intro p hp _ hne
    obtain ⟨x,hx⟩:=hne
    obtain ⟨d,hd,_⟩:=mem_image.1 hx
    obtain ⟨hd,hform⟩:=mem_filter.1 hd
    obtain ⟨q,e,_,_,_,hm⟩:=hform
    obtain ⟨hm',hj,ht⟩:=slice_prime_base ctx p d hp hd (hm ▸ dvd_mul_right p _)
    exact ⟨p,hm',ht,hj⟩
  have ⟨h7,hp7,ht7⟩ := slice_prime_base ctx 7 l₀ (by decide) hl₀ (by rw [hl₇])
  have htag0 : tag l₀≠0 := (hExtraTag l₀ hl₀).1 hExtra
  have hu : ∀ l∈slice D b v,tag l≠0→proj l=7→l=l₀ := by
    intro l hl hn he
    apply huniq l hl ((hExtraTag l hl).2 hn)
    exact ⟨7,by decide,1,by decide,by simpa using he⟩
  have hcommon := mixed7_family_contra (slice D b v) proj b' tag hND hcov ctx.one_lt
    (slice_small_exp ctx) (slice_prime_ge ctx)
    (fun l hl l' hl' he hn=>sliceTag_inj ctx l hl l' hl' (finTag_inj _ _ (htag l hl) (htag l' hl') he) hn)
    hsing l₀ 7 hl₀ h7 hl₇ hp7 htag0 ht7 hu
  rcases hCases with ⟨⟨k,hfree⟩,hBcen,hCcen⟩|⟨hAcen,⟨k,hfree⟩,hCcen⟩
  · obtain ⟨_,r,hr,hrs,_,hperm⟩ := hfree
    apply hcommon 1 (Or.inl rfl) r hr hrs (fun l hl ht=>hperm l hl (hA l hl ht))
    intro u hu huf l hl ht
    have hval : u=2∨u=3 := by fin_cases u <;> first | exact False.elim (hu rfl) | exact False.elim (huf rfl) | exact Or.inl rfl | exact Or.inr rfl
    rcases hval with h|h
    · exact hBcen l hl (hB l hl (ht.trans h))
    · exact hCcen l hl (hC l hl (ht.trans h))
  · obtain ⟨_,r,hr,hrs,_,hperm⟩ := hfree
    apply hcommon 2 (Or.inr rfl) r hr hrs (fun l hl ht=>hperm l hl (hB l hl ht))
    intro u hu huf l hl ht
    have hval : u=1∨u=3 := by fin_cases u <;> first | exact False.elim (hu rfl) | exact False.elim (huf rfl) | exact Or.inl rfl | exact Or.inr rfl
    rcases hval with h|h
    · exact hAcen l hl (hA l hl (ht.trans h))
    · exact hCcen l hl (hC l hl (ht.trans h))

end NDCS.ListInst




