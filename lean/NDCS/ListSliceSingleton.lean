import NDCS.ListHypActual
import NDCS.Inst35bBase

namespace NDCS.ListInst
open Finset Assembly InstOne Inst35
set_option maxHeartbeats 2000000

theorem prime_half_proj (p : ℕ) (hp : p.Prime) (h5 : 5≤p) :
    half p=p ∧ proj p=p := by
  have h2 : ¬2∣p := fun h => by
    have := (Nat.dvd_prime hp).1 h
    omega
  have h3 : ¬3∣p := fun h => by
    have := (Nat.dvd_prime hp).1 h
    omega
  simp [half,proj,red,h2,h3]

theorem slice_pair_singleton {D : Finset ℕ} {a b : ℕ→ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (p : ℕ) (hp : p.Prime)
    (hne : (allPairPrimes (slice D b v) proj p).Nonempty) :
    ∃ j∈slice D b v,proj j=p := by
  classical
  obtain ⟨q,hq⟩ := hne
  obtain ⟨d,hd,_⟩ := mem_image.1 hq
  obtain ⟨hd,hform⟩ := mem_filter.1 hd
  obtain ⟨r,e,hr,hrp,he,hn⟩ := hform
  have hdvd : p∣proj d := hn ▸ dvd_mul_right p _
  have hpf : p∈(proj d).primeFactors := Nat.mem_primeFactors.2 ⟨hp,hdvd,by have := ctx.one_lt d hd; omega⟩
  have h5 := slice_prime_ge ctx d hd p hpf
  have hpD : p∈D := ctx.counter.primes p hp (Or.inr ⟨d,(mem_erase.1 (mem_erase_of_slice hd)).2,(Nat.le_of_dvd (by have := ctx.one_lt d hd; omega) hdvd).trans
    (Nat.le_of_dvd (by have := ctx.counter.ndcs.1 d (mem_erase.1 (mem_erase_of_slice hd)).2; omega) (proj_dvd d))⟩)
  have hh := prime_half_proj p hp h5
  have h3 : ¬3∣p := fun h => by have := (Nat.dvd_prime hp).1 h; omega
  refine ⟨p, mem_filter.2 ⟨mem_erase.2 ⟨by omega,hpD⟩,Or.inl (by rwa [hh.1])⟩,hh.2⟩

theorem family35b_pair_singleton {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ}
    (hS : Slice35 D a b w u) {I : Finset ℕ} (hI : I⊆D.erase 2)
    (hx : ∀ d∈I,(¬3∣half d ∧ ¬5∣half d) ∨ Extra35 b w u d)
    (hbase : ∀ d∈D.erase 2, ¬3∣half d → ¬5∣half d → d∈I)
    (p : ℕ) (hp : p.Prime) (hne : (allPairPrimes I proj35 p).Nonempty) :
    ∃ j∈I,proj35 j=p := by
  classical
  obtain ⟨q,hq⟩ := hne
  obtain ⟨d,hd,_⟩ := mem_image.1 hq
  obtain ⟨hd,hform⟩ := mem_filter.1 hd
  obtain ⟨r,e,hr,hrp,he,hn⟩ := hform
  have hdvd : p∣proj35 d := hn ▸ dvd_mul_right p _
  have hshape := family35b_shape hS (hI hd) (hx d hd)
  have hpf : p∈(proj35 d).primeFactors := Nat.mem_primeFactors.2 ⟨hp,hdvd,by omega⟩
  have h7 : 7≤p := by
    have h2 : p≠2 := fun he => hshape.2.1 (he ▸ hdvd)
    have h3 : p≠3 := fun he => hshape.2.2.1 (he ▸ hdvd)
    have h5 : p≠5 := fun he => hshape.2.2.2 (he ▸ hdvd)
    by_contra hh
    interval_cases p <;> first | contradiction | norm_num at hp
  have hpD : p∈D := hS.parity.counter.primes p hp (Or.inr ⟨d,(mem_erase.1 (hI hd)).2,
    Nat.le_of_dvd (by have := hS.parity.counter.ndcs.1 d (mem_erase.1 (hI hd)).2; omega) (hdvd.trans (proj35_dvd d))⟩)
  have hh := prime_half_proj p hp (by omega)
  have h3 : ¬3∣half p := by rw [hh.1]; intro h; have := (Nat.dvd_prime hp).1 h; omega
  have h5 : ¬5∣half p := by rw [hh.1]; intro h; have := (Nat.dvd_prime hp).1 h; omega
  refine ⟨p,hbase p (mem_erase.2 ⟨by omega,hpD⟩) h3 h5,?_⟩
  rw [proj35_base h3 h5,hh.1]

end NDCS.ListInst

