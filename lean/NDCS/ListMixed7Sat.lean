import NDCS.ListTwoMixedActual
import NDCS.InstOneSat

namespace NDCS.ListInst
open Finset GridCase GridBridge CaseInst Slice InstOne Assembly
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

/-- A digit used by a singleton of modulus p is forbidden for every different class containing p. -/
theorem singleton_digit_ne (I : Finset ℕ) (n : ℕ→ℕ) (b : ℕ→ℤ) (p : ℕ) (hp : p.Prime)
    (hND : IsNDFam I n b) (l j : ℕ) (hl : l∈I) (hj : j∈I) (hne : l≠j)
    (hdiv : p∣n l) (hnj : n j=p) :
    digit b p l≠digit b p j := by
  intro he
  have hg : Nat.gcd (n l) (n j)=p := by rw [hnj,Nat.gcd_eq_right hdiv]
  have hmeet : ∃ x : ℤ, InClass (b l) (n l) x ∧ InClass (b j) (n j) x := by
    rw [classes_meet_iff,hg]
    have hl' := modEq_digit b p hp.pos l
    have hj' := modEq_digit b p hp.pos j
    rw [he] at hl'
    exact hl'.trans hj'.symm
  obtain ⟨x,hx⟩ := hmeet
  exact hND l hl j hj hne (by rw [hg];exact hp.one_lt) x hx

noncomputable def availableDigits (I : Finset ℕ) (n : ℕ→ℕ) (b : ℕ→ℤ) (p : ℕ) : Finset ℕ :=
  open Classical in range p \ ((I.filter fun l=>n l=p).image (digit b p))

theorem pair_on_all (I : Finset ℕ) (n : ℕ→ℕ) (b : ℕ→ℤ) (p : ℕ) (hp : p.Prime)
    (hND : IsNDFam I n b) :
    (pairOn I n b p (availableDigits I n b p)).image (pairOut n p)=allPairPrimes I n p := by
  classical
  unfold allPairPrimes
  congr 1
  ext l
  constructor
  · intro hl
    obtain ⟨hI,hform,_⟩ := mem_filter.1 hl
    exact mem_filter.2 ⟨hI,hform⟩
  · intro hl
    obtain ⟨hI,hform⟩ := mem_filter.1 hl
    refine mem_filter.2 ⟨hI,hform,?_⟩
    unfold availableDigits
    refine mem_sdiff.2 ⟨mem_range.2 (digit_lt b p hp.pos l),?_⟩
    intro hh
    obtain ⟨j,hj,hj'⟩ := mem_image.1 hh
    obtain ⟨hjI,hnj⟩ := mem_filter.1 hj
    obtain ⟨q,a,hq,hqp,ha,hmod⟩ := hform
    have hdiv : p∣n l := hmod ▸ dvd_mul_right p _
    have hne : l≠j := by
      intro he
      rw [he,hnj] at hmod
      have hqpow : 1<q^a := by
        exact one_lt_pow₀ hq.one_lt (by omega)
      nlinarith [hp.one_lt]
    exact singleton_digit_ne I n b p hp hND l j hI hjI hne hdiv hnj hj'.symm

theorem availableDigits_card_le (I : Finset ℕ) (n : ℕ→ℕ) (b : ℕ→ℤ) (p : ℕ) (hp : p.Prime)
    (hND : IsNDFam I n b) (l j : ℕ) (hl : l∈I) (hj : j∈I) (hne : l≠j) (hnl : n l=p) (hnj : n j=p) :
    (availableDigits I n b p).card≤p-2 := by
  classical
  let used := (I.filter fun l=>n l=p).image (digit b p)
  have hs : used⊆range p := by
    intro d hd
    obtain ⟨l,hl,rfl⟩ := mem_image.1 hd
    exact mem_range.2 (digit_lt b p hp.pos l)
  have hd : digit b p l≠digit b p j :=
    singleton_digit_ne I n b p hp hND l j hl hj hne (by rw [hnl]) hnj
  have htwo : {digit b p l,digit b p j}⊆used := by
    intro x hx
    rcases mem_insert.1 hx with rfl|hx
    · exact mem_image.2 ⟨l,mem_filter.2 ⟨hl,hnl⟩,rfl⟩
    · have he := mem_singleton.1 hx
      subst x
      exact mem_image.2 ⟨j,mem_filter.2 ⟨hj,hnj⟩,rfl⟩
  have hu := card_le_card htwo
  rw [card_pair hd] at hu
  change ((range p)\used).card≤p-2
  rw [card_sdiff_of_subset hs,card_range]
  omega

theorem allPairPrimes_two_singletons (I : Finset ℕ) (n : ℕ→ℕ) (b : ℕ→ℤ) (p : ℕ) (hp : p.Prime)
    (hND : IsNDFam I n b) (l j : ℕ) (hl : l∈I) (hj : j∈I) (hne : l≠j) (hnl : n l=p) (hnj : n j=p) :
    (allPairPrimes I n p).card≤p-2 := by
  rw [← pair_on_all I n b p hp hND]
  exact (pairOn_card I n b p (availableDigits I n b p) hp hND).trans
    (availableDigits_card_le I n b p hp hND l j hl hj hne hnl hnj)

theorem saturated_pair_forces (I : Finset ℕ) (n : ℕ→ℕ) (b : ℕ→ℤ) (p : ℕ) (hp : p.Prime)
    (hND : IsNDFam I n b) (l j : ℕ) (hl : l∈I) (hj : j∈I) (hne : l≠j) (hnl : n l=p) (hnj : n j=p)
    (hsat : p-2≤(allPairPrimes I n p).card) (i : ℕ) (hi : i∈I) (hdiv : p∣n i) (hn : n i≠p) :
    ∃ q∈allPairPrimes I n p,q∣n i := by
  classical
  let R := availableDigits I n b p
  have hR : digit b p i ∈ R := by
    unfold R availableDigits
    refine mem_sdiff.2 ⟨mem_range.2 (digit_lt b p hp.pos i),?_⟩
    intro hh
    obtain ⟨j,hj,hj'⟩ := mem_image.1 hh
    obtain ⟨hjI,hnj⟩ := mem_filter.1 hj
    have hne' : i≠j := fun he=>hn (he ▸ hnj)
    exact singleton_digit_ne I n b p hp hND i j hi hjI hne' hdiv hnj hj'.symm
  have he := pair_on_all I n b p hp hND
  have hs : R.card≤((pairOn I n b p R).image (pairOut n p)).card := by
    change _≤((pairOn I n b p (availableDigits I n b p)).image (pairOut n p)).card
    rw [he]
    exact (availableDigits_card_le I n b p hp hND l j hl hj hne hnl hnj).trans hsat
  obtain ⟨q,hq,hqd⟩ := pairOn_sat_forces I n b p R hp hND hs i hi hdiv hR
  change q∈(pairOn I n b p (availableDigits I n b p)).image (pairOut n p) at hq
  rw [he] at hq
  exact ⟨q,hq,hqd.trans (Nat.div_dvd_of_dvd hdiv)⟩

end NDCS.ListInst

