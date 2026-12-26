/- Exact prime counts for a coarser second-moment continuation.
   This avoids assuming unformalized prime number estimates. -/
import NDCS.Sieve
import NDCS.PrimeBlocks

namespace NDCSGeneral
open NDCS Finset

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def primesBetween (lo hi : ℕ) : Finset ℕ := (Ioc lo hi).filter Nat.Prime

/-- Initial partial block after p_5000=48611. -/
def partialBlock : List ℕ := Sieve.sieve 48612 16925 Sieve.smallPrimes 1

theorem partialBlock_set : partialBlock.toFinset = primesBetween 48611 65536 := by
  ext p
  simp only [partialBlock, List.mem_toFinset, primesBetween, mem_filter, mem_Ioc]
  rw [Sieve.mem_sieve_smallPrimes_iff (by decide) (by decide)]
  constructor
  · rintro ⟨hlo,hhi,hp⟩
    exact ⟨⟨by omega,by omega⟩,hp⟩
  · rintro ⟨⟨hlo,hhi⟩,hp⟩
    exact ⟨by omega,by omega,hp⟩

theorem partialBlock_card : (primesBetween 48611 65536).card ≤ 1550 := by
  rw [← partialBlock_set]
  have hl : partialBlock.length ≤ 1550 := by decide +kernel
  exact (List.toFinset_card_le _).trans hl

/-- Segments of 2^16 integers ensure the sieve's reduction stays small. -/
def blockList (m : ℕ) : List ℕ :=
  Sieve.sieve (2^m+1) (2^16) Sieve.smallPrimes (2^(m-16))

theorem blockList_set (m : ℕ) (hm : 16 ≤ m) (hm' : m ≤ 20) :
    (blockList m).toFinset = blockPrimes (2^m) := by
  have hpow : 2^16 * 2^(m-16) = 2^m := by rw [← pow_add, show 16+(m-16)=m by omega]
  have hhi : 2^m+1+2^(m-16)*2^16 ≤ 36000000 := by
    rw [mul_comm (2^(m-16)), hpow]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hm'
    norm_num at h
    omega
  ext p
  simp only [blockList,List.mem_toFinset,blockPrimes,mem_filter,mem_Ioc]
  rw [Sieve.mem_sieve_smallPrimes_iff (by have h : (1:ℕ) ≤ 2^m := Nat.one_le_two_pow; omega) hhi]
  rw [mul_comm (2^(m-16)),hpow]
  constructor
  · rintro ⟨hlo,hhi,hp⟩
    exact ⟨⟨by omega,by omega⟩,hp⟩
  · rintro ⟨⟨hlo,hhi⟩,hp⟩
    exact ⟨by omega,by omega,hp⟩

theorem block16_card : (blockPrimes (2^16)).card ≤ 5800 := by
  rw [← blockList_set 16 (by decide) (by decide)]
  have h : (blockList 16).length ≤ 5800 := by decide +kernel
  exact (List.toFinset_card_le _).trans h

theorem block17_card : (blockPrimes (2^17)).card ≤ 10800 := by
  rw [← blockList_set 17 (by decide) (by decide)]
  have h : (blockList 17).length ≤ 10800 := by decide +kernel
  exact (List.toFinset_card_le _).trans h

theorem block18_card : (blockPrimes (2^18)).card ≤ 20400 := by
  rw [← blockList_set 18 (by decide) (by decide)]
  have h : (blockList 18).length ≤ 20400 := by decide +kernel
  exact (List.toFinset_card_le _).trans h

theorem block19_card : (blockPrimes (2^19)).card ≤ 39000 := by
  rw [← blockList_set 19 (by decide) (by decide)]
  have h : (blockList 19).length ≤ 39000 := by decide +kernel
  exact (List.toFinset_card_le _).trans h

theorem block20_card : (blockPrimes (2^20)).card ≤ 74000 := by
  rw [← blockList_set 20 (by decide) (by decide)]
  have h : (blockList 20).length ≤ 74000 := by decide +kernel
  exact (List.toFinset_card_le _).trans h

end NDCSGeneral
