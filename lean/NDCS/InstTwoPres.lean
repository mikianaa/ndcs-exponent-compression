/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Actual normalized presence sets and their geometric bounds.
-/
import NDCS.InstTwoInit

namespace NDCS
namespace InstTwo

open Finset Assembly CaseInst GridCase GridBridge Slice InstOne Inst35

theorem rem_core_two (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (q : ℕ → ℕ) (K n : ℕ) (k : ℕ) (hn : n ≠ 0)
    (hqP : ∀ i < K, (q i).Prime) (hqinj : ∀ j < K, ∀ i < K, q j = q i → j=i)
    (hqcs : ∀ i<K, q i ≠ p ∧ q i ≠ r)
    (hsmall : n.factorization p ≤ 1 ∧ n.factorization r ≤ 1)
    (hprimes : ∀ s ∈ n.primeFactors, s=p ∨ s=r ∨ ∃ i<K, q i=s)
    (hst : stg q K n = some k)
    (hord : ordQ q k (n / q k ^ n.factorization (q k)) = 1)
    (hS : cS (pcTwo p r) 2 (n / q k ^ n.factorization (q k)) ≠ ∅) :
    let m := n / q k ^ n.factorization (q k)
    m = p ∨ m = r ∨ m = p*r := by
  classical
  dsimp only
  set m := n / q k ^ n.factorization (q k) with hm
  have hk := (stg_spec q K hst).1
  have hm0 : m ≠ 0 := (Nat.ordCompl_pos _ hn).ne'
  have hm1 : 1 < m := by
    by_contra h
    have he : m = 1 := Nat.le_antisymm (Nat.not_lt.mp h) (Nat.one_le_iff_ne_zero.mpr hm0)
    rw [he,cSTwo_eq] at hS
    have hp1 : ¬ p ∣ 1 := by simpa [Nat.dvd_one] using hp.ne_one
    have hr1 : ¬ r ∣ 1 := by simpa [Nat.dvd_one] using hr.ne_one
    simp [hp1,hr1] at hS
  have hmp : m.factorization p ≤ 1 := by rw [hm,fact_ordCompl_ne _ (hqcs k hk).1.symm]; exact hsmall.1
  have hmr : m.factorization r ≤ 1 := by rw [hm,fact_ordCompl_ne _ (hqcs k hk).2.symm]; exact hsmall.2
  apply core_two_only p r m hp hr hne hm1 hmp hmr
  intro s hs
  have hsP := Nat.prime_of_mem_primeFactors hs
  have hd := (Nat.dvd_of_mem_primeFactors hs).trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n (q k)))
  rcases hprimes s (Nat.mem_primeFactors.mpr ⟨hsP,hd,hn⟩) with h | h | ⟨i,hi,rfl⟩
  · exact Or.inl h
  · exact Or.inr h
  · have hik := stg_max q K hst hi hd
    rcases lt_or_eq_of_le hik with hlt | heq
    · have h1 := ordQ_fact_q hqP hqinj hk.le m hlt
      rw [hord,Nat.factorization_one,Finsupp.zero_apply] at h1
      have h2 := (hsP.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hs)
      omega
    · subst i
      have h2 := (hsP.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hs)
      rw [hm,Nat.factorization_ordCompl,Finsupp.erase_same] at h2
      omega

theorem rem_core_form (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (m : ℕ) (hm : m=p ∨ m=r ∨ m=p*r) (S : Finset ℕ)
    (hS : cS (pcTwo p r) 2 m = S) :
    m = ∏ i ∈ S, pcTwo p r i := by
  have hpr : ¬ p ∣ r := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
  have hrp : ¬ r ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
  rcases hm with rfl | rfl | rfl
  · rw [← hS,cSTwo_eq,if_pos dvd_rfl,if_neg hrp]; simp [pcTwo]
  · rw [← hS,cSTwo_eq,if_neg hpr,if_pos dvd_rfl]; simp [pcTwo]
  · rw [← hS,cSTwo_eq,if_pos (dvd_mul_right p r),if_pos (dvd_mul_left r p)]
    simp [pcTwo]

theorem presTwo_witness {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (p r : ℕ) (A B : Finset ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (q : ℕ → ℕ) (K : ℕ) (hqP : ∀ i<K, (q i).Prime)
    (hqinj : ∀ j<K, ∀ i<K, q j=q i → j=i) (hqcs : ∀ i<K, q i≠p ∧ q i≠r)
    (hn : ∀ l∈I, 1<n l) (hsmall : ∀ l∈I, (n l).factorization p ≤ 1 ∧ (n l).factorization r ≤ 1)
    (hprimes : ∀ l∈I, ∀ s∈(n l).primeFactors, s=p ∨ s=r ∨ ∃ i<K, q i=s)
    (S : Finset ℕ) (hS : S≠∅) (k : ℕ)
    (hk : k ∈ presOf (pcTwo p r) 2 q K (twoN n p r) (twoI I n b p r A B) S) :
    ∃ l ∈ I, keepP n b p A l ∧ keepP n b r B l ∧
      ∃ a : ℕ, 1 ≤ a ∧ n l = (∏ i ∈ S, pcTwo p r i)*q k^a := by
  classical
  obtain ⟨hkK,l,hl,hst,hcS,hord⟩ := mem_filter.mp hk
  obtain ⟨j,hj,rfl⟩ := two_stage_orig I n b p r A B q K hp hr hqP hqcs hl hst
  have hJ := twoI_orig I n b p r A B hl
  have hn0 : n j ≠ 0 := by have := hn j hj; omega
  change stg q K (n j) = some k at hst
  change cS (pcTwo p r) 2 (n j / q k ^ (n j).factorization (q k)) = S at hcS
  change ordQ q k (n j / q k ^ (n j).factorization (q k)) = 1 at hord
  have hm := rem_core_two p r hp hr hne q K (n j) k hn0 hqP hqinj hqcs (hsmall j hj)
    (hprimes j hj) hst hord (by rw [hcS]; exact hS)
  have hf := rem_core_form p r hp hr hne _ hm S hcS
  have hq := hqP k (mem_range.mp hkK)
  refine ⟨j,hj,hJ.2.1,hJ.2.2,(n j).factorization (q k),
    (hq.dvd_iff_one_le_factorization hn0).mp (stg_spec q K hst).2, ?_⟩
  have he := Nat.ordProj_mul_ordCompl_eq_self (n j) (q k)
  rw [hf,mul_comm] at he
  exact he.symm

theorem presTwo_cap {ι : Type*} (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ)
    (hND : IsNDFam I n b) (p r : ℕ) (A B : Finset ℕ)
    (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (q : ℕ → ℕ) (K : ℕ) (hqP : ∀ i<K, (q i).Prime)
    (hqinj : ∀ j<K, ∀ i<K, q j=q i → j=i) (hqcs : ∀ i<K, q i≠p ∧ q i≠r)
    (hn : ∀ l∈I, 1<n l) (hsmall : ∀ l∈I, (n l).factorization p ≤ 1 ∧ (n l).factorization r ≤ 1)
    (hprimes : ∀ l∈I, ∀ s∈(n l).primeFactors, s=p ∨ s=r ∨ ∃ i<K, q i=s)
    (S : Finset ℕ) (hS : S ⊆ range 2) (hSne : S ≠ ∅) :
    (presOf (pcTwo p r) 2 q K (twoN n p r) (twoI I n b p r A B) S).card ≤
      ∏ i ∈ S, (Rof A B i).card := by
  classical
  let V := S.image (pcTwo p r)
  let c := ∏ v ∈ V, v
  let W := I.filter fun l => keepP n b p A l ∧ keepP n b r B l ∧
      ∃ s a : ℕ, s.Prime ∧ 1 ≤ a ∧ n l = c*s^a
  let out : ι → ℕ := fun l => (n l / c).minFac
  let ex : ι → ℕ := fun l => (n l / c).factorization (out l)
  let R : ℕ → Finset ℤ := fun v => (if v=p then A else B).image (fun j : ℕ => (j:ℤ))
  have hinj : Set.InjOn (pcTwo p r) S := fun i hi j hj h =>
    pcTwo_inj p r hne i (mem_range.mp (hS hi)) j (mem_range.mp (hS hj)) h
  have hprod : c = ∏ i∈S, pcTwo p r i := by
    unfold c V; exact prod_image hinj
  have hpV : ∀ s ∈ V, s.Prime := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact pcTwo_prime p r hp hr i (mem_range.mp (hS hi))
  have hcpos : 0<c := prod_pos (fun s hs => (hpV s hs).pos)
  have hform : ∀ l∈W, (out l).Prime ∧ n l = c * (out l)^ex l := by
    intro l hl
    obtain ⟨_,_,_,s,a,hs,ha,hm⟩ := mem_filter.mp hl
    have he : out l = s := by
      dsimp [out]
      rw [hm,Nat.mul_div_cancel_left _ hcpos,hs.pow_minFac (by omega)]
    refine ⟨he ▸ hs,?_⟩
    rw [show ex l = a from (by
      dsimp [ex]; rw [hm,Nat.mul_div_cancel_left _ hcpos,he,Nat.factorization_pow_self hs]),he,hm]
  have hVne : V.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hSne).image _
  have hbound := cap_card I n b hND V hpV hVne R W (filter_subset _ _) out ex
    (fun l hl => (hform l hl).1) (fun l hl => (hform l hl).2) (by
      intro l hl v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      have hi2 := mem_range.mp (hS hi)
      obtain ⟨_,hka,hkb,_⟩ := mem_filter.mp hl
      have hd : pcTwo p r i ∣ n l := by
        rw [(hform l hl).2]
        exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_image.mpr ⟨i,hi,rfl⟩)) _
      interval_cases i
      · have hh : digit b p l ∈ A := hka hd
        exact mem_image.mpr ⟨digit b p l, by simpa [R,pcTwo] using hh, digit_cast b p hp.pos l⟩
      · have hh : digit b r l ∈ B := hkb hd
        exact mem_image.mpr ⟨digit b r l, by simpa [R,pcTwo,hne.symm] using hh, digit_cast b r hr.pos l⟩)
  have hcard : ∏ v∈V, (R v).card = ∏ i∈S, (Rof A B i).card := by
    unfold V
    rw [prod_image hinj]
    apply prod_congr rfl
    intro i hi
    have hi2 := mem_range.mp (hS hi)
    have hcast (x : Finset ℕ) : (x.image (fun j : ℕ => (j:ℤ))).card = x.card :=
      card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h)
    interval_cases i <;> simp [R,Rof,pcTwo,hne.symm,hcast]
  rw [hcard] at hbound
  refine (presOf_card (pcTwo p r) 2 q K (twoN n p r) (twoI I n b p r A B) S
    (W.image out) hqinj ?_).trans hbound
  intro k hk
  obtain ⟨l,hl,hka,hkb,a,ha,hm⟩ := presTwo_witness I n b p r A B hp hr hne q K hqP hqinj hqcs
    hn hsmall hprimes S hSne k hk
  have hkK := mem_range.mp (presOf_sub _ _ _ _ _ _ _ hk)
  have hq := hqP k hkK
  rw [← hprod] at hm
  refine mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,hka,hkb,q k,a,hq,ha,hm⟩,?_⟩
  unfold out
  rw [hm,Nat.mul_div_cancel_left _ hcpos,hq.pow_minFac (by omega)]


end InstTwo
end NDCS



