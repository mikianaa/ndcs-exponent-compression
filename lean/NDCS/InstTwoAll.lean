/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Instantiate two-centre grid stage parameters and actual routed slices.
-/
import NDCS.InstTwoCert

namespace NDCS
namespace InstTwo

open Finset Assembly GridCase GridBridge GridRun GridCert Slice CaseInst InstOne Inst35

variable {ι τ : Type*} [DecidableEq τ]

theorem allTwo (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (tag : ι → τ)
    (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p≠r)
    (hp17 : p<17) (hr17 : r<17)
    (r1 r2 : ℕ) (hr1 : 0<r1) (hr2 : 0<r2)
    (hc1 : (I.filter (fun l=>n l=p)).card+r1≤p)
    (hc2 : (I.filter (fun l=>n l=r)).card+r2≤r)
    (hc12 : (I.filter (fun l=>n l=p*r)).card≤4)
    (hcov : CoversFam I n b) (hND : IsNDFam I n b) (hn : ∀ l∈I, 1<n l)
    (htag : ∀ l∈I, ∀ l'∈I, tag l=tag l' → n l=n l' → l=l')
    (hge : ∀ l∈I, ∀ s∈(n l).primeFactors, 5≤s)
    (hsmall : ∀ l∈I, ∀ s, s.Prime → s<17 → (n l).factorization s≤1)
    (caps : List (Option ℕ)) (T : List ℕ)
    (hmult : ∀ q K, (∀ i<K, q i≠p ∧ q i≠r) → ∀ k < K, ∀ m : ℕ,
      ((I.filter fun l => stg q K (n l) = some k ∧
        n l / q k ^ (n l).factorization (q k) = m).image tag).card ≤
          if cS (pcTwo p r) 2 m = ∅ then 1 else multOf 2 [2,2,4] (cS (pcTwo p r) 2 m))
    (hcap : ∀ i ∈ capIdx [2,2,4] caps,
       (∏ j∈pmask 2 i, if j=0 then r1 else r2) ≤ (caps.getD i none).getD 0)
    (hnum : ∀ l₃ : List ℕ, L3OK l₃ → ∀ sel : ℕ → ℕ → Bool,
      (∀ i < 3, keep (ctables [r1,r2] [2,2,4] caps) i = true →
        activeCount [p,r] sel i stagePrimes 3 ≤ (capSizes caps).getD i 0) →
      ∀ M, (4 + GridChain.totalCost (ctables [r1,r2] [2,2,4] caps) [p,r] T 3 sel M
        (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃))) / (r1*r2) ≤ 999/1000) : False := by
  classical
  obtain ⟨A,hAr,hA,hp0⟩ := choose_digits I n b p r1 hp.pos hc1
  obtain ⟨B,hBr,hB,hr0⟩ := choose_digits I n b r r2 hr.pos hc2
  letI : ∀ i, Nonempty (Rc35 A B i) := Rc35_nonempty _ _
    (Finset.card_pos.mp (hAr.symm ▸ hr1)) (Finset.card_pos.mp (hBr.symm ▸ hr2))
  let E := I.sup n
  let l₃ := l3Of E
  let st := stagesOf [p,r] T (qsOf l₃) 3
  let K := st.length
  let q : ℕ → ℕ := fun i => if i < K then sq st i else 2
  let P : ℕ → ℕ := fun i => stageP (q i)
  let t : ℕ → ℕ := fun i => if i < K then stt st i else 0
  let e : ℕ → ℕ := fun i => if q i < 17 then 1 else I.sup (fun l => (n l).factorization (q i))
  let R : ℕ → ℕ := fun i => if q i < 17 then 1 else e i
  have h₃ : L3OK l₃ := l3Of_ok E
  have hq : ∀ i < K, q i = sq st i := fun i hi => if_pos hi
  have hqP : ∀ i < K, (q i).Prime := by
    intro i hi
    rw [hq i hi]
    exact (qsOf_prime h₃ _ (sq_mem [p,r] T (qsOf l₃) 3 i hi).1).1
  have hqcs : ∀ i<K, q i≠p ∧ q i≠r := by
    intro i hi
    have h := (sq_mem [p,r] T (qsOf l₃) 3 i hi).2
    rw [hq i hi]
    simpa using h
  have hq2 : ∀ i, 2 ≤ q i := by
    intro i
    by_cases hi : i < K
    · exact (hqP i hi).two_le
    · simp [q, hi]
  letI : ∀ k, NeZero (q k ^ e k) := fun k => ⟨pow_ne_zero _ (by have := hq2 k; omega)⟩
  have hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k := by
    intro j hj k hk he
    rw [hq j hj, hq k hk] at he
    exact sq_inj [p,r] T (qsOf l₃) 3 (qsOf_sorted h₃).nodup j k hj hk he
  have hprimes : ∀ l∈I, ∀ s∈(n l).primeFactors, s=p ∨ s=r ∨ ∃ i<K, q i=s := by
    intro l hl s hs
    by_cases h1 : s=p
    · exact Or.inl h1
    by_cases h2 : s=r
    · exact Or.inr (Or.inl h2)
    have hsP := (Nat.mem_primeFactors.1 hs).1
    have hsE : s ≤ E := (Nat.le_of_dvd (by have := hn l hl; omega) (Nat.dvd_of_mem_primeFactors hs)).trans (le_sup hl)
    have hsqs := mem_qsOf_l3Of E hsP (hge l hl s hs) hsE
    obtain ⟨i, hi, he⟩ := exists_sq [p,r] T (qsOf l₃) 3 s hsqs (by simp [h1,h2])
    exact Or.inr (Or.inr ⟨i, hi, (hq i hi).trans he⟩)
  have hexp : ∀ l ∈ I, ∀ k < K, (n l).factorization (q k) ≤ e k := by
    intro l hl k hk
    change (n l).factorization (q k) ≤ (if q k < 17 then 1 else I.sup (fun l => (n l).factorization (q k)))
    by_cases hs : q k < 17
    · rw [if_pos hs]; exact hsmall l hl _ (hqP k hk) hs
    · rw [if_neg hs]; exact Finset.le_sup (f := fun l => (n l).factorization (q k)) hl
  have hPe : ∀ i, P i = q i ∨ P i + 1 = q i := fun i => (stageP_eq (q i) (hq2 i)).1
  have hless : ∀ i, q i = P i → q i < 17 := fun i hi => (stageP_eq (q i) (hq2 i)).2 hi.symm
  have ht : ∀ i, t i ≤ P i := by
    intro i
    by_cases hi : i < K
    · change (if i < K then stt st i else 0) ≤ GridCert.stageP (if i < K then GridCase.sq st i else 2)
      rw [if_pos hi, if_pos hi]
      exact stt_le_one [p,r] T (qsOf l₃) 3 hi
    · change (if i < K then stt st i else 0) ≤ P i
      rw [if_neg hi]; exact Nat.zero_le _
  have hexp1 : ∀ i, q i = P i → e i ≤ 1 := fun i hi => by simp [e, hless i hi]
  have hR1 : ∀ i, q i = P i → R i = 1 := fun i hi => if_pos (hless i hi)
  have heR : ∀ i, e i + 1 ≤ 2 ^ R i := by
    intro i
    by_cases hi : q i < 17
    · simp [e, R, hi]
    · rw [show R i = e i from if_neg hi]
      exact Nat.lt_two_pow_self
  have h := certTwo I n b tag p r A B hp hr hne hA hB q e K P t R caps hcov hND hn hq2 hqP
    hqinj hqcs hexp htag hPe ht hexp1 heR
    (fun l hl => ⟨hsmall l hl p hp hp17,hsmall l hl r hr hr17⟩) hprimes (hmult q K hqcs)
    hp0 hr0 hc12 r1 r2 hAr hBr
    (by
      intro i hi
      refine le_trans (le_of_eq (prod_congr rfl ?_)) (hcap i hi)
      intro j hj; by_cases h : j=0 <;> simp [Rof,h,hAr,hBr])
    [p,r] T l₃ rfl hq (fun _ _ => rfl) (fun i hi => if_pos hi)
    (fun i _ => hR1 i) (999/1000) (hnum l₃ h₃)
  norm_num at h

end InstTwo
end NDCS


