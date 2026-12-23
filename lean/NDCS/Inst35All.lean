/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Construct the actual stages for the odd-side 3,5 cases and close the certificate.
-/
import NDCS.Inst35Grid

namespace NDCS
namespace Inst35

open Finset Assembly GridCase GridBridge GridRun GridCert Slice CaseInst InstOne

theorem all35 (D : Finset ℕ) (a b : ℕ → ℤ)
    (hP : ParityCtx D a b) (B : Finset ℕ) (hB : B ⊆ Rfive b)
    (r : ℕ) (hr : B.card = r) (hrpos : 0 < r)
    (weights : List ℕ) (caps : List (Option ℕ)) (hw : weights.length = 3) (T : List ℕ)
    (core : ℝ)
    (hmult : ∀ q K, Stages35 D q K → ∀ k < K, ∀ m : ℕ,
       (((D.erase 2).filter fun l => stg q K (half l) = some k ∧
          half l / q k ^ (half l).factorization (q k) = m).image tag35).card ≤
         if cS pc35 2 m = ∅ then 1 else multOf 2 weights (cS pc35 2 m))
    (hcap : ∀ q K, Stages35 D q K → ∀ i ∈ capIdx weights caps,
      (presOf pc35 2 q K half (D.erase 2) (pmask 2 i)).card ≤ (caps.getD i none).getD 0)
    (hcharge : ∀ q e K [∀ i, NeZero (q i ^ e i)] [∀ i, Nonempty (Rc35 (Rthree b) B i)],
      Stages35 D q K → coreMass (mCore (Rc35 (Rthree b) B) 2) (D.erase 2)
        (cls (Rc35 (Rthree b) B) pc35 (cres35 (Rthree b) B) 2 q e K half b) ≤ core/(2*r))
    (hnum : ∀ l₃ : List ℕ, L3OK l₃ → ∀ sel : ℕ → ℕ → Bool,
      (∀ i < 3, keep (ctables [2,r] weights caps) i = true →
        activeCount [5] sel i stagePrimes 3 ≤ (capSizes caps).getD i 0) →
      ∀ M, (core + GridChain.totalCost (ctables [2,r] weights caps) [5] T 3 sel M
        (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃))) / (2*r) ≤ 999/1000) : False := by
  classical
  let E := (D.erase 2).sup half
  let l₃ := l3Of E
  let st := stagesOf [5] T (qsOf l₃) 3
  let K := st.length
  let q : ℕ → ℕ := fun i => if i < K then sq st i else 2
  let P : ℕ → ℕ := fun i => stageP (q i)
  let t : ℕ → ℕ := fun i => if i < K then stt st i else 0
  let e : ℕ → ℕ := fun i => if q i < 17 then 1 else (D.erase 2).sup (fun l => (half l).factorization (q i))
  let R : ℕ → ℕ := fun i => if q i < 17 then 1 else e i
  have h₃ : L3OK l₃ := l3Of_ok E
  have hq : ∀ i < K, q i = sq st i := fun i hi => if_pos hi
  have hqP : ∀ i < K, (q i).Prime := by
    intro i hi
    rw [hq i hi]
    exact (qsOf_prime h₃ _ (sq_mem [5] T (qsOf l₃) 3 i hi).1).1
  have hq7 : ∀ i < K, 7 ≤ q i := by
    intro i hi
    have hs := sq_mem [5] T (qsOf l₃) 3 i hi
    have hp := qsOf_prime h₃ _ hs.1
    rw [hq i hi]
    have hge : 5 ≤ sq st i := hp.2
    have h5 : sq st i ≠ 5 := by simpa using hs.2
    have h6 : sq st i ≠ 6 := fun hh => by rw [hh] at hp; exact (by decide : ¬Nat.Prime 6) hp.1
    omega
  have hq2 : ∀ i, 2 ≤ q i := by
    intro i
    by_cases hi : i < K
    · exact (hqP i hi).two_le
    · simp [q, hi]
  letI : ∀ k, NeZero (q k ^ e k) := fun k => ⟨pow_ne_zero _ (by have := hq2 k; omega)⟩
  have hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k := by
    intro j hj k hk he
    rw [hq j hj, hq k hk] at he
    exact sq_inj [5] T (qsOf l₃) 3 (qsOf_sorted h₃).nodup j k hj hk he
  have hprimes : ∀ l ∈ D.erase 2, ∀ s ∈ (half l).primeFactors, s = 3 ∨ s = 5 ∨ ∃ i < K, q i = s := by
    intro l hl s hs
    by_cases h3 : s = 3
    · exact Or.inl h3
    by_cases h5 : s = 5
    · exact Or.inr (Or.inl h5)
    have hsP := (Nat.mem_primeFactors.1 hs).1
    have hsE : s ≤ E := (Nat.le_of_dvd (by have := (half_pos_of hP hl).2; omega) (Nat.dvd_of_mem_primeFactors hs)).trans (le_sup hl)
    have h2 : s ≠ 2 := fun h => (half_pos_of hP hl).1 (h ▸ Nat.dvd_of_mem_primeFactors hs)
    have h4 : s ≠ 4 := fun h => by rw [h] at hsP; exact (by decide : ¬Nat.Prime 4) hsP
    have hs5 : 5 ≤ s := by have := hsP.two_le; omega
    have hsqs := mem_qsOf_l3Of E hsP hs5 hsE
    obtain ⟨i, hi, he⟩ := exists_sq [5] T (qsOf l₃) 3 s hsqs (by simp [h5])
    exact Or.inr (Or.inr ⟨i, hi, (hq i hi).trans he⟩)
  have hS : Stages35 D q K := ⟨hqP,hqinj,(fun i hi => by have := hq7 i hi; omega),
    (fun i hi => by have := hq7 i hi; omega),hprimes⟩
  have hexp : ∀ l ∈ D.erase 2, ∀ k < K, (half l).factorization (q k) ≤ e k := by
    intro l hl k hk
    change (half l).factorization (q k) ≤ (if q k < 17 then 1 else
        (D.erase 2).sup (fun l => (half l).factorization (q k)))
    by_cases hs : q k < 17
    · rw [if_pos hs]
      have hp := hqP k hk
      have hg := hq7 k hk
      have hsmall : ∀ n : ℕ, 7 ≤ n → n < 17 → n.Prime → n=7 ∨ n=11 ∨ n=13 := by
        intro n hn hn' hp
        interval_cases n <;> norm_num at *
      have hp' := hsmall (q k) hg hs hp
      exact hexp_small35 hP hl hp'
    · rw [if_neg hs]
      exact Finset.le_sup (f := fun l => (half l).factorization (q k)) hl
  have hPe : ∀ i, P i = q i ∨ P i + 1 = q i := fun i => (stageP_eq (q i) (hq2 i)).1
  have hless : ∀ i, q i = P i → q i < 17 := fun i hi => (stageP_eq (q i) (hq2 i)).2 hi.symm
  have ht : ∀ i, t i ≤ P i := by
    intro i
    by_cases hi : i < K
    · change (if i < K then stt st i else 0) ≤ GridCert.stageP (if i < K then GridCase.sq st i else 2)
      rw [if_pos hi, if_pos hi]
      exact stt_le_one [5] T (qsOf l₃) 3 hi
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
  have hAn : (Rthree b).Nonempty := Finset.card_pos.mp (by rw [Rthree_card]; decide)
  have hBn : B.Nonempty := Finset.card_pos.mp (hr.symm ▸ hrpos)
  letI : ∀ i, Nonempty (Rc35 (Rthree b) B i) := Rc35_nonempty _ _ hAn hBn
  have h := cert35 (Rthree b) B q e K hP hS (Rthree_sub b) (hB.trans (Rfive_sub b)) P t R r weights caps hw
    hq2 hexp hPe ht hexp1 heR (hmult q K hS) (hcap q K hS) (Rthree_card b) hr T l₃ rfl hq
    (fun _ _ => rfl) (fun i hi => if_pos hi) (fun i _ => hR1 i) core (999/1000)
    (hcharge q e K hS) (hnum l₃ h₃)
  norm_num at h

end Inst35
end NDCS


