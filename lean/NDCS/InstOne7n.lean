/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Uncapped one-centre grid with an additional previously removed prime.
-/
import NDCS.InstOneGrid
import NDCS.Inst35bFamily

namespace NDCS
namespace InstOne

open Finset GridCase GridBridge GridRun GridCert Slice CaseInst

variable {ι τ : Type*} [DecidableEq τ]

theorem one_uncapped7n (I : Finset ι) (n : ι→ℕ) (b : ι→ℤ) (tag : ι→τ)
    (Rset : Finset ℕ) [Nonempty {x // x ∈ Rset}]
    (hr : Rset.card=3) (hRsub : Rset⊆range 7)
    (hcov : CoversFam I n b) (hn : ∀ l∈I,1<n l)
    (hsmall : ∀ l∈I, ∀ s,s.Prime→s<17→(n l).factorization s≤1)
    (hfac7 : ∀ l∈I, ∀ s∈(n l).primeFactors,7≤s)
    (hcore0 : ∀ l∈I,n l=7→digit b 7 l∉Rset)
    (htag : ∀ l∈I,∀ l'∈I,tag l=tag l'→n l=n l'→l=l')
    (t₀ : τ) (Tset : Finset τ) (hT : Tset.card≤4)
    (hbase : ∀ l∈I,¬7∣n l→tag l=t₀)
    (htags : ∀ l∈I,7∣n l→tag l∈Tset) :
    False := by
  classical
  let p := 7
  let T := schedPlain
  let skip := [5,7]
  let E := I.sup n
  let l₃ := l3Of E
  let st := stagesOf skip T (qsOf l₃) 3
  let K := st.length
  let q : ℕ → ℕ := fun i => if i < K then sq st i else 2
  let P : ℕ → ℕ := fun i => stageP (q i)
  let t : ℕ → ℕ := fun i => if i < K then stt st i else 0
  let e : ℕ → ℕ := fun i => if q i < 17 then 1 else I.sup (fun l => (n l).factorization (q i))
  let R : ℕ → ℕ := fun i => if q i < 17 then 1 else e i
  have h₃ : L3OK l₃ := l3Of_ok E
  have hp : p.Prime := by decide
  have hq : ∀ i < K, q i = sq st i := fun i hi => if_pos hi
  have hqP : ∀ i < K, (q i).Prime := by
    intro i hi
    rw [hq i hi]
    exact (qsOf_prime h₃ _ (sq_mem skip T (qsOf l₃) 3 i hi).1).1
  have hq2 : ∀ i, 2 ≤ q i := by
    intro i
    by_cases hi : i < K
    · exact (hqP i hi).two_le
    · simp [q, hi]
  letI : ∀ k, NeZero (q k ^ e k) := fun k => ⟨pow_ne_zero _ (by have := hq2 k; omega)⟩
  have hqcs : ∀ i < K, q i ≠ p := by
    intro i hi
    rw [hq i hi]
    have hs := (sq_mem skip T (qsOf l₃) 3 i hi).2
    simp [skip,p] at hs ⊢
    exact hs.2
  have hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k := by
    intro j hj k hk he
    rw [hq j hj, hq k hk] at he
    exact sq_inj skip T (qsOf l₃) 3 (qsOf_sorted h₃).nodup j k hj hk he
  have hprimes : ∀ l ∈ I, ∀ s ∈ (n l).primeFactors, s = p ∨ ∃ i < K, q i = s := by
    intro l hl s hs
    by_cases hsp : s = p
    · exact Or.inl hsp
    have hsP := (Nat.mem_primeFactors.1 hs).1
    have hsE : s ≤ E := (Nat.le_of_dvd (by have := hn l hl; omega)
      (Nat.dvd_of_mem_primeFactors hs)).trans (le_sup hl)
    have hs7 := hfac7 l hl s hs
    have hs5 : 5≤s := by omega
    have hsqs := mem_qsOf_l3Of E hsP hs5 hsE
    obtain ⟨i, hi, he⟩ := exists_sq skip T (qsOf l₃) 3 s hsqs (by simp [skip,p] at *; omega)
    exact Or.inr ⟨i, hi, (hq i hi).trans he⟩
  have hexp : ∀ l ∈ I, ∀ k < K, (n l).factorization (q k) ≤ e k := by
    intro l hl k hk
    change (n l).factorization (q k) ≤ (if q k < 17 then 1 else I.sup (fun l => (n l).factorization (q k)))
    by_cases hs : q k < 17
    · rw [if_pos hs]; exact hsmall l hl (q k) (hqP k hk) hs
    · rw [if_neg hs]; exact Finset.le_sup (f := fun l => (n l).factorization (q k)) hl
  have hP : ∀ i, P i = q i ∨ P i + 1 = q i := fun i => (stageP_eq (q i) (hq2 i)).1
  have hless : ∀ i, q i = P i → q i < 17 := fun i hi => (stageP_eq (q i) (hq2 i)).2 hi.symm
  have ht : ∀ i, t i ≤ P i := by
    intro i
    by_cases hi : i < K
    · change (if i < K then stt st i else 0) ≤ GridCert.stageP (if i < K then GridCase.sq st i else 2)
      rw [if_pos hi, if_pos hi]
      exact stt_le_one skip T (qsOf l₃) 3 hi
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
  have hcsmall : ∀ l ∈ I, (n l).factorization p ≤ 1 := fun l hl => hsmall l hl p hp (by decide)
  have hg := norm_gridHyp I n b tag p Rset q e K P t R (multOf 1 [4])
    hp hRsub hcov hn hcsmall hprimes hq2 hqP hqinj hqcs hexp htag hP ht hexp1 heR
    4 (one_mult 4) t₀ Tset hT (fun l hl _ hd=>hbase l hl hd) (fun l hl _ hd=>htags l hl hd)
  let J := nI I n b p Rset
  let N := nN n p
  let C := nB b
  let tg := nTag tag
  have hgc := gridCapHyp_of (RcT Rset) (fun _=>p) (cresT Rset) 1 q e K N C tg J
      (∅ : Finset (Finset ℕ)) (fun _=>∅) (fun _=>0) hg (empty_subset _)
      (by simp) (by simp) (by
        intro k hk βc β hβc
        simpa [Rcap] using hg.count k hk βc β hβc)
  have hcm := coreMass_norm p Rset q e K I n b hp hRsub hn hcsmall hprimes hcore0
  have hk : K= (stagesOf skip T (qsOf l₃) 3).length := rfl
  have hrs : ∀ i < [3].length, Fintype.card (RcT Rset i) = ([3]:List ℕ).getD i 0 := by
    intro i hi
    have hi0 : i=0 := by simpa using hi
    subst i
    simpa [RcT] using hr
  have hgc' : GridCapHyp (RcT Rset) (Yq q e) 1 K J
      (cls (RcT Rset) (fun _=>p) (cresT Rset) 1 q e K N C) q e P t R
      (keyOf q K tg N) (Acore (RcT Rset) (fun _=>p) (cresT Rset) N C) (cpart (fun _=>p) 1 N)
      (partsOf 1 1) (multOf 1 [4]) (KcOf 1 [4] [none]) (fun _=>∅) (fun _=>0) := by
    rw [one_parts,show KcOf 1 [4] [none]=∅ by decide]; exact hgc
  have hh := grid_cap_bridge [3] [4] [none] hgc' (by decide) hrs skip T (qsOf l₃) 3 hk
    hq (fun _ _=>rfl) (fun i hi=>if_pos hi) (fun i _=>hR1 i) (999/1000) 0 (fun M _=>by
      have hnum := GridChain.total_bound_7n (selOf 1 (fun _=>∅) skip (qsOf l₃) 3)
        (by
          intro i hi hkeep
          have hi0 : i=0 := by omega
          subst i
          have hf : keep (ctables [3] [4] [none]) 0 = false := by decide
          exact False.elim (Bool.false_ne_true (hf.symm.trans hkeep))) l₃ h₃.1 h₃.2 M
      rw [show normR [3] [3].length = 3 by simp [normR]]
      push_cast
      unfold GridChain.totalCost at hnum
      rw [zero_add] at hnum
      exact hnum.trans (by norm_num))
  change 1≤coreMass (mCore (RcT Rset) 1) J (cls (RcT Rset) (fun _=>p) (cresT Rset) 1 q e K N C) + (999/1000) at hh
  change _ = 0 at hcm
  rw [hcm] at hh
  norm_num at hh

end InstOne
end NDCS



