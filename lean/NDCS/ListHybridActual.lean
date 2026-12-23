import NDCS.ListTripled
import NDCS.GridCaseHybrid

namespace NDCS.CaseInst
open Finset Slice GridCase
set_option maxHeartbeats 3000000
variable {ι : Type*}

noncomputable def hybridStageCost (q e P t R : ℕ→ℕ) (keep : ℕ→Bool) (w : Finset ℕ→ℕ) (k : ℕ) : ℝ :=
  Ex (hybLaw q e R (aq q (deltaS P t)) keep) (hybB e R keep) (hybVal keep) k
    (fun v=>phi (P k) (t k) (listPoly w (range k) v)) (fun _=>1)

theorem actual_list_criterion_hybrid (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (tag : ι → Fin 4)
    (q e : ℕ → ℕ) [∀ k, NeZero (q k ^ e k)] (K : ℕ) (P t R : ℕ → ℕ) (keep : ℕ→Bool)
    (hcov : CoversFam I n b) (hn : ∀ l ∈ I, 1 < n l)
    (hq2 : ∀ k, 2 ≤ q k) (hqP : ∀ k < K, (q k).Prime)
    (hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k)
    (hexp : ∀ l ∈ I, ∀ k < K, (n l).factorization (q k) ≤ e k)
    (htag : ∀ l ∈ I, ∀ l' ∈ I, tag l = tag l' → n l = n l' → l = l')
    (hP : ∀ i, P i = q i ∨ P i + 1 = q i) (ht : ∀ i, t i ≤ P i)
    (hexp1 : ∀ i, q i = P i → e i ≤ 1) (hR : ∀ i, e i + 1 ≤ 2 ^ R i)
    (hprimes : ∀ l ∈ I, ∀ p ∈ (n l).primeFactors, ∃ i < K, q i = p) :
    1 ≤ ∑ k ∈ range K, hybridStageCost q e P t R keep
      (supportWeight (listKeys I tag n q K k) (range k)) k := by
  classical
  let Rc : ℕ → Type := fun _ => Unit
  let pc : ℕ → ℕ := fun _ => 2
  let cres : (i : ℕ) → Rc i → ℕ := fun _ _ => 0
  let C := cls Rc pc cres 0 q e K n b
  let w := fun k => supportWeight (listKeys I tag n q K k) (range k)
  have hn0 : ∀ l ∈ I, n l ≠ 0 := fun l hl => by have := hn l hl; omega
  have hcount := actual_list_count I tag n q K
  have hg := gridHyp_of Rc pc cres 0 q e K n b tag I P t R {∅} (fun _=>3)
    hcov hn0 (by simp) (by simp) (by simp) hq2 hqP hqinj (by simp) hexp htag hP ht hexp1 hR
    (by simp) ?_
  rotate_left
  · intro k hk βc β _
    have h := hcount k β hn0 hqinj hprimes
    simp only [cls, cpart, range_zero, filter_empty, notMem_empty, IsEmpty.forall_iff, implies_true, and_true] at *
    refine h.trans ?_
    rw [listPoly_nat]
    have hsum : (∑ T ∈ (range k).powerset, w k T * ∏ i ∈ T, β i) ≤
        4 * ∏ i ∈ range k, (1 + β i) := by
      rw [Finset.prod_one_add, mul_sum]
      exact sum_le_sum fun T _ => Nat.mul_le_mul_right _ (by
        have := supportWeight_le (listKeys I tag n q K k) (range k) T
        simpa [w] using this)
    change (↑(∑ T ∈ (range k).powerset, w k T * ∏ i ∈ T, β i) : ℝ) ≤ _
    have hx : (↑(∑ T ∈ (range k).powerset, w k T * ∏ i ∈ T, β i) : ℝ) ≤
        (4 : ℝ) * ∏ i ∈ range k, (1 + (β i : ℝ)) := by exact_mod_cast hsum
    simpa [Hr, show (1 : ℝ) + 3 = 4 by norm_num] using hx
  have hzero : ∀ l ∈ I, (C l).stage ≠ none := by
    intro l hl
    have hne := Nat.exists_prime_and_dvd (show n l ≠ 1 by have := hn l hl; omega)
    obtain ⟨p,hp,hpd⟩ := hne
    have hpf : p ∈ (n l).primeFactors := Nat.mem_primeFactors.2 ⟨hp,hpd,hn0 l hl⟩
    obtain ⟨i,hi,he⟩ := hprimes l hl p hpf
    have hsome : ∃ j < K, q j ∣ n l := ⟨i,hi,he.symm ▸ hpd⟩
    simp [C, cls, stg, hsome]
  have hcm : coreMass (mCore Rc 0) I C = 0 := by
    unfold coreMass
    apply sum_eq_zero
    intro ω _
    have hc : ¬ coreCov I C ω := by
      intro hc
      obtain ⟨l,hl,hs,_⟩ := hc
      exact hzero l hl hs
    rw [if_neg hc]
  have hc := slice_criterion_pow (mCore Rc 0) (mCore_nonneg Rc 0) (mCore_sum Rc 0)
    (deltaS P t) hg.delta_lt I C K hg.stage_lt hg.covers q e (fun i => by have := hq2 i; omega)
    hg.card_Y hg.one_le_qδ hg.prefix_ok
  rw [hcm, zero_add] at hc
  refine hc.trans (sum_le_sum fun k hk => ?_)
  have hs := stage_le_hybrid hg k keep (fun _ v => phi (P k) (t k) (listPoly (w k) (range k) v))
    (by intros; rfl)
    (fun Ic v v' he => by dsimp only; rw [listPoly_congr _ _ _ _ fun i hi => he i (mem_range.1 hi)])
    (fun Ic _ i v hv => listPoly_chord _ _ _ _ (hg.d_pos k) i v (fun j => (hv j).1) _)
    (fun βc β _ => by
      apply phi_mono _ _ (hg.d_pos k)
      have hh := hcount k β hn0 hqinj hprimes
      simpa [cls,cpart] using hh)
  exact hs


end NDCS.CaseInst

namespace NDCS.ListInst
open Finset GridCase GridBridge CaseInst ListMath
set_option maxHeartbeats 3000000

theorem aq_bound (q P t : ℕ→ℕ) (i : ℕ) (hq : 2≤q i) (hp : 1≤P i) (ht : t i≤P i) :
    0≤Slice.aq q (deltaS P t) i ∧ Slice.aq q (deltaS P t) i≤1 := by
  obtain ⟨hq',hd,hx⟩ := fullLaw_ok q P t i hp ht hq
  rw [aq_eq q P t i hp ht (by omega)]
  exact ⟨(lawPt_params _ _ _ hq' hd hx).1,(lawPt_params _ _ _ hq' hd hx).2.1⟩

theorem hybridStage_le_dyadic (q e P t R : ℕ→ℕ) (keep : ℕ→Bool) (w : Finset ℕ→ℕ) (k : ℕ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) (hR : ∀ i,e i+1≤2^R i) :
    hybridStageCost q e P t R keep w k≤listStageCost q P t R w k := by
  unfold hybridStageCost listStageCost
  exact hybrid_majorize_vector q e R (Slice.aq q (deltaS P t)) keep _ k hq
    (fun i=>(aq_bound q P t i (hq i) (hp i) (ht i)).1)
    (fun i=>(aq_bound q P t i (hq i) (hp i) (ht i)).2) hR
    (fun i v hv=>listPoly_chord _ _ _ _ (den_pos _ _ (hp k) (ht k)) i v (fun j=>(hv j).1) _)

end NDCS.ListInst

