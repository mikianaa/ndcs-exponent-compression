import NDCS.ListTwoPoly

namespace NDCS.ListInst
open Finset GridCase GridBridge CaseInst Slice
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

noncomputable def twoCost (q e P t R : ℕ→ℕ) (c d k : ℕ) : ℝ :=
  Ex (hybLaw q e R (aq q (deltaS P t)) (fun i=>decide (i=c∨i=d)))
    (hybB e R (fun i=>decide (i=c∨i=d))) (hybVal (fun i=>decide (i=c∨i=d))) k
    (fun v=>phi (P k) (t k) (twoEnv c d k v)) (fun _=>1)

theorem two_stage_env (I : Finset ℕ) (tag : ℕ→Fin 4) (n : ℕ→ℕ) (q e P t R : ℕ→ℕ) (K c d k : ℕ)
    (hc : c<K) (hd : d<K) (hcd : c≠d) (hqc : (q c).Prime) (hqd : (q d).Prime) (hn : ∀ l∈I,n l≠0)
    (hA : ∀ l∈I,tag l=1→q c∣n l) (hB : ∀ l∈I,tag l=2→q d∣n l)
    (hC : ∀ l∈I,tag l=3→q c∣n l∧q d∣n l)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) :
    hybridStageCost q e P t R (fun i=>decide (i=c∨i=d))
      (supportWeight (listKeys I tag n q K k) (range k)) k ≤ twoCost q e P t R c d k := by
  unfold hybridStageCost twoCost
  apply Ex_mono_pt
  · intro i b _; exact hybLaw_nonneg q e P t R _ hq hp ht i b
  · intro β _
    apply phi_mono _ _ (den_pos _ _ (hp k) (ht k))
    rw [← twoPoly_eq c d k _ hcd]
    apply listPoly_le_weight
    · intro S hS
      exact supportWeight_two_le I tag n q K c d k S hc hd hqc hqd hn hA hB hC
    · intro i hi
      rw [fillv_lt _ _ _ _ hi]
      unfold hybVal
      split_ifs
      · have : (0:ℝ)≤β i := Nat.cast_nonneg _
        linarith
      · exact one_le_pow₀ (by norm_num)

theorem two_criterion_env (I : Finset ℕ) (tag : ℕ→Fin 4) (n : ℕ→ℕ) (b : ℕ→ℤ)
    (q e P t R : ℕ→ℕ) [∀ k,NeZero (q k^e k)] (K c d : ℕ)
    (hc : c<K) (hd : d<K) (hcd : c≠d)
    (hcov : CoversFam I n b) (hn : ∀ l∈I,1<n l)
    (hq : ∀ i,2≤q i) (hqp : ∀ i<K,(q i).Prime)
    (hqinj : ∀ i<K,∀ j<K,q i=q j→i=j)
    (hexp : ∀ l∈I,∀ i<K,(n l).factorization (q i)≤e i)
    (htag : ∀ l∈I,∀ l'∈I,tag l=tag l'→n l=n l'→l=l')
    (hP : ∀ i,P i=q i∨P i+1=q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i)
    (he1 : ∀ i,q i=P i→e i≤1) (hR : ∀ i,e i+1≤2^R i)
    (hprimes : ∀ l∈I,∀ p∈(n l).primeFactors,∃ i<K,q i=p)
    (hA : ∀ l∈I,tag l=1→q c∣n l) (hB : ∀ l∈I,tag l=2→q d∣n l)
    (hC : ∀ l∈I,tag l=3→q c∣n l∧q d∣n l) :
    1≤∑ k∈range K,twoCost q e P t R c d k := by
  have hh := actual_list_criterion_hybrid I n b tag q e K P t R (fun i=>decide (i=c∨i=d))
    hcov hn hq hqp hqinj hexp htag hP ht he1 hR hprimes
  exact hh.trans (sum_le_sum fun k _=>two_stage_env I tag n q e P t R K c d k hc hd hcd (hqp c hc) (hqp d hd)
    (fun l hl=>by have := hn l hl;omega) hA hB hC hq hp ht)

end NDCS.ListInst

