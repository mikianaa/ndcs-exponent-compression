import NDCS.ListKeys
import NDCS.CaseInstCount

namespace NDCS.CaseInst
open Finset GridCase
set_option maxHeartbeats 3000000
variable {ι τ : Type*} [Fintype τ] [DecidableEq τ]

open Classical in
noncomputable def listKeys (I : Finset ι) (tag : ι → τ) (n : ι → ℕ)
    (q : ℕ → ℕ) (K k : ℕ) : Finset (τ × (ℕ → ℕ)) :=
  (I.filter fun l => stg q K (n l) = some k).image
    (fun l => (tag l, fun i => if i < k then (n l).factorization (q i) else 0))

theorem listKeys_zero (I : Finset ι) (tag : ι → τ) (n : ι → ℕ)
    (q : ℕ → ℕ) (K k : ℕ) :
    ∀ z ∈ listKeys I tag n q K k, ∀ i ∉ range k, z.2 i = 0 := by
  classical
  intro z hz i hi
  obtain ⟨l,_,rfl⟩ := mem_image.1 hz
  simp [show ¬ i < k from fun h => hi (mem_range.2 h)]

open Classical in
theorem actual_list_count (I : Finset ι) (tag : ι → τ) (n : ι → ℕ)
    (q : ℕ → ℕ) (K k : ℕ) (β : ℕ → ℕ)
    (hn : ∀ l ∈ I, n l ≠ 0)
    (hqinj : ∀ i < K, ∀ j < K, q i = q j → i = j)
    (hprimes : ∀ l ∈ I, ∀ p ∈ (n l).primeFactors, ∃ i < K, q i = p) :
    ((((I.filter fun l => stg q K (n l) = some k).filter fun l =>
        ∀ i < k, (n l).factorization (q i) ≤ β i).image (keyOf q K tag n)).card : ℝ) ≤
      listPoly (supportWeight (listKeys I tag n q K k) (range k)) (range k) (fun i => 1 + (β i : ℝ)) := by
  let s := (I.filter fun l => stg q K (n l) = some k).filter fun l =>
    ∀ i < k, (n l).factorization (q i) ≤ β i
  let A := listKeys I tag n q K k
  let f : τ × ℕ → τ × (ℕ → ℕ) := fun z =>
    (z.1, fun i => if i < k then z.2.factorization (q i) else 0)
  have hmem : ∀ l ∈ s, l ∈ I ∧ stg q K (n l) = some k ∧
      ∀ i < k, (n l).factorization (q i) ≤ β i := by
    intro l hl
    exact ⟨(mem_filter.1 (mem_filter.1 hl).1).1, (mem_filter.1 (mem_filter.1 hl).1).2, (mem_filter.1 hl).2⟩
  have hf : ∀ l ∈ s, f (keyOf q K tag n l) =
      (tag l, fun i => if i < k then (n l).factorization (q i) else 0) := by
    intro l hl
    have hs := (hmem l hl).2.1
    have hk := (stg_spec q K hs).1
    rw [keyOf_of_stage q K tag n hs]
    unfold f
    apply Prod.ext
    · rfl
    funext i
    simp only
    split_ifs with hi
    · exact fact_ordCompl_ne _ (fun he => by have := hqinj i (by omega) k hk he; omega)
    · rfl
  have hc : (s.image (keyOf q K tag n)).card ≤
      (A.filter fun z => ∀ i ∈ range k, z.2 i ≤ β i).card := by
    apply card_le_card_of_injOn f
    · intro z hz
      obtain ⟨l,hl,rfl⟩ := mem_image.1 (mem_coe.1 hz)
      rw [hf l hl]
      refine mem_coe.2 (mem_filter.2 ⟨?_,?_⟩)
      · exact mem_image.2 ⟨l,mem_filter.2 ⟨(hmem l hl).1,(hmem l hl).2.1⟩,rfl⟩
      · intro i hi
        simpa [mem_range.1 hi] using (hmem l hl).2.2 i (mem_range.1 hi)
    · intro z hz z' hz' he
      obtain ⟨l,hl,rfl⟩ := mem_image.1 (mem_coe.1 hz)
      obtain ⟨l',hl',rfl⟩ := mem_image.1 (mem_coe.1 hz')
      rw [hf l hl,hf l' hl'] at he
      have hs := (hmem l hl).2.1
      have hs' := (hmem l' hl').2.1
      rw [keyOf_of_stage q K tag n hs, keyOf_of_stage q K tag n hs']
      have htag : tag l = tag l' := congrArg (fun z : τ × (ℕ → ℕ) => z.1) he
      refine Prod.ext htag ?_
      apply ordCompl_eq_of (fun _ => 0) 0 n I hn (by simp) (by simp)
        (fun l hl p hp => Or.inr (hprimes l hl p hp)) (hmem l hl).1 (hmem l' hl').1 hs hs'
      · simp [cS]
      · intro i hi
        have hh := congrFun (congrArg Prod.snd he) i
        simpa [hi] using hh
  rw [listPoly_nat]
  exact_mod_cast hc.trans (tagged_keys_count A (range k) β (listKeys_zero I tag n q K k))

end NDCS.CaseInst

