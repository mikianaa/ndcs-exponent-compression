import NDCS.ListMixed7Delete

namespace NDCS.ListInst
open Finset GridCase GridBridge CaseInst Slice InstOne
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem supportAtTag_factors (I : Finset ℕ) (tag : ℕ→Fin 4) (n q : ℕ→ℕ) (K k : ℕ)
    (S : Finset ℕ) (u : Fin 4) (hn : ∀ l∈I,n l≠0)
    (hq : ∀ i<K,(q i).Prime)
    (hprimes : ∀ l∈I,∀ p∈(n l).primeFactors,∃ i<K,q i=p)
    (hw : supportAtTag I tag n q K k S u≠0) :
    ∃ l∈I,tag l=u ∧ (n l).primeFactors=insert (q k) (S.image q) := by
  classical
  unfold supportAtTag at hw
  split_ifs at hw with h
  · obtain ⟨e,he,hS⟩ := h
    obtain ⟨l,hl,heq⟩ := mem_image.1 he
    obtain ⟨hlI,hst⟩ := mem_filter.1 hl
    obtain ⟨hk,hqk⟩ := stg_spec q K hst
    have hdr : tag l=u := congrArg Prod.fst heq
    have hf : (fun i=>if i<k then (n l).factorization (q i) else 0)=e := congrArg Prod.snd heq
    refine ⟨l,hlI,hdr,?_⟩
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,he⟩ := hprimes l hlI p hp
      have hpd : q i∣n l := he ▸ Nat.dvd_of_mem_primeFactors hp
      have hik := stg_max q K hst hi hpd
      rcases eq_or_lt_of_le hik with h|h
      · rw [← he, h]; simp
      · apply mem_insert_of_mem
        refine mem_image.2 ⟨i,?_,he⟩
        rw [← hS,mem_filter,← hf]
        refine ⟨mem_range.2 h,?_⟩
        simp only [if_pos h]
        have hh := (hq i hi).dvd_iff_one_le_factorization (hn l hlI) |>.1 hpd
        omega
    · intro hp
      rcases mem_insert.1 hp with rfl|hp
      · exact Nat.mem_primeFactors.2 ⟨hq k hk,hqk,hn l hlI⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.1 hp
        rw [← hS,mem_filter,← hf] at hi
        obtain ⟨hi,hf⟩ := hi
        have hi' := mem_range.1 hi
        simp only [if_pos hi'] at hf
        exact Nat.mem_primeFactors.2 ⟨hq i (by omega),(hq i (by omega)).dvd_iff_one_le_factorization (hn l hlI) |>.2 (by omega),hn l hlI⟩
  · contradiction

theorem supportAtTag_pair_absent (I : Finset ℕ) (tag : ℕ→Fin 4) (n q : ℕ→ℕ) (K c k : ℕ)
    (u : Fin 4) (hc : c<K) (hk : k<K) (hck : c<k) (hq : ∀ i<K,(q i).Prime)
    (hqinj : ∀ i<K,∀ j<K,q i=q j→i=j)
    (hn : ∀ l∈I,n l≠0) (hprimes : ∀ l∈I,∀ p∈(n l).primeFactors,∃ i<K,q i=p)
    (he : ∀ l∈I,(n l).factorization (q c)≤1)
    (habs : q k∉allPairPrimes I n (q c)) :
    supportAtTag I tag n q K k {c} u=0 := by
  classical
  by_contra hh
  obtain ⟨l,hl,_,hS⟩ := supportAtTag_factors I tag n q K k {c} u hn hq hprimes hh
  have hS' : (n l).primeFactors={q c,q k} := by
    simpa [Finset.image_singleton,pair_comm] using hS
  have hne : q c≠q k := fun he=>by have := hqinj c hc k hk he;omega
  obtain ⟨ha,hform⟩ := pair_form_of_support (n l) (q c) (q k) (hn l hl) (hq c hc) (hq k hk) hne hS' (he l hl)
  apply habs
  exact mem_image.2 ⟨l,mem_filter.2 ⟨hl,q k,(n l).factorization (q k),hq k hk,hne.symm,ha,hform⟩,
    pairOut_eq n (q c) (hq c hc).pos l (q k) _ (hq k hk) ha hform⟩

theorem supportAtTag_sat_absent (I : Finset ℕ) (tag : ℕ→Fin 4) (n q : ℕ→ℕ) (K c k : ℕ)
    (u : Fin 4) (S : Finset ℕ) (Q : Finset ℕ)
    (hc : c<K) (hk : k<K) (hck : c<k) (hq : ∀ i<K,(q i).Prime)
    (hqinj : ∀ i<K,∀ j<K,q i=q j→i=j) (hn : ∀ l∈I,n l≠0)
    (hprimes : ∀ l∈I,∀ p∈(n l).primeFactors,∃ i<K,q i=p)
    (hsat : ∀ l∈I,q c∣n l→n l≠q c→∃ p∈Q,p∣n l)
    (hQpr : ∀ p∈Q,p.Prime) (hcs : c∈S) (hQk : q k∉Q) (hQprev : ∀ i∈S,q i∉Q) :
    supportAtTag I tag n q K k S u=0 := by
  by_contra hh
  obtain ⟨l,hl,_,hS⟩ := supportAtTag_factors I tag n q K k S u hn hq hprimes hh
  have hmemc : q c∈(n l).primeFactors := by rw [hS]; exact mem_insert_of_mem (mem_image_of_mem q hcs)
  have hmemk : q k∈(n l).primeFactors := by rw [hS]; simp
  have hne : n l≠q c := by
    intro he
    rw [he] at hmemk
    have hh := Nat.dvd_of_mem_primeFactors hmemk
    have heq := ((Nat.dvd_prime (hq c hc)).1 hh).resolve_left (hq k hk).ne_one
    have := hqinj k hk c hc heq
    omega
  obtain ⟨p,hp,hpd⟩ := hsat l hl (Nat.dvd_of_mem_primeFactors hmemc) hne
  have hpf : p∈(n l).primeFactors := Nat.mem_primeFactors.2 ⟨hQpr p hp,hpd,hn l hl⟩
  rw [hS] at hpf
  rcases mem_insert.1 hpf with rfl|hpf
  · exact hQk hp
  · obtain ⟨i,hi,rfl⟩ := mem_image.1 hpf
    exact hQprev i hi hp

end NDCS.ListInst


