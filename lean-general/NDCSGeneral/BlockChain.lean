import NDCSGeneral.BlockCost
import NDCSGeneral.Average7PrimeSchedule
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid

structure TailBlock where
  lo : ℕ
  hi : ℕ
  count : ℕ
  deriving DecidableEq

def blockStages (B : List TailBlock) : List Stage :=
  B.flatMap (fun b => List.replicate b.count (b.lo,b.lo))

def ValidBlocks : ℕ → ℕ → List TailBlock → Prop
  | lo,hi,[] => lo=hi
  | lo,hi,b::bs => b.lo=lo ∧ 2≤lo ∧ lo≤b.hi ∧
      (primesBetween b.lo b.hi).card≤b.count ∧ ValidBlocks b.hi hi bs

theorem validBlocks_bounds (lo hi : ℕ) (bs : List TailBlock) (h : ValidBlocks lo hi bs) : lo≤hi := by
  induction bs generalizing lo with
  | nil => exact le_of_eq h
  | cons b bs ih =>
    obtain ⟨hl,hl2,hb,hcard,hs⟩ := h
    exact hb.trans (ih b.hi hs)

theorem blockStages_den (lo hi : ℕ) (bs : List TailBlock) (h : ValidBlocks lo hi bs) :
    ∀ s∈blockStages bs,2≤s.2 := by
  induction bs generalizing lo with
  | nil => simp [blockStages]
  | cons b bs ih =>
    obtain ⟨hl,hl2,hb,hcard,hs⟩ := h
    intro s hm
    simp only [blockStages,List.flatMap_cons,List.mem_append] at hm
    rcases hm with hm|hm
    · have he := List.eq_of_mem_replicate hm
      simpa [he,hl] using hl2
    · exact ih b.hi hs s hm

theorem sorted_prime_split (lo mid hi : ℕ) (hl : lo≤mid) (hh : mid≤hi) :
    (primesBetween lo hi).sort (·≤·) = (primesBetween lo mid).sort (·≤·)++
      (primesBetween mid hi).sort (·≤·) := by
  have hs1 := sorted_primesBetween lo mid
  have hs2 := sorted_primesBetween mid hi
  have hpair : ((primesBetween lo mid).sort (·≤·)++(primesBetween mid hi).sort (·≤·)).Pairwise (·<·) := by
    apply List.pairwise_append.mpr
    refine ⟨hs1,hs2,?_⟩
    intro x hx y hy
    have hx' := (mem_Ioc.mp (mem_filter.mp ((Finset.mem_sort _).mp hx)).1).2
    have hy' := (mem_Ioc.mp (mem_filter.mp ((Finset.mem_sort _).mp hy)).1).1
    omega
  apply List.Perm.eq_of_pairwise' (sorted_primesBetween lo hi) hpair
  apply (List.perm_ext_iff_of_nodup (sorted_primesBetween lo hi).nodup hpair.nodup).mpr
  intro x
  simp only [List.mem_append,Finset.mem_sort]
  rw [primesBetween_split lo mid hi hl hh,mem_union]

/-- The actual prime continuation is dominated by artificial lower-endpoint
    repeated stages through the cutoff, then the exact remaining primes. -/
theorem blockChain_dominates (rows : List Row) (lo cutoff hi : ℕ) (hhi : cutoff≤hi)
    (bs : List TailBlock) (hbs : ValidBlocks lo cutoff bs) (j : ℕ) :
    costFrom rows ((primesBetween lo hi).sort (·≤·) |>.map fun q => (q,q)) j≤
      costFrom rows (blockStages bs++((primesBetween cutoff hi).sort (·≤·)).map (fun q => (q,q))) j := by
  induction bs generalizing lo j with
  | nil =>
    have he : lo=cutoff := hbs
    simp [blockStages,he]
  | cons b bs ih =>
    obtain ⟨hl,hl2,hb,hcard,hs⟩ := hbs
    have hbh : b.hi≤hi := (validBlocks_bounds b.hi cutoff bs hs).trans hhi
    rw [sorted_prime_split lo b.hi hi hb hbh,List.map_append]
    let xs := (primesBetween lo b.hi).sort (·≤·)
    let ys := ((primesBetween b.hi hi).sort (·≤·)).map (fun q => (q,q))
    let zs := blockStages bs++((primesBetween cutoff hi).sort (·≤·)).map (fun q => (q,q))
    have hx : ∀ q∈xs,lo≤q := fun q h => (mem_Ioc.mp (mem_filter.mp ((Finset.mem_sort _).mp h)).1).1.le
    have hlen : xs.length≤b.count := by rw [Finset.length_sort,← hl]; exact hcard
    have hy : ∀ s∈ys,2≤s.2 := by
      intro s h
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact (mem_filter.mp ((Finset.mem_sort _).mp hq)).2.two_le
    have h := costFrom_block_fill rows xs lo b.count hl2 hx hlen ys hy j
    change _≤costFrom rows (blockStages (b::bs)++_) j
    refine h.trans ?_
    have hz := costFrom_append_mono rows (List.replicate b.count (lo,lo)) ys zs
      (by intro s h; have he := List.eq_of_mem_replicate h; simpa [he] using hl2)
      (fun j => ih b.hi hs j) j
    simpa [blockStages,hl,List.append_assoc,zs] using hz

end NDCSGeneral
