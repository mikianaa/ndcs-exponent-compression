/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Instantiate the saturated one-centre certificates with actual routed slices.
-/
import NDCS.SatInstBridge
import NDCS.SatInstPairset
import NDCS.InstOneSatNorm

namespace NDCS
namespace InstOne

open Finset GridCase GridBridge GridRun GridCert Slice CaseInst Assembly SatInst GridSat

variable {ι τ : Type*} [DecidableEq τ]
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem sat_numeric (p r1 : ℕ) (T : List ℕ)
    (hkey : (p = 5 ∧ r1 = 2 ∧ T = sched5f) ∨ (p = 7 ∧ r1 = 3 ∧ T = sched7f))
    (Q : Finset ℕ) (hQ : Q.card ≤ r1+1) (l₃ : List ℕ) (h₃ : L3OK l₃)
    (M : ℕ) (hM : 45 ≤ M) :
    (satFull [p] T r1 4 (range M) (qsOf l₃) 3 delta0 -
      qDed [p] T 4 (fun q => decide (q ∈ Q)) (qsOf l₃) 3 []) / ((r1 : ℝ)+1) ≤ 999/1000 := by
  let inQ : ℕ → Bool := fun q => decide (q ∈ Q)
  let excl := exclOf Q stagePrimes 3
  have hq : ∀ q ∈ qsOf l₃, 2 ≤ q := fun q h => (qsOf_prime h₃ q h).1.two_le
  have hqpre : ∀ q ∈ stagePrimes, 2 ≤ q := fun q h => by have := stagePrimes_ge q h; omega
  have hcnt : ntrue (pairsOf [p] T inQ stagePrimes 3) ≤ r1+1 :=
    ntrue_pairsOf_cap [p] T Q stagePrimes 3 (r1+1) stagePrimes_sorted.nodup hQ
  have hex : exclCount [p] excl stagePrimes 3 ≤ r1+1 := by
    rw [show excl = exclOf Q stagePrimes 3 from rfl, exclOf_count [p] T Q]
    exact hcnt
  have htop : mostProbable (r1+1) (stageXY [p] T stagePrimes 3) = true := by
    rcases hkey with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact Sat5f.most_probable
    · exact Sat7f.most_probable
  have hd := satDed_of_pairset_le [p] T 4 (r1+1) 45 Q stagePrimes
    (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃)) 3 hq stagePrimes_sorted.nodup hQ htop
  have hnum : satFull [p] T r1 4 (range M) (qsOf l₃) 3 delta0 -
    satDed [p] T 4 (r1+1) 45 excl stagePrimes 3 0 delta0 delta0 < (999 : ℝ)* (r1+1)/1000 := by
    rcases hkey with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · rw [show (↑(2:ℕ):ℝ)+1 = 3 by norm_num]
      exact SatInst.total_sat5f excl hex l₃ h₃.1 h₃.2 M hM
    · rw [show (↑(3:ℕ):ℝ)+1 = 4 by norm_num]
      exact SatInst.total_sat7f excl hex l₃ h₃.1 h₃.2 M hM
  have hden : (0 : ℝ) < (r1 : ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg r1) zero_lt_one
  apply (div_le_iff₀ hden).2
  change satFull [p] T r1 4 (range M) (qsOf l₃) 3 delta0 -
    qDed [p] T 4 inQ (qsOf l₃) 3 [] ≤ _
  change satDed [p] T 4 (r1+1) 45 excl stagePrimes 3 0 delta0 delta0 ≤ qDed [p] T 4 inQ (qsOf l₃) 3 [] at hd
  exact (sub_le_sub_left hd _).trans (le_of_lt (hnum.trans_le (le_of_eq (by ring))))

theorem one_centre_sat (I : Finset ι) (n : ι → ℕ) (b : ι → ℤ) (tag : ι → τ)
    (p : ℕ) (Rset : Finset ℕ) [Nonempty {x // x ∈ Rset}]
    (r1 : ℕ) (T : List ℕ)
    (hkey : (p = 5 ∧ r1 = 2 ∧ T = sched5f) ∨ (p = 7 ∧ r1 = 3 ∧ T = sched7f))
    (hp : p.Prime) (hp17 : p < 17)
    (hr : Rset.card = r1+1) (hRsub : Rset ⊆ range p)
    (hcov : CoversFam I n b) (hND : IsNDFam I n b) (hn : ∀ l ∈ I, 1 < n l)
    (hsmall : ∀ l ∈ I, ∀ s, s.Prime → s < 17 → (n l).factorization s ≤ 1)
    (hfac5 : ∀ l ∈ I, ∀ s ∈ (n l).primeFactors, 5 ≤ s)
    (hcore0 : ∀ l ∈ I, n l = p → digit b p l ∉ Rset)
    (htag : ∀ l ∈ I, ∀ l' ∈ I, tag l = tag l' → n l = n l' → l = l')
    (t₀ : τ) (Tset : Finset τ) (hT : Tset.card ≤ 4)
    (hbase : ∀ l ∈ I, ¬ p ∣ n l → tag l = t₀)
    (htags : ∀ l ∈ I, p ∣ n l → tag l ∈ Tset)
    (hsat : Rset.card ≤ ((pairOn I n b p Rset).image (pairOut n p)).card) :
    False := by

  classical
  let E := I.sup n
  let l₃ := l3Of E
  let st := stagesOf [p] T (qsOf l₃) 3
  let K := st.length
  let q : ℕ → ℕ := fun i => if i < K then sq st i else 2
  let P : ℕ → ℕ := fun i => GridCert.stageP (q i)
  let t : ℕ → ℕ := fun i => if i < K then stt st i else 0
  let e : ℕ → ℕ := fun i => if q i < 17 then 1 else max 1 (I.sup (fun l => (n l).factorization (q i)))
  let R : ℕ → ℕ := fun i => if q i < 17 then 1 else e i
  have h₃ : L3OK l₃ := l3Of_ok E
  have hq : ∀ i < K, q i = sq st i := fun i hi => if_pos hi
  have hqP : ∀ i < K, (q i).Prime := by
    intro i hi
    rw [hq i hi]
    exact (qsOf_prime h₃ _ (sq_mem [p] T (qsOf l₃) 3 i hi).1).1
  have hq2 : ∀ i, 2 ≤ q i := by
    intro i
    by_cases hi : i < K
    · exact (hqP i hi).two_le
    · simp [q, hi]
  letI : ∀ k, NeZero (q k ^ e k) := fun k => ⟨pow_ne_zero _ (by have := hq2 k; omega)⟩
  have hqcs : ∀ i < K, q i ≠ p := by
    intro i hi
    rw [hq i hi]
    have hs := (sq_mem [p] T (qsOf l₃) 3 i hi).2
    simpa using hs
  have hqinj : ∀ j < K, ∀ k < K, q j = q k → j = k := by
    intro j hj k hk he
    rw [hq j hj, hq k hk] at he
    exact sq_inj [p] T (qsOf l₃) 3 (qsOf_sorted h₃).nodup j k hj hk he
  have hprimes : ∀ l ∈ I, ∀ s ∈ (n l).primeFactors, s = p ∨ ∃ i < K, q i = s := by
    intro l hl s hs
    by_cases hsp : s = p
    · exact Or.inl hsp
    have hsP := (Nat.mem_primeFactors.1 hs).1
    have hsE : s ≤ E := (Nat.le_of_dvd (by have := hn l hl; omega)
      (Nat.dvd_of_mem_primeFactors hs)).trans (le_sup hl)
    have hsqs := mem_qsOf_l3Of E hsP (hfac5 l hl s hs) hsE
    obtain ⟨i, hi, he⟩ := exists_sq [p] T (qsOf l₃) 3 s hsqs (by simp [hsp])
    exact Or.inr ⟨i, hi, (hq i hi).trans he⟩
  have hexp : ∀ l ∈ I, ∀ k < K, (n l).factorization (q k) ≤ e k := by
    intro l hl k hk
    change (n l).factorization (q k) ≤ (if q k < 17 then 1 else
        max 1 (I.sup (fun l => (n l).factorization (q k))))
    by_cases hs : q k < 17
    · rw [if_pos hs]
      exact hsmall l hl (q k) (hqP k hk) hs
    · rw [if_neg hs]
      exact (Finset.le_sup (f := fun l => (n l).factorization (q k)) hl).trans (le_max_right _ _)
  have hP : ∀ i, P i = q i ∨ P i + 1 = q i := fun i => (stageP_eq (q i) (hq2 i)).1
  have hless : ∀ i, q i = P i → q i < 17 := fun i hi =>
    (stageP_eq (q i) (hq2 i)).2 hi.symm
  have ht : ∀ i, t i ≤ P i := by
    intro i
    by_cases hi : i < K
    · change (if i < K then stt st i else 0) ≤
        GridCert.stageP (if i < K then GridCase.sq st i else 2)
      rw [if_pos hi, if_pos hi]
      exact stt_le_one [p] T (qsOf l₃) 3 hi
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
  have hcsmall : ∀ l ∈ I, (n l).factorization p ≤ 1 := fun l hl => hsmall l hl p hp hp17
  have hb0 : ∀ l ∈ I, stg q K (n l) ≠ none → ¬ p ∣ n l → tag l = t₀ :=
    fun l hl _ hd => hbase l hl hd
  have ht0 : ∀ l ∈ I, stg q K (n l) ≠ none → p ∣ n l → tag l ∈ Tset :=
    fun l hl _ hd => htags l hl hd
  have hg := norm_gridHyp I n b tag p Rset q e K P t R (multOf 1 [4])
    hp hRsub hcov hn hcsmall hprimes hq2 hqP hqinj hqcs hexp htag hP ht hexp1 heR
    4 (one_mult 4) t₀ Tset hT hb0 ht0
  let Q := (pairOn I n b p Rset).image (pairOut n p)
  have hQ : Q.card ≤ r1+1 := (pairOn_card I n b p Rset hp hND).trans hr.le
  have he1 : ∀ i, 1 ≤ e i := by intro i; unfold e; split_ifs <;> omega
  have hcrit := norm_sat_criterion I n b tag p Rset q e K P t R (multOf 1 [4])
    hp hn hcsmall hprimes hqP hqinj hqcs 4 (one_mult 4) t₀ Tset hT hb0 ht0 hND hsat hg he1
  have hcm := coreMass_norm p Rset q e K I n b hp hRsub hn hcsmall hprimes hcore0
  have hrc : Fintype.card (RcT Rset 0) = r1+1 := by simpa [RcT] using hr
  have hPpos : ∀ i, 0 < P i := hg.P_pos
  have hB := sat_bridge (RcT Rset) r1 hrc [p] T (qsOf l₃) 3 4 q P t R
    (fun s => decide (s ∈ Q)) K rfl hq (fun _ _ => rfl) (fun i hi => if_pos hi)
    hPpos ht hq2 (fun i _ => hR1 i) _ (999/1000) 45 (by simpa only [decide_eq_true_eq] using hcrit)
    (fun M hM => sat_numeric p r1 T hkey Q hQ l₃ h₃ M hM)
  rw [hcm] at hB
  norm_num at hB

/-- One centre with four possible lists and the routed prime-copy bound.
Split on the actual retained pair set, not an earlier saturation flag. -/
theorem slice_one_full_contra {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (p r1 : ℕ) (T : List ℕ)
    (hkey : (p = 5 ∧ r1 = 2 ∧ T = sched5f) ∨ (p = 7 ∧ r1 = 3 ∧ T = sched7f))
    (hp : p.Prime) (hp17 : p < 17)
    (hcen : AllCentred D b v p)
    (hcopy : ((slice D b v).filter (fun l => proj l = p)).card + (r1+1) ≤ p) : False := by
  classical
  obtain ⟨b', _, hND, hcov, _⟩ := ctx.facts
  obtain ⟨R, hR, hRsub, hcore⟩ := choose_digits (slice D b v) proj b' p (r1+1) hp.pos hcopy
  have hRn : R.Nonempty := Finset.card_pos.1 (by rw [hR]; omega)
  letI : Nonempty {x // x ∈ R} := ⟨⟨hRn.choose, hRn.choose_spec⟩⟩
  let Q := (pairOn (slice D b v) proj b' p R).image (pairOut proj p)
  by_cases hQ : Q.card ≤ r1
  · have hkey' : (p = 5 ∧ r1+1 = 2 ∧ (4:ℕ) = 3 ∧ r1 = 2 ∧ T = schedPlain) ∨
        (p = 5 ∧ r1+1 = 3 ∧ (4:ℕ) = 4 ∧ r1 = 2 ∧ T = sched5f) ∨
        (p = 7 ∧ r1+1 = 4 ∧ (4:ℕ) = 4 ∧ r1 = 3 ∧ T = sched7f) := by
      rcases hkey with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩)
    exact one_centre_contra (slice D b v) proj b' (sliceTag D b v) p R (r1+1) 4 r1 T hkey'
      hp hp17 hR hRsub hcov ctx.one_lt (slice_small_exp ctx) (slice_prime_ge ctx) hcore
      (sliceTag_inj ctx) 0 (range 4) (by decide) (sliceTag_base hcen)
      (fun l hl _ => sliceTag_four D b v l hl) Q hQ (pairOn_mem (slice D b v) proj b' p R hp)
  · have hsat : R.card ≤ Q.card := by rw [hR]; omega
    exact one_centre_sat (slice D b v) proj b' (sliceTag D b v) p R r1 T hkey
      hp hp17 hR hRsub hcov hND ctx.one_lt (slice_small_exp ctx) (slice_prime_ge ctx) hcore
      (sliceTag_inj ctx) 0 (range 4) (by decide) (sliceTag_base hcen)
      (fun l hl _ => sliceTag_four D b v l hl) hsat

theorem case_5f_sat {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (h : F5Case D b v) (_hs : Saturated D b v 5 3) : False := by
  have hc := h.2.2.2.2.2
  exact slice_one_full_contra ctx 5 2 sched5f (Or.inl ⟨rfl,rfl,rfl⟩)
    (by decide) (by decide) h.2.2.2.1 (by omega)

theorem case_7f_sat {D : Finset ℕ} {a b : ℕ → ℤ} {v : ℤ}
    (ctx : SliceCtx D a b v) (h : F7Case D b v) (_hs : Saturated D b v 7 4) : False := by
  have hc := h.2.2.2
  exact slice_one_full_contra ctx 7 3 sched7f (Or.inr ⟨rfl,rfl,rfl⟩)
    (by decide) (by decide) h.2.1 (by omega)

end InstOne
end NDCS





