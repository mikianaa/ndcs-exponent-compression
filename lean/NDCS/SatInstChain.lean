/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

Section 5.1 saturation: sound continuation of the finite saturation certificates.
-/
import NDCS.GridChain
import NDCS.GridSat
import NDCS.SatInstExchange

namespace NDCS
namespace SatInst

open Finset CertStep GridCert GridRun GridSat GridChain ContRun Continuation

/-- The first output of the saturation machine is an upper enclosure of the exact
untruncated mass vector, just as for the ordinary grid machine. -/
theorem satGo_fst (skip T : List ℕ) (r1 m cap W : ℕ) :
    ∀ (qs : List ℕ) (k : ℕ) (u mks rs : List ℕ) (cnt base tot : ℕ) (g : List ℕ) (v : ℕ → ℝ),
      (∀ q ∈ qs, 2 ≤ q) → (∀ i < u.length, v i ≤ u.getD i 0) →
      (satGo skip T r1 m cap W qs k u mks rs cnt base tot g).1.length = u.length ∧
      ∀ i < u.length, massAfter skip T qs k v i ≤
        ((satGo skip T r1 m cap W qs k u mks rs cnt base tot g).1.getD i 0 : ℝ)
  | [], _, _, _, _, _, _, _, _, _, _, hv => ⟨rfl, fun i hi => hv i hi⟩
  | q :: qs, k, u, mks, rs, cnt, base, tot, g, v, hq, hv => by
    have hq0 : 2 ≤ q := hq q (List.mem_cons_self ..)
    have hqs : ∀ q' ∈ qs, 2 ≤ q' := fun q' h => hq q' (List.mem_cons_of_mem _ h)
    by_cases hs : q ∈ skip
    · simp only [massAfter, satGo, if_pos hs]
      exact satGo_fst skip T r1 m cap W qs (k + 1) u mks rs cnt base tot g v hqs hv
    · obtain ⟨hd, hx⟩ := stage_ok T k q hq0
      have hd' : 2 * stageP q - stageT T k (stageP q) = stageD T k q := rfl
      simp only [massAfter, satGo, if_neg hs, force_eq, forceList_eq, hd']
      set u' := step u q (stageP q) (stageD T k q) 2
      have hlen : u'.length = u.length := step_length _ _ _ _ _
      have hv' : ∀ i < u'.length, conv (lawPt q (stageP q) (stageD T k q)) v i ≤ u'.getD i 0 := by
        intro i hi
        rw [hlen] at hi
        exact step_dominates q (stageP q) _ hq0 hd hx u v hv i hi
      split_ifs with h
      all_goals
        obtain ⟨h1, h2⟩ := satGo_fst skip T r1 m cap W qs (k + 1) u' _ _ _ _ _ _ _ hqs hv'
        rw [hlen] at h1 h2
        exact ⟨h1, h2⟩


/-- All-stage full cost minus only the finite deduction. Omitting any later deductions
can only weaken the upper bound, so the existing continuation estimates apply. -/
theorem sat_chain_total (skip T : List ℕ) (r1 m cap : ℕ) (st : SatState) (mN acc : ℕ)
    (hrun : satGo skip T r1 m cap Wsc stagePrimes 3 (initial Wsc 45) (initial Wsc 45)
      (initial Wsc 45) 0 0 0 (List.replicate (cap + 1) 0) = st)
    (htr : truncGo (rowsS (satRows r1 m)) 45 Wsc skip T stagePrimes 3 Wsc 0 = (mN, acc))
    (hskip : ∀ q ∈ skip, q < 22308) (hT : T.length ≤ 498)
    (excl : ℕ → Bool) (hex : exclCount skip excl stagePrimes 3 ≤ cap)
    (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·)) (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q)
    (M : ℕ) (hM : 45 ≤ M) :
    (Wsc : ℝ) * (satFull skip T r1 m (range M) (stagePrimes ++ (stagesN ++ (stagesJ ++ l₃))) 3 delta0 -
      satDed skip T m cap 45 excl stagePrimes 3 0 delta0 delta0) ≤
        (st.2.2.2.2.1 : ℝ) - st.2.2.2.2.2.1 + st.2.2.2.2.2.2.getD cap 0 + acc +
          ((satRows r1 m).map fun ρ => ρ.w * postBound ρ.h st.1 mN).sum := by
  set rows := satRows r1 m with hrowsdef
  set rest := stagesN ++ (stagesJ ++ l₃) with hrest
  have hWR : (0 : ℝ) < Wsc := by exact_mod_cast Wsc_pos
  have hrow : ∀ ρ ∈ rows, ∑ i ∈ range 0, ρ.tags.getD i 0 ≤ ρ.r := by simp
  have hh : ∀ ρ ∈ rows, 1 ≤ ρ.h := by
    intro ρ hρ
    simp [rows, satRows] at hρ
    rcases hρ with rfl | rfl <;> simp
  unfold satFull
  rw [GridChain.exactCapOn_append, stagePrimes_length]
  have hfin := sat_total skip T r1 m cap Wsc 45 Wsc_pos (by norm_num)
    stagePrimes 3 stagePrimes_ge excl hex M hM
  rw [hrun, htr] at hfin
  unfold satFull at hfin
  dsimp only at hfin
  set vN := massAfter skip T stagePrimes 3 delta0 with hvN
  have hq2 : ∀ q ∈ stagePrimes, 2 ≤ q := fun q h => by have := stagePrimes_ge q h; omega
  have hδ : ∀ j, 0 ≤ delta0 j := fun j => by unfold delta0; split_ifs <;> norm_num
  have hvN0 : ∀ j, 0 ≤ vN j := massAfter_nonneg skip T stagePrimes 3 delta0 hq2 hδ
  have hscale : ∀ j, massAfter skip T stagePrimes 3 (fun i => (Wsc : ℝ) * delta0 i) j =
      Wsc * vN j := fun j => massAfter_smul skip T _ stagePrimes 3 delta0 j
  obtain ⟨hlen, hdom⟩ := satGo_fst skip T r1 m cap Wsc stagePrimes 3
    (initial Wsc 45) (initial Wsc 45) (initial Wsc 45) 0 0 0 (List.replicate (cap + 1) 0)
    (fun j => (Wsc : ℝ) * delta0 j) hq2
    (by
      intro i _
      cases i with
      | zero => simp [initial, delta0]
      | succ i =>
        simp only [delta0, if_neg (Nat.succ_ne_zero i), mul_zero]
        exact Nat.cast_nonneg _)
  rw [hrun, initial_length Wsc 45 (by norm_num)] at hlen hdom
  simp only [hscale] at hdom
  have hmom := truncGo_fst (rowsS rows) 45 Wsc skip T Wsc_pos M stagePrimes 3 Wsc 0
    (fun j => (Wsc : ℝ) * delta0 j) (fun q h => stagePrimes_ge q h)
    (fun j => mul_nonneg hWR.le (hδ j))
    (by
      rw [sum_eq_single_of_mem 0 (by simp; omega)]
      · simp [delta0]
      · intro j _ hj; simp [delta0, hj])
  rw [show rows = satRows r1 m from rfl, htr] at hmom
  dsimp only at hmom
  simp only [hscale] at hmom
  have hmom' : (Wsc : ℝ) * ∑ j ∈ range M, vN j * 8 ^ j ≤ mN := by
    rw [mul_sum]; refine le_trans (le_of_eq ?_) hmom
    apply sum_congr rfl; intro j _; ring
  have hrestq : ∀ q ∈ rest, 17 ≤ q ∧ q ∉ skip := by
    intro q hq
    have := rest_ge l₃ h₃p q hq
    exact ⟨by omega, fun hs => by have := hskip q hs; omega⟩
  have hpost := post_exact rows skip T 0 (fun _ _ => false) M hrow rest (3 + 2498) vN hrestq
    (by norm_num) (by omega) hvN0
  have hstages : Stages rest := fun q hq => by have := rest_ge l₃ h₃p q hq; omega
  have hrows : ∀ ρ ∈ rows, (Wsc : ℝ) * ((ρ.w : ℝ) * fwdCost ρ.h M rest vN) ≤
      (ρ.w : ℝ) * (postBound ρ.h st.1 mN : ℝ) := by
    intro ρ hρ
    have h1 := fwdCost_le_cost ρ.h M rest vN hstages hvN0
    have h2 := post_row l₃ h₃ h₃p st.1 vN hvN0
      (fun j hj => by rw [hlen] at hj; exact hdom j hj) M (by rw [hlen]; exact hM) mN hmom'
      ρ.h (hh ρ hρ)
    have hw : (0 : ℝ) ≤ ρ.w := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h1 hWR.le
    calc (Wsc : ℝ) * ((ρ.w : ℝ) * fwdCost ρ.h M rest vN)
        = (ρ.w : ℝ) * ((Wsc : ℝ) * fwdCost ρ.h M rest vN) := by ring
      _ ≤ (ρ.w : ℝ) * (postBound ρ.h st.1 mN : ℝ) :=
          mul_le_mul_of_nonneg_left (this.trans h2) hw
  have hsumrows := list_sum_le rows _ _ hrows
  rw [← list_mul_sum] at hsumrows
  rw [cast_map_sum (satRows r1 m) (fun ρ => ρ.w) (fun ρ => postBound ρ.h st.1 mN)]
  have hpostW := mul_le_mul_of_nonneg_left hpost hWR.le
  change (Wsc : ℝ) * (exactCapOn rows skip T 0 (fun _ _ => false) (range M) stagePrimes 3 delta0 +
    exactCapOn rows skip T 0 (fun _ _ => false) (range M) rest (3 + 2498) vN -
    satDed skip T m cap 45 excl stagePrimes 3 0 delta0 delta0) ≤ _
  linarith only [hfin, hpostW, hsumrows]


end SatInst
end NDCS
