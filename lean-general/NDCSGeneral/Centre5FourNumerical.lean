import NDCSGeneral.ShiftedCore
import NDCSGeneral.Centre5FourPrices
import NDCSGeneral.ExtendedTail

namespace NDCSGeneral
open NDCS CertStep GridCert SquarefreeGrid Finset
namespace Centre5FourPrefix
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
attribute [local irreducible] gStages

def wAt (T : Finset ℕ) (k : ℕ) : ℕ :=
  if k<gStages.length ∧ k∉T then 4 else 0

theorem wAt_le (T : Finset ℕ) (k : ℕ) : wAt T k≤4 := by
  unfold wAt
  split_ifs <;> omega

theorem rows_price (t d L : ℕ) (ss : List Stage)
    (hL : ss.length+1≤L) :
    rowsExactOn (singleCoreRows 3 5) t d (range L) (lawAfter ss delta0)/3 =
      rowsExactOn gridRows t d (range L) (lawAfter ss delta0)/3+
      barePrice 3 5 4 t d ss := by
  have hv : ∀ j, ss.length<j → lawAfter ss delta0 j=0 := by
    intro j hj
    exact lawAfter_support _ _ 0 (by intro j hj; simp [delta0,ne_of_gt hj]) j (by simpa using hj)
  rw [← rowsExact_extend _ _ _ _ _ hL _ hv, ← rowsExact_extend _ _ _ _ _ hL _ hv]
  unfold barePrice
  simp only [rowsExactOn,gridRows,singleCoreRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero, show (3:ℕ)-1=2 by decide, Nat.cast_one,one_mul, Nat.cast_ofNat]
  simp_rw [mul_sub,sum_sub_distrib]
  ring

theorem priceAt_getD (k : ℕ) (hk : k<gStages.length) :
    priceAt k=barePrice 3 5 4 (gStages.getD k (0,2)).1 (gStages.getD k (0,2)).2 (gStages.take k) := by
  unfold priceAt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
  rfl

theorem prefix_sum_bound (T : Finset ℕ) (hT : T.card≤3) (hmem : ∀ k∈T,k<gStages.length)
    (L : ℕ) (hL : gStages.length+1≤L) (h48 : 48≤L) :
    (∑ k∈range gStages.length,
      rowsExactOn (shiftedCoreRows 3 5 (wAt T k)) (gStages.getD k (0,2)).1
        (gStages.getD k (0,2)).2 (range L) (lawAfter (gStages.take k) delta0)/3)<(977:ℝ)/1000 := by
  have he (k : ℕ) (hk : k<gStages.length) :
      rowsExactOn (shiftedCoreRows 3 5 (wAt T k)) (gStages.getD k (0,2)).1
        (gStages.getD k (0,2)).2 (range L) (lawAfter (gStages.take k) delta0)/3 =
      rowsExactOn gridRows (gStages.getD k (0,2)).1
        (gStages.getD k (0,2)).2 (range L) (lawAfter (gStages.take k) delta0)/3+
        (if k∈T then priceAt k else 0) := by
    by_cases h : k∈T
    · simp [wAt,h,shiftedCoreRows,singleCoreRows] 
      rw [priceAt_getD k hk]
      have hh : (gStages.take k).length+1≤L := by rw [List.length_take]; omega
      exact rows_price _ _ _ _ hh
    · simp [wAt,h,hk,shiftedCoreRows,gridRows]
  simp_rw [Finset.sum_congr rfl (fun k hk => he k (mem_range.mp hk))]
  rw [sum_add_distrib,← sum_div,← exactRun_sum_prefix]
  have hs : (range gStages.length).filter (fun k => k∈T)=T := by
    ext k; simp only [mem_filter,mem_range]; exact ⟨fun h => h.2,fun h => ⟨hmem k h,h⟩⟩
  rw [← sum_filter,hs]
  have hp := gridPrefix L h48
  have ht := total_price T hT hmem
  linarith

theorem full_numerical (T : Finset ℕ) (hT : T.card≤3) (hTmem : ∀ k∈T,k<gStages.length)
    (hi : ℕ) (hhi : 131072≤hi) (qs : List ℕ) (hs : qs.Pairwise (· < ·))
    (hmem : ∀ q∈qs,q∈primesBetween 131072 hi) :
    let ss := gStages++(ExtendedTail.eStages++qs.map (fun q => (q,q)))
    ∑ k∈range ss.length, rowsExactOn (shiftedCoreRows 3 5 (wAt T k)) (ss.getD k (0,2)).1
      (ss.getD k (0,2)).2 (range (ss.length+1)) (lawAfter (ss.take k) delta0)/3<1 := by
  let ys := ExtendedTail.eStages++qs.map (fun q => (q,q))
  let ss := gStages++ys
  let L := ss.length+1
  change (∑ k∈range ss.length, rowsExactOn (shiftedCoreRows 3 5 (wAt T k)) (ss.getD k (0,2)).1
      (ss.getD k (0,2)).2 (range L) (lawAfter (ss.take k) delta0)/3)<1
  have hlen : ss.length=gStages.length+ys.length := by simp [ss]
  rw [hlen,sum_range_add]
  have h1 : (∑ k∈range gStages.length, rowsExactOn (shiftedCoreRows 3 5 (wAt T k)) (ss.getD k (0,2)).1
      (ss.getD k (0,2)).2 (range L) (lawAfter (ss.take k) delta0)/3) =
      ∑ k∈range gStages.length, rowsExactOn (shiftedCoreRows 3 5 (wAt T k)) (gStages.getD k (0,2)).1
        (gStages.getD k (0,2)).2 (range L) (lawAfter (gStages.take k) delta0)/3 := by
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    have ht : ss.take k=gStages.take k := by simp [ss,List.take_append,hk'.le]
    have hg : ss.getD k (0,2)=gStages.getD k (0,2) := by
      simp only [ss,List.getD_eq_getElem?_getD,List.getElem?_append_left hk']
    rw [ht,hg]
  have h2 : (∑ k∈range ys.length, rowsExactOn (shiftedCoreRows 3 5 (wAt T (gStages.length+k))) (ss.getD (gStages.length+k) (0,2)).1
      (ss.getD (gStages.length+k) (0,2)).2 (range L) (lawAfter (ss.take (gStages.length+k)) delta0)/3) =
      exactRun (singleCoreRows 3 5) L ys (lawAfter gStages delta0)/3 := by
    rw [exactRun_sum_prefix,sum_div]
    apply sum_congr rfl
    intro k hk
    have hw : wAt T (gStages.length+k)=0 := by simp [wAt]
    have ht : ss.take (gStages.length+k)=gStages++ys.take k := by
      simp [ss,List.take_append]
    have hg : ss.getD (gStages.length+k) (0,2)=ys.getD k (0,2) := by
      simp [ss,List.getD_eq_getElem?_getD,List.getElem?_append_right]
    rw [hw,ht,hg,lawAfter_append]
    rfl
  rw [h1,h2]
  have hL : gStages.length+1≤L := by dsimp [L]; omega
  have h48 : 48≤L := by
    have h : 48≤gStages.length := by decide +kernel
    omega
  have hp := prefix_sum_bound T hT hTmem L hL h48
  have hrel : gStages=Centre5ThreePrefix.gStages := by
    rw [Centre5FourPrefix.stage_relation,Centre5ThreePrefix.stage_relation]
  have ht1 := ExtendedTail.extPrefixCost L h48
  have ht2 := ExtendedTail.full_tail_from_131072 L hi hhi qs hs hmem
  have ht : exactRun (singleCoreRows 3 5) L ys (lawAfter gStages delta0)/3 < (215:ℝ)/10000 := by
    dsimp [ys]
    rw [exactRun_append,hrel]
    change (exactRun ExtendedTail.eRows L ExtendedTail.eStages (lawAfter Centre5ThreePrefix.gStages delta0)+
      exactRun ExtendedTail.eRows L (qs.map (fun q => (q,q)))
        (lawAfter ExtendedTail.eStages (lawAfter Centre5ThreePrefix.gStages delta0)))/3<_
    linarith
  linarith

end Centre5FourPrefix
end NDCSGeneral
