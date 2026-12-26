import NDCSGeneral.Centre5FourPrefix
import NDCSGeneral.BarePrices
namespace NDCSGeneral
namespace Centre5FourPrefix
open NDCS Finset CertStep GridCert SquarefreeGrid Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem first_price :
    barePrice 3 5 4 2 12 [] ≤ 2/9 := by
  norm_num [barePrice, lawAfter, rowPhi, NDCS.pos, delta0]

theorem second_price :
    barePrice 3 5 4 8 14 [(2,12)] ≤ 1/14 := by
  norm_num [barePrice, lawAfter, rowPhi, NDCS.pos, delta0, conv_bin, prevR,
    Finset.sum_range_succ]

theorem third_price :
    barePrice 3 5 4 8 18 [(2,12),(8,14)] ≤ 1/14 := by
  norm_num [barePrice, lawAfter, rowPhi, NDCS.pos, delta0, conv_bin, prevR,
    Finset.sum_range_succ]

theorem fourth_price :
    barePrice 3 5 4 8 26 [(2,12),(8,14),(8,18)] ≤ 1/14 := by
  norm_num [barePrice, lawAfter, rowPhi, NDCS.pos, delta0, conv_bin, prevR,
    Finset.sum_range_succ]

theorem fifth_price :
    barePrice 3 5 4 8 30 [(2,12),(8,14),(8,18),(8,26)] ≤ 1/14 := by
  norm_num [barePrice, lawAfter, rowPhi, NDCS.pos, delta0, conv_bin, prevR,
    Finset.sum_range_succ]

theorem sixth_price :
    barePrice 3 5 4 16 30 [(2,12),(8,14),(8,18),(8,26),(8,30)] ≤ 1/14 := by
  norm_num [barePrice, lawAfter, rowPhi, NDCS.pos, delta0, conv_bin, prevR,
    Finset.sum_range_succ]

theorem remaining_denoms : ∀ s ∈ gStages.drop 6, 38 ≤ s.2 := by decide +kernel

noncomputable def priceAt (k : ℕ) : ℝ :=
  let s := gStages[k]?.getD (0,30)
  barePrice 3 5 4 s.1 s.2 (gStages.take k)

theorem price_zero : priceAt 0 ≤ 2/9 := by
  exact first_price

theorem price_rest (k : ℕ) (hk : k < gStages.length) (hk0 : k ≠ 0) :
    priceAt k ≤ 1/14 := by
  by_cases h4 : k < 6
  ·
    rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with h|h|h|h|h
    · subst k; exact second_price
    · subst k; exact third_price
    · subst k; exact fourth_price
    · subst k; exact fifth_price
    · subst k; exact sixth_price
  · have h4' : 6 ≤ k := by omega
    have hm : gStages[k] ∈ gStages.drop 6 := by
      have hl : k-6 < (gStages.drop 6).length := by rw [List.length_drop]; omega
      have h := List.getElem_mem (l := gStages.drop 6) (n := k-6) hl
      rw [List.getElem_drop] at h
      convert h using 2 <;> omega
    have hd := remaining_denoms _ hm
    have hden : ∀ s∈gStages.take k, 2≤s.2 := fun s hs => gDenom s (List.mem_of_mem_take hs)
    unfold priceAt
    rw [List.getElem?_eq_getElem hk]
    simp only [Option.getD_some]
    have h := barePrice_le 3 5 4 gStages[k].1 gStages[k].2 (by decide) (by omega) (gStages.take k) hden
    have hdR : (38:ℝ)≤gStages[k].2 := by exact_mod_cast hd
    calc _ ≤ _ := h
      _ ≤ _ := by
        norm_num
        rw [div_div]
        rw [mul_comm (↑gStages[k].2 : ℝ) 3]
        rw [← div_div]
        norm_num
        apply (div_le_iff₀ (by linarith : (0:ℝ)<gStages[k].2)).2
        linarith

theorem total_price (T : Finset ℕ) (hT : T.card≤3) (hmem : ∀ k∈T, k<gStages.length) :
    ∑ k∈T, priceAt k ≤ (23:ℝ)/63 := by
  by_cases h : 0∈T
  · have hcard : (T.erase 0).card≤2 := by rw [card_erase_of_mem h]; omega
    have hsum : (∑ k∈T.erase 0, priceAt k)≤(2/14:ℝ) := by
      calc _ ≤ ∑ _k∈T.erase 0, (1/14:ℝ) :=
          sum_le_sum (fun k hk => price_rest k (hmem k (mem_erase.mp hk).2) (mem_erase.mp hk).1)
        _ = ((T.erase 0).card:ℝ)*(1/14) := by simp
        _ ≤ _ := by
          have hh : ((T.erase 0).card:ℝ)≤2 := by exact_mod_cast hcard
          linarith
    rw [← sum_erase_add _ _ h]
    linarith [price_zero]
  · calc _ ≤ ∑ _k∈T, (1/14:ℝ) := sum_le_sum (fun k hk => price_rest k (hmem k hk) (by intro he; subst k; exact h hk))
      _ = (T.card:ℝ)*(1/14) := by simp
      _ ≤ _ := by
        have hh : (T.card:ℝ)≤3 := by exact_mod_cast hT
        linarith

end Centre5FourPrefix
end NDCSGeneral
