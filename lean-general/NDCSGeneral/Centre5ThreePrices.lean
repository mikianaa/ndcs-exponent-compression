import NDCSGeneral.Centre5ThreePrefix
import NDCSGeneral.BarePrices
namespace NDCSGeneral
namespace Centre5ThreePrefix
open NDCS Finset CertStep GridCert SquarefreeGrid Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem first_price :
    barePrice 2 4 3 2 12 [] ≤ 1/4 := by
  norm_num [barePrice, lawAfter, rowPhi, NDCS.pos, delta0]

theorem second_price :
    barePrice 2 4 3 8 14 [(2,12)] ≤ 1/10 := by
  norm_num [barePrice, lawAfter, rowPhi, NDCS.pos, delta0, conv_bin, prevR,
    Finset.sum_range_succ]

theorem third_price :
    barePrice 2 4 3 8 18 [(2,12),(8,14)] ≤ 1/10 := by
  norm_num [barePrice, lawAfter, rowPhi, NDCS.pos, delta0, conv_bin, prevR,
    Finset.sum_range_succ]

theorem fourth_price :
    barePrice 2 4 3 8 26 [(2,12),(8,14),(8,18)] ≤ 1/10 := by
  norm_num [barePrice, lawAfter, rowPhi, NDCS.pos, delta0, conv_bin, prevR,
    Finset.sum_range_succ]

theorem remaining_denoms : ∀ s ∈ gStages.drop 4, 30 ≤ s.2 := by decide +kernel

noncomputable def priceAt (k : ℕ) : ℝ :=
  let s := gStages[k]?.getD (0,30)
  barePrice 2 4 3 s.1 s.2 (gStages.take k)

theorem price_zero : priceAt 0 ≤ 1/4 := by
  exact first_price

theorem price_rest (k : ℕ) (hk : k < gStages.length) (hk0 : k ≠ 0) :
    priceAt k ≤ 1/10 := by
  by_cases h4 : k < 4
  ·
    rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with h|h|h
    · subst k; exact second_price
    · subst k; exact third_price
    · subst k; exact fourth_price
  · have h4' : 4 ≤ k := by omega
    have hm : gStages[k] ∈ gStages.drop 4 := by
      have hl : k-4 < (gStages.drop 4).length := by rw [List.length_drop]; omega
      have h := List.getElem_mem (l := gStages.drop 4) (n := k-4) hl
      rw [List.getElem_drop] at h
      convert h using 2 <;> omega
    have hd := remaining_denoms _ hm
    have hden : ∀ s∈gStages.take k, 2≤s.2 := fun s hs => gDenom s (List.mem_of_mem_take hs)
    unfold priceAt
    rw [List.getElem?_eq_getElem hk]
    simp only [Option.getD_some]
    have h := barePrice_le 2 4 3 gStages[k].1 gStages[k].2 (by decide) (by omega) (gStages.take k) hden
    have hdR : (30:ℝ)≤gStages[k].2 := by exact_mod_cast hd
    calc _ ≤ _ := h
      _ ≤ _ := by
        norm_num
        rw [div_div]
        rw [mul_comm (↑gStages[k].2 : ℝ) 2]
        rw [← div_div]
        norm_num
        apply (div_le_iff₀ (by linarith : (0:ℝ)<gStages[k].2)).2
        linarith

theorem total_price (T : Finset ℕ) (hT : T.card≤2) (hmem : ∀ k∈T, k<gStages.length) :
    ∑ k∈T, priceAt k ≤ (35:ℝ)/100 :=
  sum_two_prices_bound T hT priceAt price_zero (fun k hk => price_rest k (hmem k hk))

end Centre5ThreePrefix
end NDCSGeneral
