/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 7: the numeric `mixed7` inequality

In `mixed7` (paper, Section 7) the extra class modulo `7` is charged by the Lipschitz bound
`2/D_7 = 1/6` (`Mixed.lipschitz_7`), the two lists centred at `7` by the tripled estimate `7m` or its
saturated version `7m_sat`, and the singleton-free list by the list estimates; the convex average of
Section 6 gives the total

`1/6 + (2 max(U_7m, U_7m_sat) + max U_list)/3`.

`verify_general.py` computes `mixed7 = ⌈(max(list) + 2 max(7m, 7m_sat)) / 3⌉ + ⌈W/6⌉` (scaled by
`W = 10^42`). This file takes the certificate entries of
`verification/results/general17_certificate.json` and proves:

* `mixed7_python`: the integer formula of the Python code gives exactly the entry `mixed7`;
* `mixed7_real`: the real total above, with the certificate entries, is at most `mixed7 / W`;
* `mixed7_lt`: `mixed7 / W < 0.999` (the certificate's acceptance test);
* `mixed7_mono`: the same bound for any real values `u₇ ≤ U_7m/W`, `s₇ ≤ U_7m_sat/W` and list values
  `ℓ_i ≤ U_list,i/W`. This is the form used downstream: the Lean proofs of the entries `7m`,
  `7m_sat` and `list_*` (finite parts in `NDCS/GridRun7m.lean`, the saturation and list files, with
  the continuation of `NDCS/ContRun.lean`) give values at most the certificate entries, and
  `mixed7_mono` turns them into a bound below `0.999` for the `mixed7` case of the routing.

What is *not* proved here: that these entries are upper bounds for the corresponding costs (that
is the content of the other certificate files), and the combinatorial reduction of Section 7 (one
extra class modulo `7`, two `7`-centred lists, one singleton-free list, at most five outside primes in
pairs `7q^e`). The arithmetic facts used in that reduction are in `NDCS/MixedLemmas.lean`.
-/
import NDCS.CertStep

namespace NDCS

namespace Mixed

open CertStep

/-- The scale `W = 10^42`. -/
def Wm : ℕ := 10 ^ 42

/-- Certificate entry `7m`. -/
def U7m : ℕ := 728967469591113894376298161727955491752624

/-- Certificate entry `7m_sat`. -/
def U7msat : ℕ := 682953864016864633594533327390279400421498

/-- Certificate entries `list_*` (rank43, triple3, pair3, fork3, triangle3, star3, star4, star5). -/
def Ulist : List ℕ :=
  [744050130514438109090686126730420142614245, 983514771985437774589897819202550985609317,
    997181285305352829565186020212255946621542, 961564248161640714264080026273033093944881,
    833018863020591585850362927248039590987660, 989684686573055897612750163545321319297167,
    951530039036859377751009523927950565979284, 860971263812874810092768096032952820286823]

/-- The largest list entry (`list_pair3`). -/
def UlistMax : ℕ := 997181285305352829565186020212255946621542

/-- Certificate entry `mixed7`. -/
def Umixed7 : ℕ := 985038741495860206105927447889388976708931

theorem UlistMax_max : ∀ u ∈ Ulist, u ≤ UlistMax := by decide

theorem UlistMax_mem : UlistMax ∈ Ulist := by decide

/-- **The Python formula** `ceil(max(ns) + 2 max(7m, 7m_sat), 3) + ceil(W, 6)` gives the entry. -/
theorem mixed7_python : cdiv (UlistMax + 2 * max U7m U7msat) 3 + cdiv Wm 6 = Umixed7 := by
  norm_num [cdiv, UlistMax, U7m, U7msat, Wm, Umixed7]

/-- **The real total.** `1/6 + (2 max(U_7m, U_7m_sat) + max U_list)/3 ≤ mixed7` (all over `W`). -/
theorem mixed7_real :
    1 / 6 + (2 * max ((U7m : ℝ) / Wm) ((U7msat : ℝ) / Wm) + (UlistMax : ℝ) / Wm) / 3 ≤
      (Umixed7 : ℝ) / Wm := by
  norm_num [U7m, U7msat, UlistMax, Umixed7, Wm]

/-- **Acceptance.** `mixed7 / W < 0.999`. -/
theorem mixed7_lt : (Umixed7 : ℝ) / Wm < 999 / 1000 := by
  norm_num [Umixed7, Wm]

/-- **Monotone form.** For any values below the certificate entries, the `mixed7` total is below
`mixed7 / W < 0.999`. -/
theorem mixed7_mono (u s : ℝ) (ℓ : List ℝ) (hu : u ≤ (U7m : ℝ) / Wm) (hs : s ≤ (U7msat : ℝ) / Wm)
    (m : ℝ) (hm : ∀ x ∈ ℓ, x ≤ m) (hmU : m ≤ (UlistMax : ℝ) / Wm) (x : ℝ) (hx : x ∈ ℓ) :
    1 / 6 + (2 * max u s + x) / 3 ≤ (Umixed7 : ℝ) / Wm ∧ 1 / 6 + (2 * max u s + x) / 3 < 999 / 1000 := by
  have h1 : max u s ≤ max ((U7m : ℝ) / Wm) ((U7msat : ℝ) / Wm) := max_le_max hu hs
  have h2 : x ≤ (UlistMax : ℝ) / Wm := le_trans (hm x hx) hmU
  have h3 := mixed7_real
  have h4 := mixed7_lt
  constructor <;> linarith

end Mixed

end NDCS
