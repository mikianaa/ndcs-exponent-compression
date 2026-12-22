/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: the list certificates with the kernel-checked continuation term

For each of the eight labels of `no_singleton` (`verification/experiments/verify_general.py`), the
finite part on the stages `3 ≤ k ≤ N = 2500` (`finite_bound` of `NDCS/ListRunValue<label>.lean`,
`W` times the paper's displayed sum of Section 6.2 over these stages) plus the kernel-checked
continuation term `contTail 4 massesN momentN` (`NDCS/ListRunTail.lean`: by `list_tail_bound` it bounds
`W` times the expected cost of all stages beyond `N` at the input `4 · 2^{J'}`, `J' < 45`) plus
`EPS = 10^33` is at most the certificate value `list_<rule>` of `general17_certificate.json`
(`certificate_le_<label>`), and all eight are below `0.998 W` (`lists_lt`).

Only the numbers are combined here: that the paper's list cost splits into the finite sum, the
continuation at `4 · 2^{J'}` and the truncation `J' ≥ 45` covered by `EPS` is the mathematical part
of gaps 3 and 6 of `lean/ROADMAP.md`.
-/
import NDCS.ListRunValueRank4
import NDCS.ListRunValueTriple
import NDCS.ListRunValuePair
import NDCS.ListRunValueFork
import NDCS.ListRunValueTriangle
import NDCS.ListRunValueStar3
import NDCS.ListRunValueStar4
import NDCS.ListRunValueStar5
import NDCS.ListRunTail

namespace NDCS

namespace ListProg

namespace Run

/-- `list_rank43`: finite part `ValueRank4.finite_bound` plus continuation plus `EPS`. -/
theorem certificate_le_rank4 :
    (725386857493172892291457873398473252508080 : ℕ) + ContRun.contTail 4 massesN momentN + 10 ^ 33 ≤ 744050130514438109090686126730420142614245 := by
  rw [contTail_eq]; norm_num

/-- `list_triple3`: finite part `ValueTriple.finite_bound` plus continuation plus `EPS`. -/
theorem certificate_le_triple :
    (964851498964172557790669565870604095503152 : ℕ) + ContRun.contTail 4 massesN momentN + 10 ^ 33 ≤ 983514771985437774589897819202550985609317 := by
  rw [contTail_eq]; norm_num

/-- `list_pair3`: finite part `ValuePair.finite_bound` plus continuation plus `EPS`. -/
theorem certificate_le_pair :
    (978518012284087612765957766880309056515377 : ℕ) + ContRun.contTail 4 massesN momentN + 10 ^ 33 ≤ 997181285305352829565186020212255946621542 := by
  rw [contTail_eq]; norm_num

/-- `list_fork3`: finite part `ValueFork.finite_bound` plus continuation plus `EPS`. -/
theorem certificate_le_fork :
    (942900975140375497464851772941086203838716 : ℕ) + ContRun.contTail 4 massesN momentN + 10 ^ 33 ≤ 961564248161640714264080026273033093944881 := by
  rw [contTail_eq]; norm_num

/-- `list_triangle3`: finite part `ValueTriangle.finite_bound` plus continuation plus `EPS`. -/
theorem certificate_le_triangle :
    (814355589999326369051134673916092700881495 : ℕ) + ContRun.contTail 4 massesN momentN + 10 ^ 33 ≤ 833018863020591585850362927248039590987660 := by
  rw [contTail_eq]; norm_num

/-- `list_star3`: finite part `ValueStar3.finite_bound` plus continuation plus `EPS`. -/
theorem certificate_le_star3 :
    (971021413551790680813521910213374429191002 : ℕ) + ContRun.contTail 4 massesN momentN + 10 ^ 33 ≤ 989684686573055897612750163545321319297167 := by
  rw [contTail_eq]; norm_num

/-- `list_star4`: finite part `ValueStar4.finite_bound` plus continuation plus `EPS`. -/
theorem certificate_le_star4 :
    (932866766015594160951781270596003675873119 : ℕ) + ContRun.contTail 4 massesN momentN + 10 ^ 33 ≤ 951530039036859377751009523927950565979284 := by
  rw [contTail_eq]; norm_num

/-- `list_star5`: finite part `ValueStar5.finite_bound` plus continuation plus `EPS`. -/
theorem certificate_le_star5 :
    (842307990791609593293539842701005930180658 : ℕ) + ContRun.contTail 4 massesN momentN + 10 ^ 33 ≤ 860971263812874810092768096032952820286823 := by
  rw [contTail_eq]; norm_num

/-- All eight list values of the certificate are below `0.998 W`. -/
theorem lists_lt : 1000 * 744050130514438109090686126730420142614245 < 998 * 10 ^ 42 ∧
    1000 * 983514771985437774589897819202550985609317 < 998 * 10 ^ 42 ∧
    1000 * 997181285305352829565186020212255946621542 < 998 * 10 ^ 42 ∧
    1000 * 961564248161640714264080026273033093944881 < 998 * 10 ^ 42 ∧
    1000 * 833018863020591585850362927248039590987660 < 998 * 10 ^ 42 ∧
    1000 * 989684686573055897612750163545321319297167 < 998 * 10 ^ 42 ∧
    1000 * 951530039036859377751009523927950565979284 < 998 * 10 ^ 42 ∧
    1000 * 860971263812874810092768096032952820286823 < 998 * 10 ^ 42 := by
  norm_num

end Run

end ListProg

end NDCS
