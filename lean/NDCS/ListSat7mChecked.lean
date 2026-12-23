import NDCS.ListSat7mChunk0
import NDCS.ListSat7mChunk1
import NDCS.ListSat7mChunk2
import NDCS.ListSat7mChunk3
import NDCS.ListSat7mChunk4
import NDCS.ListSat7mChunk5
import NDCS.ListSat7mChunk6
import NDCS.ListSat7mChunk7
import NDCS.ListSat7mChunk8
import NDCS.ListSat7mChunk9
namespace NDCS
namespace GridSat
namespace Sat7mChunked
open Finset CertStep GridCert GridRun
theorem st0_eq : st0 = (initial (10 ^ 42) 45, initial (10 ^ 42) 45, initial (10 ^ 42) 45, 0, 0,
    0, List.replicate (5 + 1) 0) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The whole finite part, from `initial`. -/
theorem run : satGo [7] schedNs 5 4 5 (10 ^ 42) stagePrimes 3 (initial (10 ^ 42) 45)
    (initial (10 ^ 42) 45) (initial (10 ^ 42) 45) 0 0 0 (List.replicate (5 + 1) 0) = st10 := by
  rw [stagePrimes_eq]
  have h := 
    (satGo_chain _ _ _ _ _ _ chunk0 _ 3 253 (by decide +kernel) st0 st1 st10 run0
    (satGo_chain _ _ _ _ _ _ chunk1 _ 253 503 (by decide +kernel) st1 st2 st10 run1
    (satGo_chain _ _ _ _ _ _ chunk2 _ 503 753 (by decide +kernel) st2 st3 st10 run2
    (satGo_chain _ _ _ _ _ _ chunk3 _ 753 1003 (by decide +kernel) st3 st4 st10 run3
    (satGo_chain _ _ _ _ _ _ chunk4 _ 1003 1253 (by decide +kernel) st4 st5 st10 run4
    (satGo_chain _ _ _ _ _ _ chunk5 _ 1253 1503 (by decide +kernel) st5 st6 st10 run5
    (satGo_chain _ _ _ _ _ _ chunk6 _ 1503 1753 (by decide +kernel) st6 st7 st10 run6
    (satGo_chain _ _ _ _ _ _ chunk7 _ 1753 2003 (by decide +kernel) st7 st8 st10 run7
    (satGo_chain _ _ _ _ _ _ chunk8 _ 2003 2253 (by decide +kernel) st8 st9 st10 run8 run9)))))))))
  rw [st0_eq] at h
  exact h

/-- The truncation program over all stages. -/
theorem trunc_run : truncGo (rowsS (satRows 5 4)) 45 (10 ^ 42) [7] schedNs stagePrimes 3
    (10 ^ 42) 0 = (4130291983953510874977300255830588949145293441458, 4764508280955067397375) := by
  rw [stagePrimes_eq]
  decide +kernel

/-- The truncation term is below `EPS · r` (`EPS = 10^33`). -/
theorem acc_lt : 4764508280955067397375 < 10 ^ 33 * 6 := by norm_num

/-- The final `base`, `tot` and `g_cap`. -/
theorem st10_vals : st10.2.2.2.2.1 = 5177115262697990486019910912863215799179945 ∧
    st10.2.2.2.2.2.1 = 3220042090480147058301556379142856146253718 ∧
    st10.2.2.2.2.2.2.getD 5 0 = 2097856718444953739071386130209659621424323 := by
  decide +kernel

/-- With the continuation term and `EPS` of `single()` (tails of schedule `ns` in
`general17_certificate.json`: `tails[1] = 403494446034572576667651470240264315319`, `tails[5] = 40775815208217771894121043060455806601840`), the finite part
reproduces the certificate entry `7m_sat` exactly. -/
theorem python_value :
    cdiv (5177115262697990486019910912863215799179945 - (3220042090480147058301556379142856146253718 - 2097856718444953739071386130209659621424323) + 5 * 403494446034572576667651470240264315319 + 40775815208217771894121043060455806601840) 6 + 10 ^ 33 =
      682953864016864633594533327390279400421498 := by
  norm_num [cdiv]

/-- The assertion of `single()`: no later non-skipped stage is more probable than any of the first
`5` (the positions placed into `Q`). -/
theorem most_probable : mostProbable 5 (stageXY [7] schedNs stagePrimes 3) = true := by
  rw [stagePrimes_eq]
  decide +kernel

/-- **Finite part of `7m_sat`.** For every truncation `M ≥ 45` and every choice `excl` of at most
`5` non-skipped stages at which the deduction is not applied, `10^42` times the exact
saturated cost (full cost of the two rows minus the deduction of `eq:sat` with the first `5`
non-skipped stages in `Q`; laws started at `J' = 0`, stages `3 ≤ k ≤ 2500`) is at most
`base - tot + g_cap + acc`. -/
theorem finite_bound (excl : ℕ → Bool) (hex : exclCount [7] excl stagePrimes 3 ≤ 5)
    (M : ℕ) (hM : 45 ≤ M) :
    (10 ^ 42 : ℝ) * (satFull [7] schedNs 5 4 (range M) stagePrimes 3 delta0 -
        satDed [7] schedNs 4 5 45 excl stagePrimes 3 0 delta0 delta0) ≤
      (5177115262697990486019910912863215799179945 : ℝ) - 3220042090480147058301556379142856146253718 + 2097856718444953739071386130209659621424323 + 4764508280955067397375 := by
  have h := sat_total [7] schedNs 5 4 5 (10 ^ 42) 45 (by norm_num) (by norm_num)
    stagePrimes 3 stagePrimes_ge excl hex M hM
  rw [run, trunc_run] at h
  obtain ⟨e1, e2, e3⟩ := st10_vals
  rw [e1, e2, e3] at h
  push_cast at h
  rw [show (10 : ℝ) ^ 42 = 1000000000000000000000000000000000000000000 by norm_num]
  exact h

end Sat7mChunked

end GridSat

end NDCS

