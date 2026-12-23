import NDCS.ListTwoPhaseChunk7_0
import NDCS.ListTwoPhaseChunk7_1
import NDCS.ListTwoPhaseChunk7_2
import NDCS.ListTwoPhaseChunk7_3
import NDCS.ListTwoPhaseChunk7_4
import NDCS.ListTwoPhaseChunk7_5
import NDCS.ListTwoPhaseChunk7_6
import NDCS.ListTwoPhaseChunk7_7
import NDCS.ListTwoPhaseChunk7_8
import NDCS.ListTwoPhaseChunk7_9

namespace NDCS.ListInst.Phase7
open Finset GridCase GridBridge GridCert CertStep Mixed GridRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem run : phaseGo 6 4 stagePrimes 3 (initial (10^42) 24) 0 0=st20 := by
  rw [stagePrimes_eq]
  exact (phaseGo_chain _ _ chunk0 _ 3 253 (by decide +kernel) st0 st2 st20 run0
    (phaseGo_chain _ _ chunk1 _ 253 503 (by decide +kernel) st2 st4 st20 run1
    (phaseGo_chain _ _ chunk2 _ 503 753 (by decide +kernel) st4 st6 st20 run2
    (phaseGo_chain _ _ chunk3 _ 753 1003 (by decide +kernel) st6 st8 st20 run3
    (phaseGo_chain _ _ chunk4 _ 1003 1253 (by decide +kernel) st8 st10 st20 run4
    (phaseGo_chain _ _ chunk5 _ 1253 1503 (by decide +kernel) st10 st12 st20 run5
    (phaseGo_chain _ _ chunk6 _ 1503 1753 (by decide +kernel) st12 st14 st20 run6
    (phaseGo_chain _ _ chunk7 _ 1753 2003 (by decide +kernel) st14 st16 st20 run7
    (phaseGo_chain _ _ chunk8 _ 2003 2253 (by decide +kernel) st16 st18 st20 run8
    run9)))))))))

theorem bound (d : ℕ) (hd : 7≤d) :
    (10^42:ℝ)*phaseEx 6 4 d 24 stagePrimes 3 GridCert.delta0≤66612253077774143743707192792080114169522052 := by
  have h := phase_initial 6 4 d (10^42) 24 hd (by norm_num) stagePrimes
    (fun q hq=>by have := stagePrimes_ge q hq; omega)
  rw [run] at h
  have he : max st20.2.1 st20.2.2=66612253077774143743707192792080114169522052 := rfl
  rw [he] at h
  exact_mod_cast h

end NDCS.ListInst.Phase7

