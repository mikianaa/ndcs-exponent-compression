import NDCS.ListTwoPhaseStates5

namespace NDCS.ListInst.Phase5
open Finset GridCase GridBridge GridCert CertStep Mixed GridRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem run1a : phaseGo 4 3 (chunk1.take 125) 253 st2.1 st2.2.1 st2.2.2=st3 := by decide +kernel

theorem run1b : phaseGo 4 3 (chunk1.drop 125) 378 st3.1 st3.2.1 st3.2.2=st4 := by decide +kernel

theorem run1 : phaseGo 4 3 chunk1 253 st2.1 st2.2.1 st2.2.2=st4 := by
  have h := phaseGo_chain 4 3 (chunk1.take 125) (chunk1.drop 125) 253 378 (by decide +kernel) st2 st3 st4 run1a run1b
  simpa only [List.take_append_drop] using h

end NDCS.ListInst.Phase5

