import NDCS.ListTwoPhaseStates7

namespace NDCS.ListInst.Phase7
open Finset GridCase GridBridge GridCert CertStep Mixed GridRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem run0a : phaseGo 6 4 (chunk0.take 125) 3 st0.1 st0.2.1 st0.2.2=st1 := by decide +kernel

theorem run0b : phaseGo 6 4 (chunk0.drop 125) 128 st1.1 st1.2.1 st1.2.2=st2 := by decide +kernel

theorem run0 : phaseGo 6 4 chunk0 3 st0.1 st0.2.1 st0.2.2=st2 := by
  have h := phaseGo_chain 6 4 (chunk0.take 125) (chunk0.drop 125) 3 128 (by decide +kernel) st0 st1 st2 run0a run0b
  simpa only [List.take_append_drop] using h

end NDCS.ListInst.Phase7

