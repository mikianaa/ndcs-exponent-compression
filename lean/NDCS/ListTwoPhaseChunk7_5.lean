import NDCS.ListTwoPhaseStates7

namespace NDCS.ListInst.Phase7
open Finset GridCase GridBridge GridCert CertStep Mixed GridRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem run5a : phaseGo 6 4 (chunk5.take 125) 1253 st10.1 st10.2.1 st10.2.2=st11 := by decide +kernel

theorem run5b : phaseGo 6 4 (chunk5.drop 125) 1378 st11.1 st11.2.1 st11.2.2=st12 := by decide +kernel

theorem run5 : phaseGo 6 4 chunk5 1253 st10.1 st10.2.1 st10.2.2=st12 := by
  have h := phaseGo_chain 6 4 (chunk5.take 125) (chunk5.drop 125) 1253 1378 (by decide +kernel) st10 st11 st12 run5a run5b
  simpa only [List.take_append_drop] using h

end NDCS.ListInst.Phase7

