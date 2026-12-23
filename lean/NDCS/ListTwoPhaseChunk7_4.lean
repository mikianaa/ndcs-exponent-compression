import NDCS.ListTwoPhaseStates7

namespace NDCS.ListInst.Phase7
open Finset GridCase GridBridge GridCert CertStep Mixed GridRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem run4a : phaseGo 6 4 (chunk4.take 125) 1003 st8.1 st8.2.1 st8.2.2=st9 := by decide +kernel

theorem run4b : phaseGo 6 4 (chunk4.drop 125) 1128 st9.1 st9.2.1 st9.2.2=st10 := by decide +kernel

theorem run4 : phaseGo 6 4 chunk4 1003 st8.1 st8.2.1 st8.2.2=st10 := by
  have h := phaseGo_chain 6 4 (chunk4.take 125) (chunk4.drop 125) 1003 1128 (by decide +kernel) st8 st9 st10 run4a run4b
  simpa only [List.take_append_drop] using h

end NDCS.ListInst.Phase7

