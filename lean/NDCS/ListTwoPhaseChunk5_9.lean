import NDCS.ListTwoPhaseStates5

namespace NDCS.ListInst.Phase5
open Finset GridCase GridBridge GridCert CertStep Mixed GridRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem run9a : phaseGo 4 3 (chunk9.take 125) 2253 st18.1 st18.2.1 st18.2.2=st19 := by decide +kernel

theorem run9b : phaseGo 4 3 (chunk9.drop 125) 2378 st19.1 st19.2.1 st19.2.2=st20 := by decide +kernel

theorem run9 : phaseGo 4 3 chunk9 2253 st18.1 st18.2.1 st18.2.2=st20 := by
  have h := phaseGo_chain 4 3 (chunk9.take 125) (chunk9.drop 125) 2253 2378 (by decide +kernel) st18 st19 st20 run9a run9b
  simpa only [List.take_append_drop] using h

end NDCS.ListInst.Phase5

