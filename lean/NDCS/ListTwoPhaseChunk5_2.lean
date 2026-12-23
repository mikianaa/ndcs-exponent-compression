import NDCS.ListTwoPhaseStates5

namespace NDCS.ListInst.Phase5
open Finset GridCase GridBridge GridCert CertStep Mixed GridRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem run2a : phaseGo 4 3 (chunk2.take 125) 503 st4.1 st4.2.1 st4.2.2=st5 := by decide +kernel

theorem run2b : phaseGo 4 3 (chunk2.drop 125) 628 st5.1 st5.2.1 st5.2.2=st6 := by decide +kernel

theorem run2 : phaseGo 4 3 chunk2 503 st4.1 st4.2.1 st4.2.2=st6 := by
  have h := phaseGo_chain 4 3 (chunk2.take 125) (chunk2.drop 125) 503 628 (by decide +kernel) st4 st5 st6 run2a run2b
  simpa only [List.take_append_drop] using h

end NDCS.ListInst.Phase5

