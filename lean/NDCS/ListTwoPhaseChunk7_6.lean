import NDCS.ListTwoPhaseStates7

namespace NDCS.ListInst.Phase7
open Finset GridCase GridBridge GridCert CertStep Mixed GridRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem run6a : phaseGo 6 4 (chunk6.take 125) 1503 st12.1 st12.2.1 st12.2.2=st13 := by decide +kernel

theorem run6b : phaseGo 6 4 (chunk6.drop 125) 1628 st13.1 st13.2.1 st13.2.2=st14 := by decide +kernel

theorem run6 : phaseGo 6 4 chunk6 1503 st12.1 st12.2.1 st12.2.2=st14 := by
  have h := phaseGo_chain 6 4 (chunk6.take 125) (chunk6.drop 125) 1503 1628 (by decide +kernel) st12 st13 st14 run6a run6b
  simpa only [List.take_append_drop] using h

end NDCS.ListInst.Phase7

