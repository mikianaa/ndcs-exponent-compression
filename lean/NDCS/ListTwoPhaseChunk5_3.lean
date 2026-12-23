import NDCS.ListTwoPhaseStates5

namespace NDCS.ListInst.Phase5
open Finset GridCase GridBridge GridCert CertStep Mixed GridRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem run3a : phaseGo 4 3 (chunk3.take 125) 753 st6.1 st6.2.1 st6.2.2=st7 := by decide +kernel

theorem run3b : phaseGo 4 3 (chunk3.drop 125) 878 st7.1 st7.2.1 st7.2.2=st8 := by decide +kernel

theorem run3 : phaseGo 4 3 chunk3 753 st6.1 st6.2.1 st6.2.2=st8 := by
  have h := phaseGo_chain 4 3 (chunk3.take 125) (chunk3.drop 125) 753 878 (by decide +kernel) st6 st7 st8 run3a run3b
  simpa only [List.take_append_drop] using h

end NDCS.ListInst.Phase5

