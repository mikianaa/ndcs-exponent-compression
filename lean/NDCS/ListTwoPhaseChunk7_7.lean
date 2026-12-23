import NDCS.ListTwoPhaseStates7

namespace NDCS.ListInst.Phase7
open Finset GridCase GridBridge GridCert CertStep Mixed GridRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem run7a : phaseGo 6 4 (chunk7.take 125) 1753 st14.1 st14.2.1 st14.2.2=st15 := by decide +kernel

theorem run7b : phaseGo 6 4 (chunk7.drop 125) 1878 st15.1 st15.2.1 st15.2.2=st16 := by decide +kernel

theorem run7 : phaseGo 6 4 chunk7 1753 st14.1 st14.2.1 st14.2.2=st16 := by
  have h := phaseGo_chain 6 4 (chunk7.take 125) (chunk7.drop 125) 1753 1878 (by decide +kernel) st14 st15 st16 run7a run7b
  simpa only [List.take_append_drop] using h

end NDCS.ListInst.Phase7

