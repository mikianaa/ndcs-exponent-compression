import NDCS.ListTwoPhaseStates5

namespace NDCS.ListInst.Phase5
open Finset GridCase GridBridge GridCert CertStep Mixed GridRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem run8a : phaseGo 4 3 (chunk8.take 125) 2003 st16.1 st16.2.1 st16.2.2=st17 := by decide +kernel

theorem run8b : phaseGo 4 3 (chunk8.drop 125) 2128 st17.1 st17.2.1 st17.2.2=st18 := by decide +kernel

theorem run8 : phaseGo 4 3 chunk8 2003 st16.1 st16.2.1 st16.2.2=st18 := by
  have h := phaseGo_chain 4 3 (chunk8.take 125) (chunk8.drop 125) 2003 2128 (by decide +kernel) st16 st17 st18 run8a run8b
  simpa only [List.take_append_drop] using h

end NDCS.ListInst.Phase5

