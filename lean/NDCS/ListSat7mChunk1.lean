import NDCS.ListSat7mStates
namespace NDCS.GridSat.Sat7mChunked
open Finset CertStep GridCert GridRun
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem run1 : satGo [7] schedNs 5 4 5 (10 ^ 42) chunk1 253 st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1
    st1.2.2.2.2.1 st1.2.2.2.2.2.1 st1.2.2.2.2.2.2 = st2 := by
  decide +kernel
end NDCS.GridSat.Sat7mChunked

