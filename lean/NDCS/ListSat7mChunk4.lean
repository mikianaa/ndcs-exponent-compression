import NDCS.ListSat7mStates
namespace NDCS.GridSat.Sat7mChunked
open Finset CertStep GridCert GridRun
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem run4 : satGo [7] schedNs 5 4 5 (10 ^ 42) chunk4 1003 st4.1 st4.2.1 st4.2.2.1 st4.2.2.2.1
    st4.2.2.2.2.1 st4.2.2.2.2.2.1 st4.2.2.2.2.2.2 = st5 := by
  decide +kernel
end NDCS.GridSat.Sat7mChunked

