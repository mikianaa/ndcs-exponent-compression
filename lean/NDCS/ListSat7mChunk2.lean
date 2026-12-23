import NDCS.ListSat7mStates
namespace NDCS.GridSat.Sat7mChunked
open Finset CertStep GridCert GridRun
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem run2 : satGo [7] schedNs 5 4 5 (10 ^ 42) chunk2 503 st2.1 st2.2.1 st2.2.2.1 st2.2.2.2.1
    st2.2.2.2.2.1 st2.2.2.2.2.2.1 st2.2.2.2.2.2.2 = st3 := by
  decide +kernel
end NDCS.GridSat.Sat7mChunked

