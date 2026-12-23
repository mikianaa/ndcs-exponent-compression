import NDCS.ListSat7mStates
namespace NDCS.GridSat.Sat7mChunked
open Finset CertStep GridCert GridRun
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem run3 : satGo [7] schedNs 5 4 5 (10 ^ 42) chunk3 753 st3.1 st3.2.1 st3.2.2.1 st3.2.2.2.1
    st3.2.2.2.2.1 st3.2.2.2.2.2.1 st3.2.2.2.2.2.2 = st4 := by
  decide +kernel
end NDCS.GridSat.Sat7mChunked

