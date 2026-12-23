import NDCS.ListSat7mStates
namespace NDCS.GridSat.Sat7mChunked
open Finset CertStep GridCert GridRun
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem run5 : satGo [7] schedNs 5 4 5 (10 ^ 42) chunk5 1253 st5.1 st5.2.1 st5.2.2.1 st5.2.2.2.1
    st5.2.2.2.2.1 st5.2.2.2.2.2.1 st5.2.2.2.2.2.2 = st6 := by
  decide +kernel
end NDCS.GridSat.Sat7mChunked

