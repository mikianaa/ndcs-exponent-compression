import NDCS.ListSat7mStates
namespace NDCS.GridSat.Sat7mChunked
open Finset CertStep GridCert GridRun
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem run0 : satGo [7] schedNs 5 4 5 (10 ^ 42) chunk0 3 st0.1 st0.2.1 st0.2.2.1 st0.2.2.2.1
    st0.2.2.2.2.1 st0.2.2.2.2.2.1 st0.2.2.2.2.2.2 = st1 := by
  decide +kernel
end NDCS.GridSat.Sat7mChunked

