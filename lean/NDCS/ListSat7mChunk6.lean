import NDCS.ListSat7mStates
namespace NDCS.GridSat.Sat7mChunked
open Finset CertStep GridCert GridRun
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem run6 : satGo [7] schedNs 5 4 5 (10 ^ 42) chunk6 1503 st6.1 st6.2.1 st6.2.2.1 st6.2.2.2.1
    st6.2.2.2.2.1 st6.2.2.2.2.2.1 st6.2.2.2.2.2.2 = st7 := by
  decide +kernel
end NDCS.GridSat.Sat7mChunked

