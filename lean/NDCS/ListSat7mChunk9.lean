import NDCS.ListSat7mStates
namespace NDCS.GridSat.Sat7mChunked
open Finset CertStep GridCert GridRun
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem run9 : satGo [7] schedNs 5 4 5 (10 ^ 42) chunk9 2253 st9.1 st9.2.1 st9.2.2.1 st9.2.2.2.1
    st9.2.2.2.2.1 st9.2.2.2.2.2.1 st9.2.2.2.2.2.2 = st10 := by
  decide +kernel
end NDCS.GridSat.Sat7mChunked

