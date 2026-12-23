import NDCS.ListSat7mStates
namespace NDCS.GridSat.Sat7mChunked
open Finset CertStep GridCert GridRun
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem run8 : satGo [7] schedNs 5 4 5 (10 ^ 42) chunk8 2003 st8.1 st8.2.1 st8.2.2.1 st8.2.2.2.1
    st8.2.2.2.2.1 st8.2.2.2.2.2.1 st8.2.2.2.2.2.2 = st9 := by
  decide +kernel
end NDCS.GridSat.Sat7mChunked

