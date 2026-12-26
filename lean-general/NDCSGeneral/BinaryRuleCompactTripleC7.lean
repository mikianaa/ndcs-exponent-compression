import NDCSGeneral.BinaryRuleCompactTripleC6
namespace NDCSGeneral
namespace BinaryRuleCheck
namespace compacttriple
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def states8 : States := [((0, 0, 0), 1014109928624854294420463905552861217705), ((0, 1, 0), 5534480528995209013151953149760945037253), ((0, 2, 0), 8099815071353480683450951888516902416282), ((0, 3, 0), 9797292275204216190643983735681715882483)]
theorem check7 : dpRunB .triple tabData bStages chunk7 1754 (store7.take 4) states7 = ((store8.take 4),states8) := by decide +kernel
end compacttriple
end BinaryRuleCheck
end NDCSGeneral
