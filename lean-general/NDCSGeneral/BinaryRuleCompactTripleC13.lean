import NDCSGeneral.BinaryRuleCompactTripleC12
namespace NDCSGeneral
namespace BinaryRuleCheck
namespace compacttriple
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def states14 : States := [((0, 0, 0), 1016052942184179270656129895858528723873), ((0, 1, 0), 5551447449267941393393925975410040058621), ((0, 2, 0), 8129970074162211905824733807571316569395), ((0, 3, 0), 9838231473346023024239348673510870393542)]
theorem check13 : dpRunB .triple tabData bStages chunk13 3254 (store13.take 4) states13 = ((store14.take 4),states14) := by decide +kernel
end compacttriple
end BinaryRuleCheck
end NDCSGeneral
