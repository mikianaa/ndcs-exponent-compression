import NDCSGeneral.BinaryRuleCompactTripleC10
namespace NDCSGeneral
namespace BinaryRuleCheck
namespace compacttriple
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def states12 : States := [((0, 0, 0), 1015623984281978042675427545335053468790), ((0, 1, 0), 5547231881717622014700852349390922612652), ((0, 2, 0), 8123062347139648609185997355251414435243), ((0, 3, 0), 9829260505394802265875604950092389096402)]
theorem check11 : dpRunB .triple tabData bStages chunk11 2754 (store11.take 4) states11 = ((store12.take 4),states12) := by decide +kernel
end compacttriple
end BinaryRuleCheck
end NDCSGeneral
