import NDCSGeneral.BinaryRuleShortPairC0
namespace NDCSGeneral
namespace BinaryRuleCheck
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace shortpair
def states2 : States := [((0, 0, 0), 1003443583883039310047125999756216662010), ((0, 1, 0), 5437368442469253249851002204243028748286), ((0, 2, 0), 9180685307157604385383564722921049181416)]
theorem check1 : dpRunB .pair tabData bStages chunk1 254 (store1.take 3) states1 = ((store2.take 3),states2) := by decide +kernel
end shortpair
end BinaryRuleCheck
end NDCSGeneral
