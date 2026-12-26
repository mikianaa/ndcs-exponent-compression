import NDCSGeneral.BinaryRuleCompactTripleC11
namespace NDCSGeneral
namespace BinaryRuleCheck
namespace compacttriple
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def states13 : States := [((0, 0, 0), 1015868287632573465542050129037444113205), ((0, 1, 0), 5549486027664926154786688131970982511405), ((0, 2, 0), 8126698020172760634101781871278020769259), ((0, 3, 0), 9833998347683214462189596291217438624724)]
theorem check12 : dpRunB .triple tabData bStages chunk12 3004 (store12.take 4) states12 = ((store13.take 4),states13) := by decide +kernel
end compacttriple
end BinaryRuleCheck
end NDCSGeneral
