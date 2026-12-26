import NDCSGeneral.BinaryRuleCompactTripleG0
namespace NDCSGeneral
namespace BinaryRuleCheck
namespace compacttriple
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def states6 : States := [((0, 0, 0), 1012715230484126282033701734467640246715), ((0, 1, 0), 5521207639612422483059300797106006686633), ((0, 2, 0), 8077976800880131417635051100109961227530), ((0, 3, 0), 9768589570403123629005377079793572963690)]
theorem check5 : dpRunB .triple tabData bStages chunk5 1254 (store5.take 4) states5 = ((store6.take 4),states6) := by decide +kernel
end compacttriple
end BinaryRuleCheck
end NDCSGeneral
