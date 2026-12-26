import NDCSGeneral.BinaryRuleCompactTripleC7
namespace NDCSGeneral
namespace BinaryRuleCheck
namespace compacttriple
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def states9 : States := [((0, 0, 0), 1014561395505563624372208828845104909611), ((0, 1, 0), 5538758235351738433403150561663676153652), ((0, 2, 0), 8107665905800085387422702282343742031810), ((0, 3, 0), 9807925310186038187547736045012875472087)]
theorem check8 : dpRunB .triple tabData bStages chunk8 2004 (store8.take 4) states8 = ((store9.take 4),states9) := by decide +kernel
end compacttriple
end BinaryRuleCheck
end NDCSGeneral
