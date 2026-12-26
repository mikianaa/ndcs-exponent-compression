import NDCSGeneral.BinaryRuleCompactTripleC5
namespace NDCSGeneral
namespace BinaryRuleCheck
namespace compacttriple
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def states7 : States := [((0, 0, 0), 1013564260404706896179573178299759708994), ((0, 1, 0), 5528630383589797670207630196372244831562), ((0, 2, 0), 8089948468246428697965085229531096278682), ((0, 3, 0), 9784450668640479302705524189628428275039)]
theorem check6 : dpRunB .triple tabData bStages chunk6 1504 (store6.take 4) states6 = ((store7.take 4),states7) := by decide +kernel
end compacttriple
end BinaryRuleCheck
end NDCSGeneral
