import NDCSGeneral.BinaryRuleCompactTripleC9
namespace NDCSGeneral
namespace BinaryRuleCheck
namespace compacttriple
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def states11 : States := [((0, 0, 0), 1015322967178086180918619262824500952245), ((0, 1, 0), 5544694211799262859130141093715691563394), ((0, 2, 0), 8118931369441464525376722550319337534764), ((0, 3, 0), 9823659095262258700467734160377942159602)]
theorem check10 : dpRunB .triple tabData bStages chunk10 2504 (store10.take 4) states10 = ((store11.take 4),states11) := by decide +kernel
end compacttriple
end BinaryRuleCheck
end NDCSGeneral
