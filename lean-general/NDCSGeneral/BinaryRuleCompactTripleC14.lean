import NDCSGeneral.BinaryRuleCompactTripleC13
namespace NDCSGeneral
namespace BinaryRuleCheck
namespace compacttriple
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def states15 : States := [((0, 0, 0), 1016203353497887670805494261372575033729), ((0, 1, 0), 5553142088488041873322344725957881825703), ((0, 2, 0), 8132906588183050912944912719364135635444), ((0, 3, 0), 9842099531592515339611761589467168277192)]
theorem check14 : dpRunB .triple tabData bStages chunk14 3504 (store14.take 4) states14 = ((store15.take 4),states15) := by decide +kernel
end compacttriple
end BinaryRuleCheck
end NDCSGeneral
