import NDCSGeneral.BinaryRuleCompactTripleC8
namespace NDCSGeneral
namespace BinaryRuleCheck
namespace compacttriple
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def states10 : States := [((0, 0, 0), 1014966578571631182926333278360688758538), ((0, 1, 0), 5541871463374937972275050758550965450226), ((0, 2, 0), 8113806117295183540300976040628540032185), ((0, 3, 0), 9816549740974468664222569658387239970701)]
theorem check9 : dpRunB .triple tabData bStages chunk9 2254 (store9.take 4) states9 = ((store10.take 4),states10) := by decide +kernel
end compacttriple
end BinaryRuleCheck
end NDCSGeneral
