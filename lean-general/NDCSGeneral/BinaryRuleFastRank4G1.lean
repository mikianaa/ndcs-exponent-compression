import NDCSGeneral.BinaryRuleFastRank4G0
namespace NDCSGeneral
namespace BinaryRuleCheck
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace fastrank4
def states6 : States := [((0, 0, 0), 7248181750361637866847059583518869990552)]
theorem check5 : dpRunB .rank4 tabData bStages chunk5 1254 store5 states5 = (store6,states6) := by decide +kernel
def states7 : States := [((0, 0, 0), 7282263919536005427490528362447468103749)]
theorem check6 : dpRunB .rank4 tabData bStages chunk6 1504 store6 states6 = (store7,states7) := by decide +kernel
def states8 : States := [((0, 0, 0), 7305223031605015172748713081232891270383)]
theorem check7 : dpRunB .rank4 tabData bStages chunk7 1754 store7 states7 = (store8,states8) := by decide +kernel
def states9 : States := [((0, 0, 0), 7324896720407125841606274611154976336033)]
theorem check8 : dpRunB .rank4 tabData bStages chunk8 2004 store8 states8 = (store9,states9) := by decide +kernel
def states10 : States := [((0, 0, 0), 7342211747467096710454155575101493581793)]
theorem check9 : dpRunB .rank4 tabData bStages chunk9 2254 store9 states9 = (store10,states10) := by decide +kernel
end fastrank4
end BinaryRuleCheck
end NDCSGeneral
