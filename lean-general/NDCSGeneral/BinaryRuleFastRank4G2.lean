import NDCSGeneral.BinaryRuleFastRank4G1
namespace NDCSGeneral
namespace BinaryRuleCheck
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace fastrank4
def states11 : States := [((0, 0, 0), 7357230462968425205385169509320688907148)]
theorem check10 : dpRunB .rank4 tabData bStages chunk10 2504 store10 states10 = (store11,states11) := by decide +kernel
def states12 : States := [((0, 0, 0), 7369824814917520216849268827223603667532)]
theorem check11 : dpRunB .rank4 tabData bStages chunk11 2754 store11 states11 = (store12,states12) := by decide +kernel
def states13 : States := [((0, 0, 0), 7380059188790779860326709074262009009648)]
theorem check12 : dpRunB .rank4 tabData bStages chunk12 3004 store12 states12 = (store13,states13) := by decide +kernel
def states14 : States := [((0, 0, 0), 7387938430271083971454485765782476520826)]
theorem check13 : dpRunB .rank4 tabData bStages chunk13 3254 store13 states13 = (store14,states14) := by decide +kernel
def states15 : States := [((0, 0, 0), 7394751470220837717834204853871336882012)]
theorem check14 : dpRunB .rank4 tabData bStages chunk14 3504 store14 states14 = (store15,states15) := by decide +kernel
end fastrank4
end BinaryRuleCheck
end NDCSGeneral
