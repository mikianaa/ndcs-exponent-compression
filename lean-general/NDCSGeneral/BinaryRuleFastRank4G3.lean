import NDCSGeneral.BinaryRuleFastRank4G2
namespace NDCSGeneral
namespace BinaryRuleCheck
open NDCS ListProg GridCert SquarefreeGrid CertStep Average7Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace fastrank4
def states16 : States := [((0, 0, 0), 7401149023969002051557541162394119453221)]
theorem check15 : dpRunB .rank4 tabData bStages chunk15 3754 store15 states15 = (store16,states16) := by decide +kernel
def states17 : States := [((0, 0, 0), 7407124458542549136096558929749771403329)]
theorem check16 : dpRunB .rank4 tabData bStages chunk16 4004 store16 states16 = (store17,states17) := by decide +kernel
def states18 : States := [((0, 0, 0), 7412689783110712428730612345845070467393)]
theorem check17 : dpRunB .rank4 tabData bStages chunk17 4254 store17 states17 = (store18,states18) := by decide +kernel
def states19 : States := [((0, 0, 0), 7417845215166622739054476435275478536141)]
theorem check18 : dpRunB .rank4 tabData bStages chunk18 4504 store18 states18 = (store19,states19) := by decide +kernel
def states20 : States := [((0, 0, 0), 7422514846594395423215153432021800495354)]
theorem check19 : dpRunB .rank4 tabData bStages chunk19 4754 store19 states19 = (store20,states20) := by decide +kernel
end fastrank4
end BinaryRuleCheck
end NDCSGeneral
