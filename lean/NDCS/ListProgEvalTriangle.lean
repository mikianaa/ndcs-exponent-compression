/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: kernel evaluation of the list program, label `triangle` (first 100 stages)

The dynamic program of `NDCS/ListProg.lean` for the rule `triangle` with pivot `3` (Python label
`list_triangle` of `verify_general.py`), schedule `ns`, `W = 10^42`, `L = 45`, over the stages
`3 ≤ k ≤ 102`, is evaluated by the kernel (`decide +kernel`) in 20 chunks of five stages; the
intermediate states (`st5, …, st100`) and the shared stores (`NDCS/ListProgEvalData.lean`) were
printed by `#eval` and are all checked by the kernel.

* `value`: `dpValue .triangle 3 primes100 schedNs (10^42) 45 = 630890560460038711571093444782043550962811`. This equals the value
  `max(dp.values())` printed by `no_singleton` of `verify_general.py` with `N = 102`.
* `bound`: by `NDCS.ListProg.dp_sound`, for every admissible assignment of roles and absent pairs,
  `10^42 · ∑_{3 ≤ k ≤ 102} stageCost k ≤ 630890560460038711571093444782043550962811`, i.e. the sum of the paper's binary stage costs
  over these stages (truncated at `C + B + J < 45`) is at most `0.630891…`.
-/
import NDCS.ListProgEvalData

namespace NDCS

namespace ListProg

namespace Eval

namespace Triangle

open GridCert

/-- The initial states. -/
def st0 : States := [((0, 0, 0), 0)]

/-- The states after stage `7`. -/
def st5 : States :=
  [((0, 0, 0), 86399711399711399711399711399711399711403), ((0, 1, 0), 86399711399711399711399711399711399711403), ((0, 2, 0), 248737373737373737373737373737373737373740), ((0, 3, 0), 411075036075036075036075036075036075036077)]

/-- The states after stage `12`. -/
def st10 : States :=
  [((0, 0, 0), 122195313767348725529812487715672379690466), ((0, 1, 0), 122195313767348725529812487715672379690466), ((0, 2, 0), 321278246884541647258470555927326724824315), ((0, 3, 0), 520361180001734568987128624138981069958228)]

/-- The states after stage `17`. -/
def st15 : States :=
  [((0, 0, 0), 128608539714275725260816909978142599843340), ((0, 1, 0), 128608539714275725260816909978142599843340), ((0, 2, 0), 340289896733141897815923883857905361916833), ((0, 3, 0), 553320188435357162387891792195839519408239)]

/-- The states after stage `22`. -/
def st20 : States :=
  [((0, 0, 0), 132068731657311073071729930392859021612810), ((0, 1, 0), 132068731657311073071729930392859021612810), ((0, 2, 0), 350807105026635818779526487953215240276874), ((0, 3, 0), 572128614393325129267160545686412724532800)]

/-- The states after stage `27`. -/
def st25 : States :=
  [((0, 0, 0), 133926568013415691727224564538697371300391), ((0, 1, 0), 133926568013415691727224564538697371300391), ((0, 2, 0), 356696037930403922821956753603053993855862), ((0, 3, 0), 583132010162560281836204951623637799358641)]

/-- The states after stage `32`. -/
def st30 : States :=
  [((0, 0, 0), 136081871295922548785042577654815097000385), ((0, 1, 0), 136081871295922548785042577654815097000385), ((0, 2, 0), 362674663696722031548997099630771319383829), ((0, 3, 0), 593743171373445626827223108191973559094470)]

/-- The states after stage `37`. -/
def st35 : States :=
  [((0, 0, 0), 137114441126630453031475648708984688924575), ((0, 1, 0), 137114441126630453031475648708984688924575), ((0, 2, 0), 365767683283717668759405277461335747727004), ((0, 3, 0), 599553914697225153442401423812549355919932)]

/-- The states after stage `42`. -/
def st40 : States :=
  [((0, 0, 0), 137932651298706872850415744785168465877983), ((0, 1, 0), 137932651298706872850415744785168465877983), ((0, 2, 0), 368225301096057014002646608260591634720433), ((0, 3, 0), 604199999078953308530601405685844257679651)]

/-- The states after stage `47`. -/
def st45 : States :=
  [((0, 0, 0), 138798443432282204836322279292699594017158), ((0, 1, 0), 138798443432282204836322279292699594017158), ((0, 2, 0), 370661025220679630882653926866071422564348), ((0, 3, 0), 608673692201981081775256939839709574473817)]

/-- The states after stage `52`. -/
def st50 : States :=
  [((0, 0, 0), 139657329360599418416541804527909097818393), ((0, 1, 0), 139657329360599418416541804528062712313176), ((0, 2, 0), 372961818340474206165936090508879982064941), ((0, 3, 0), 612808966634713854344984543955133826832070)]

/-- The states after stage `57`. -/
def st55 : States :=
  [((0, 0, 0), 140424820274082389838649740375383922005255), ((0, 1, 0), 140424820274082389838649740376812553309658), ((0, 2, 0), 374983512028572790177596028183644677293051), ((0, 3, 0), 616429657675914659652642796100805497590914)]

/-- The states after stage `62`. -/
def st60 : States :=
  [((0, 0, 0), 140764346511646230943841064306683925034003), ((0, 1, 0), 140764346511646230943841064310994241564953), ((0, 2, 0), 376021273946381968139007531419643352497740), ((0, 3, 0), 618457163346713615162694654948250918918758)]

/-- The states after stage `67`. -/
def st65 : States :=
  [((0, 0, 0), 141100805426633207417640195622906750724629), ((0, 1, 0), 141100805426633207417640195630742485845904), ((0, 2, 0), 377007657686102151191474426558992103666601), ((0, 3, 0), 620345988057453707263641409669893541128468)]

/-- The states after stage `72`. -/
def st70 : States :=
  [((0, 0, 0), 141435229057175748312677771822280572497375), ((0, 1, 0), 141435229057175748312677771834110266573735), ((0, 2, 0), 377956330392889689564332945077765190971840), ((0, 3, 0), 622134083013585174386354251214023395683834)]

/-- The states after stage `77`. -/
def st75 : States :=
  [((0, 0, 0), 141772376114291581804674271405825994796130), ((0, 1, 0), 141772376114291581804674271422065314234485), ((0, 2, 0), 378887015288276456873613865767235925776477), ((0, 3, 0), 623865443369384308530364901953900445372981)]

/-- The states after stage `82`. -/
def st80 : States :=
  [((0, 0, 0), 142108617259402085593649590537067604765613), ((0, 1, 0), 142108617259402085593649590558011858410678), ((0, 2, 0), 379793822693779718989443602949326599325726), ((0, 3, 0), 625533582792062173282809452190529763896011)]

/-- The states after stage `87`. -/
def st85 : States :=
  [((0, 0, 0), 142444836465575324988524926641690854639464), ((0, 1, 0), 142444836465575324988524926667600233066385), ((0, 2, 0), 380682421587297157791937453098300736429435), ((0, 3, 0), 627152388558832895966304844526346272659832)]

/-- The states after stage `92`. -/
def st90 : States :=
  [((0, 0, 0), 142783997245402257812952208867456956496913), ((0, 1, 0), 142783997245402257812952208898596251528292), ((0, 2, 0), 381562883341452494745802942058691934656830), ((0, 3, 0), 628742578604231751044326664596783300759823)]

/-- The states after stage `97`. -/
def st95 : States :=
  [((0, 0, 0), 143079908775675999913772789011487462649005), ((0, 1, 0), 143079908775675999913772789048533915967146), ((0, 2, 0), 382330739861521743916032708790435538910862), ((0, 3, 0), 630134851631407674985918706876063018772417)]

/-- The states after stage `102`. -/
def st100 : States :=
  [((0, 0, 0), 143207821767501800348278229582399670523042), ((0, 1, 0), 143207821767501800348278229627289669452166), ((0, 2, 0), 382714019948319583353453679187713328429429), ((0, 3, 0), 630890560460038711571093444782043550962811)]

theorem chunk0 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 0).take (5 - 0))
    (3 + 0) store0 st0 = (store5, st5) := by
  decide +kernel

theorem chunk5 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 5).take (10 - 5))
    (3 + 5) store5 st5 = (store10, st10) := by
  decide +kernel

theorem chunk10 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 10).take (15 - 10))
    (3 + 10) store10 st10 = (store15, st15) := by
  decide +kernel

theorem chunk15 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 15).take (20 - 15))
    (3 + 15) store15 st15 = (store20, st20) := by
  decide +kernel

theorem chunk20 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 20).take (25 - 20))
    (3 + 20) store20 st20 = (store25, st25) := by
  decide +kernel

theorem chunk25 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 25).take (30 - 25))
    (3 + 25) store25 st25 = (store30, st30) := by
  decide +kernel

theorem chunk30 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 30).take (35 - 30))
    (3 + 30) store30 st30 = (store35, st35) := by
  decide +kernel

theorem chunk35 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 35).take (40 - 35))
    (3 + 35) store35 st35 = (store40, st40) := by
  decide +kernel

theorem chunk40 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 40).take (45 - 40))
    (3 + 40) store40 st40 = (store45, st45) := by
  decide +kernel

theorem chunk45 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 45).take (50 - 45))
    (3 + 45) store45 st45 = (store50, st50) := by
  decide +kernel

theorem chunk50 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 50).take (55 - 50))
    (3 + 50) store50 st50 = (store55, st55) := by
  decide +kernel

theorem chunk55 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 55).take (60 - 55))
    (3 + 55) store55 st55 = (store60, st60) := by
  decide +kernel

theorem chunk60 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 60).take (65 - 60))
    (3 + 60) store60 st60 = (store65, st65) := by
  decide +kernel

theorem chunk65 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 65).take (70 - 65))
    (3 + 65) store65 st65 = (store70, st70) := by
  decide +kernel

theorem chunk70 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 70).take (75 - 70))
    (3 + 70) store70 st70 = (store75, st75) := by
  decide +kernel

theorem chunk75 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 75).take (80 - 75))
    (3 + 75) store75 st75 = (store80, st80) := by
  decide +kernel

theorem chunk80 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 80).take (85 - 80))
    (3 + 80) store80 st80 = (store85, st85) := by
  decide +kernel

theorem chunk85 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 85).take (90 - 85))
    (3 + 85) store85 st85 = (store90, st90) := by
  decide +kernel

theorem chunk90 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 90).take (95 - 90))
    (3 + 90) store90 st90 = (store95, st95) := by
  decide +kernel

theorem chunk95 : dpRun .triangle 3 tabTriangle primes100 schedNs ((primes100.drop 95).take (100 - 95))
    (3 + 95) store95 st95 = (store100, st100) := by
  decide +kernel

theorem maxV_st100 : maxV st100 = 630890560460038711571093444782043550962811 := by decide

/-- The value of the program for `triangle` on the first 100 stages. -/
theorem value : dpValue .triangle 3 primes100 schedNs (10 ^ 42) 45 = 630890560460038711571093444782043550962811 := by
  unfold dpValue
  rw [numTab_triangle, dpGo_eq_run, run_from_zero]
  change maxV (dpRun .triangle 3 tabTriangle primes100 schedNs (primes100.drop 0) (3 + 0) store0 st0).2 = _
  rw [chunk_step _ _ _ _ _ 0 5 (by norm_num) (by decide) _ _ _ _ chunk0]
  rw [chunk_step _ _ _ _ _ 5 10 (by norm_num) (by decide) _ _ _ _ chunk5]
  rw [chunk_step _ _ _ _ _ 10 15 (by norm_num) (by decide) _ _ _ _ chunk10]
  rw [chunk_step _ _ _ _ _ 15 20 (by norm_num) (by decide) _ _ _ _ chunk15]
  rw [chunk_step _ _ _ _ _ 20 25 (by norm_num) (by decide) _ _ _ _ chunk20]
  rw [chunk_step _ _ _ _ _ 25 30 (by norm_num) (by decide) _ _ _ _ chunk25]
  rw [chunk_step _ _ _ _ _ 30 35 (by norm_num) (by decide) _ _ _ _ chunk30]
  rw [chunk_step _ _ _ _ _ 35 40 (by norm_num) (by decide) _ _ _ _ chunk35]
  rw [chunk_step _ _ _ _ _ 40 45 (by norm_num) (by decide) _ _ _ _ chunk40]
  rw [chunk_step _ _ _ _ _ 45 50 (by norm_num) (by decide) _ _ _ _ chunk45]
  rw [chunk_step _ _ _ _ _ 50 55 (by norm_num) (by decide) _ _ _ _ chunk50]
  rw [chunk_step _ _ _ _ _ 55 60 (by norm_num) (by decide) _ _ _ _ chunk55]
  rw [chunk_step _ _ _ _ _ 60 65 (by norm_num) (by decide) _ _ _ _ chunk60]
  rw [chunk_step _ _ _ _ _ 65 70 (by norm_num) (by decide) _ _ _ _ chunk65]
  rw [chunk_step _ _ _ _ _ 70 75 (by norm_num) (by decide) _ _ _ _ chunk70]
  rw [chunk_step _ _ _ _ _ 75 80 (by norm_num) (by decide) _ _ _ _ chunk75]
  rw [chunk_step _ _ _ _ _ 80 85 (by norm_num) (by decide) _ _ _ _ chunk80]
  rw [chunk_step _ _ _ _ _ 85 90 (by norm_num) (by decide) _ _ _ _ chunk85]
  rw [chunk_step _ _ _ _ _ 90 95 (by norm_num) (by decide) _ _ _ _ chunk90]
  rw [chunk_step _ _ _ _ _ 95 100 (by norm_num) (by decide) _ _ _ _ chunk95]
  rw [primes100_drop100]
  exact maxV_st100

/-- **The bound on the first 100 stages** for `triangle`: for every admissible assignment of roles
and absent pairs on the stages `3, …, 102`, `10^42` times the sum of the paper's binary stage costs is
at most `630890560460038711571093444782043550962811`. -/
theorem bound (ρ : ℕ → Role) (cutF : ℕ → ℕ)
    (hA : Admissible .triangle 3 (2 + primes100.length) ρ cutF) :
    ((10 ^ 42 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico 3 (3 + primes100.length),
      stageCost .triangle primes100 schedNs 45 ρ cutF k ≤ 630890560460038711571093444782043550962811 := by
  have h := dp_sound .triangle 3 primes100 schedNs good_primes100 (10 ^ 42) 45 (by norm_num) probCheck_100
    ρ cutF hA
  rw [value] at h
  exact_mod_cast h

end Triangle

end Eval

end ListProg

end NDCS
