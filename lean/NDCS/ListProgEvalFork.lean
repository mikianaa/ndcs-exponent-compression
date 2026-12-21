/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: kernel evaluation of the list program, label `fork` (first 100 stages)

The dynamic program of `NDCS/ListProg.lean` for the rule `fork` with pivot `3` (Python label
`list_fork` of `verify_general.py`), schedule `ns`, `W = 10^42`, `L = 45`, over the stages
`3 ≤ k ≤ 102`, is evaluated by the kernel (`decide +kernel`) in 20 chunks of five stages; the
intermediate states (`st5, …, st100`) and the shared stores (`NDCS/ListProgEvalData.lean`) were
printed by `#eval` and are all checked by the kernel.

* `value`: `dpValue .fork 3 primes100 schedNs (10^42) 45 = 730835367075037798416181788086068715717597`. This equals the value
  `max(dp.values())` printed by `no_singleton` of `verify_general.py` with `N = 102`.
* `bound`: by `NDCS.ListProg.dp_sound`, for every admissible assignment of roles and absent pairs,
  `10^42 · ∑_{3 ≤ k ≤ 102} stageCost k ≤ 730835367075037798416181788086068715717597`, i.e. the sum of the paper's binary stage costs
  over these stages (truncated at `C + B + J < 45`) is at most `0.730835…`.
-/
import NDCS.ListProgEvalData

namespace NDCS

namespace ListProg

namespace Eval

namespace Fork

open GridCert

/-- The initial states. -/
def st0 : States := [((0, 0, 0), 0)]

/-- The states after stage `7`. -/
def st5 : States :=
  [((0, 0, 0), 86399711399711399711399711399711399711403), ((1, 0, 0), 142676767676767676767676767676767676767680), ((0, 1, 0), 86399711399711399711399711399711399711403), ((1, 1, 0), 267676767676767676767676767676767676767680), ((0, 2, 0), 123737373737373737373737373737373737373740), ((1, 2, 0), 360389610389610389610389610389610389610391)]

/-- The states after stage `12`. -/
def st10 : States :=
  [((0, 0, 0), 122195313767348725529812487715672379690466), ((1, 0, 0), 276390779256669533003871367601664169386455), ((0, 1, 0), 122195313767348725529812487715672379690466), ((1, 1, 0), 401390779256669533003871367601664169386412), ((0, 2, 0), 196278246884541647258470555927326724824315), ((1, 2, 0), 508953858441037333530233356577840986189014)]

/-- The states after stage `17`. -/
def st15 : States :=
  [((0, 0, 0), 128608539714275725260816909978142599843340), ((1, 0, 0), 326473559349851494109304448513905185156916), ((0, 1, 0), 128608539714275725260816909978142599843340), ((1, 1, 0), 451473559349851494109304448513905185155433), ((0, 2, 0), 215289896733141897815923883857905361916833), ((1, 2, 0), 565249917499970941796850265025982680121510)]

/-- The states after stage `22`. -/
def st20 : States :=
  [((0, 0, 0), 132068731657311073071729930392859021612810), ((1, 0, 0), 357924592847163549213667275880743675726429), ((0, 1, 0), 132068731657311073071729930392859021612810), ((1, 1, 0), 482924592847163549213667275880743675706937), ((0, 2, 0), 225807105026635818779526487953215240276874), ((1, 2, 0), 600614504223179693584418015975213638415453)]

/-- The states after stage `27`. -/
def st25 : States :=
  [((0, 0, 0), 133926568013415691727224564538697371300391), ((1, 0, 0), 378552111002938064875211456391480916733487), ((0, 1, 0), 133926568013415691727224564538697371300391), ((1, 1, 0), 503552111002938064875211456391480916326623), ((0, 2, 0), 231696037930403922821956753603053993855862), ((1, 2, 0), 623774082572855210103169633627733948167297)]

/-- The states after stage `32`. -/
def st30 : States :=
  [((0, 0, 0), 136081871295922548785042577654815097000385), ((1, 0, 0), 398674229278938146701157345380545975922999), ((0, 1, 0), 136081871295922548785042577654815097000385), ((1, 1, 0), 523674229278938146701157345380545970171210), ((0, 2, 0), 237674663696722031548997099630771319383829), ((1, 2, 0), 646121788968978982702005016070125528247359)]

/-- The states after stage `37`. -/
def st35 : States :=
  [((0, 0, 0), 137114441126630453031475648708984688924575), ((1, 0, 0), 410164600960933138178168452227355245832387), ((0, 1, 0), 137114441126630453031475648708984688924575), ((1, 1, 0), 535164600960933138178168452227354676669970), ((0, 2, 0), 240767683283717668759405277461335747727004), ((1, 2, 0), 658984532281034208051371967535358862930663)]

/-- The states after stage `42`. -/
def st40 : States :=
  [((0, 0, 0), 137932651298706872850415744785168465877983), ((1, 0, 0), 419570566775456215758054708243013961560447), ((0, 1, 0), 137932651298706872850415744785168465877983), ((1, 1, 0), 544570566775456215758054708242997740753287), ((0, 2, 0), 243225301096057014002646608260591634720433), ((1, 2, 0), 669502698140205980906961220893022276511747)]

/-- The states after stage `47`. -/
def st45 : States :=
  [((0, 0, 0), 138798443432282204836322279292699594017158), ((1, 0, 0), 428653303206503845381467200496199786316513), ((0, 1, 0), 138798443432282204836322279292699594017158), ((1, 1, 0), 553653303206503845381467200495774659594463), ((0, 2, 0), 245661025220679630882653926866071422564348), ((1, 2, 0), 679604648545816789311900375359505137605422)]

/-- The states after stage `52`. -/
def st50 : States :=
  [((0, 0, 0), 139657329360599418416541804527909097818393), ((1, 0, 0), 437060400577218191583641614660542478834552), ((0, 1, 0), 139657329360599418416541804528062712313176), ((1, 1, 0), 562060400577218191583641614659035216946621), ((0, 2, 0), 247961818340474206165936090508879982064941), ((1, 2, 0), 688918124927806910640338463520454442618567)]

/-- The states after stage `57`. -/
def st55 : States :=
  [((0, 0, 0), 140424820274082389838649740375383922005255), ((1, 0, 0), 444445572284231710171819481026853296508467), ((0, 1, 0), 140424820274082389838649740376812553309658), ((1, 1, 0), 569445572284231710171819481026044224651608), ((0, 2, 0), 249983512028572790177596028183644677293051), ((1, 2, 0), 697093947907791736185007194535306281522282)]

/-- The states after stage `62`. -/
def st60 : States :=
  [((0, 0, 0), 140764346511646230943841064306683925034003), ((1, 0, 0), 448678616904410643860826963516365632981430), ((0, 1, 0), 140764346511646230943841064310994241564953), ((1, 1, 0), 573678616904410643860826963518238973484677), ((0, 2, 0), 251021273946381968139007531419643352497740), ((1, 2, 0), 701845158278091308611456892932030817982197)]

/-- The states after stage `67`. -/
def st65 : States :=
  [((0, 0, 0), 141100805426633207417640195622906750724629), ((1, 0, 0), 452628811229087277657329531096339751247418), ((0, 1, 0), 141100805426633207417640195630742485845904), ((1, 1, 0), 577628811229087277657329531101970885201430), ((0, 2, 0), 252007657686102151191474426558992103666601), ((1, 2, 0), 706262869584115190227215459969111939755984)]

/-- The states after stage `72`. -/
def st70 : States :=
  [((0, 0, 0), 141435229057175748312677771822280572497375), ((1, 0, 0), 456372024777431624131436199173525944348398), ((0, 1, 0), 141435229057175748312677771834110266573735), ((1, 1, 0), 581372024777431624131436199183682896776608), ((0, 2, 0), 252956330392889689564332945077765190971840), ((1, 2, 0), 710437317268994238536141793931135370408202)]

/-- The states after stage `77`. -/
def st75 : States :=
  [((0, 0, 0), 141772376114291581804674271405825994796130), ((1, 0, 0), 459998526153832786454102381200697351738836), ((0, 1, 0), 141772376114291581804674271422065314234485), ((1, 1, 0), 584998526153832786454102381216028223504993), ((0, 2, 0), 253887015288276456873613865767235925776477), ((1, 2, 0), 714472272228943771514469341326141357921099)]

/-- The states after stage `82`. -/
def st80 : States :=
  [((0, 0, 0), 142108617259402085593649590537067604765613), ((1, 0, 0), 463493654474218886931032776974724614361555), ((0, 1, 0), 142108617259402085593649590558011858410678), ((1, 1, 0), 588493654474218886931032776995701058979096), ((0, 2, 0), 254793822693779718989443602949326599325726), ((1, 2, 0), 718353443515133087653045668072889572554204)]

/-- The states after stage `87`. -/
def st85 : States :=
  [((0, 0, 0), 142444836465575324988524926641690854639464), ((1, 0, 0), 466885814287617986433403197438108994509122), ((0, 1, 0), 142444836465575324988524926667600233066385), ((1, 1, 0), 591885814287617986433403197465138304361868), ((0, 2, 0), 255682421587297157791937453098300736429435), ((1, 2, 0), 722113914881100464000312153455186143983537)]

/-- The states after stage `92`. -/
def st90 : States :=
  [((0, 0, 0), 142783997245402257812952208867456956496913), ((1, 0, 0), 470217971288551163791056342800062939552996), ((0, 1, 0), 142783997245402257812952208898596251528292), ((1, 1, 0), 595217971288551163791056342833542859357123), ((0, 2, 0), 256562883341452494745802942058691934656830), ((1, 2, 0), 725802375303585240444826896863842536745422)]

/-- The states after stage `97`. -/
def st95 : States :=
  [((0, 0, 0), 143079908775675999913772789011487462649005), ((1, 0, 0), 473139504855191749904542588108203267338013), ((0, 1, 0), 143079908775675999913772789048533915967146), ((1, 1, 0), 598139504855191749904542588149036980325786), ((0, 2, 0), 257330739861521743916032708790435538910862), ((1, 2, 0), 729038297637504192097642182032969695602614)]

/-- The states after stage `102`. -/
def st100 : States :=
  [((0, 0, 0), 143207821767501800348278229582399670523042), ((1, 0, 0), 474739115974945795027988242768345785558325), ((0, 1, 0), 143207821767501800348278229627289669452166), ((1, 1, 0), 599739115974945795027988242819009574580800), ((0, 2, 0), 257714019948319583353453679187713328429429), ((1, 2, 0), 730835367075037798416181788086068715717597)]

theorem chunk0 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 0).take (5 - 0))
    (3 + 0) store0 st0 = (store5, st5) := by
  decide +kernel

theorem chunk5 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 5).take (10 - 5))
    (3 + 5) store5 st5 = (store10, st10) := by
  decide +kernel

theorem chunk10 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 10).take (15 - 10))
    (3 + 10) store10 st10 = (store15, st15) := by
  decide +kernel

theorem chunk15 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 15).take (20 - 15))
    (3 + 15) store15 st15 = (store20, st20) := by
  decide +kernel

theorem chunk20 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 20).take (25 - 20))
    (3 + 20) store20 st20 = (store25, st25) := by
  decide +kernel

theorem chunk25 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 25).take (30 - 25))
    (3 + 25) store25 st25 = (store30, st30) := by
  decide +kernel

theorem chunk30 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 30).take (35 - 30))
    (3 + 30) store30 st30 = (store35, st35) := by
  decide +kernel

theorem chunk35 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 35).take (40 - 35))
    (3 + 35) store35 st35 = (store40, st40) := by
  decide +kernel

theorem chunk40 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 40).take (45 - 40))
    (3 + 40) store40 st40 = (store45, st45) := by
  decide +kernel

theorem chunk45 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 45).take (50 - 45))
    (3 + 45) store45 st45 = (store50, st50) := by
  decide +kernel

theorem chunk50 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 50).take (55 - 50))
    (3 + 50) store50 st50 = (store55, st55) := by
  decide +kernel

theorem chunk55 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 55).take (60 - 55))
    (3 + 55) store55 st55 = (store60, st60) := by
  decide +kernel

theorem chunk60 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 60).take (65 - 60))
    (3 + 60) store60 st60 = (store65, st65) := by
  decide +kernel

theorem chunk65 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 65).take (70 - 65))
    (3 + 65) store65 st65 = (store70, st70) := by
  decide +kernel

theorem chunk70 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 70).take (75 - 70))
    (3 + 70) store70 st70 = (store75, st75) := by
  decide +kernel

theorem chunk75 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 75).take (80 - 75))
    (3 + 75) store75 st75 = (store80, st80) := by
  decide +kernel

theorem chunk80 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 80).take (85 - 80))
    (3 + 80) store80 st80 = (store85, st85) := by
  decide +kernel

theorem chunk85 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 85).take (90 - 85))
    (3 + 85) store85 st85 = (store90, st90) := by
  decide +kernel

theorem chunk90 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 90).take (95 - 90))
    (3 + 90) store90 st90 = (store95, st95) := by
  decide +kernel

theorem chunk95 : dpRun .fork 3 tabFork primes100 schedNs ((primes100.drop 95).take (100 - 95))
    (3 + 95) store95 st95 = (store100, st100) := by
  decide +kernel

theorem maxV_st100 : maxV st100 = 730835367075037798416181788086068715717597 := by decide

/-- The value of the program for `fork` on the first 100 stages. -/
theorem value : dpValue .fork 3 primes100 schedNs (10 ^ 42) 45 = 730835367075037798416181788086068715717597 := by
  unfold dpValue
  rw [numTab_fork, dpGo_eq_run, run_from_zero]
  change maxV (dpRun .fork 3 tabFork primes100 schedNs (primes100.drop 0) (3 + 0) store0 st0).2 = _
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

/-- **The bound on the first 100 stages** for `fork`: for every admissible assignment of roles
and absent pairs on the stages `3, …, 102`, `10^42` times the sum of the paper's binary stage costs is
at most `730835367075037798416181788086068715717597`. -/
theorem bound (ρ : ℕ → Role) (cutF : ℕ → ℕ)
    (hA : Admissible .fork 3 (2 + primes100.length) ρ cutF) :
    ((10 ^ 42 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico 3 (3 + primes100.length),
      stageCost .fork primes100 schedNs 45 ρ cutF k ≤ 730835367075037798416181788086068715717597 := by
  have h := dp_sound .fork 3 primes100 schedNs good_primes100 (10 ^ 42) 45 (by norm_num) probCheck_100
    ρ cutF hA
  rw [value] at h
  exact_mod_cast h

end Fork

end Eval

end ListProg

end NDCS
