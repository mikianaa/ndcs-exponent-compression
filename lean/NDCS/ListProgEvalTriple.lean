/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: kernel evaluation of the list program, label `triple` (first 100 stages)

The dynamic program of `NDCS/ListProg.lean` for the rule `triple` with pivot `3` (Python label
`list_triple` of `verify_general.py`), schedule `ns`, `W = 10^42`, `L = 45`, over the stages
`3 ≤ k ≤ 102`, is evaluated by the kernel (`decide +kernel`) in 20 chunks of five stages; the
intermediate states (`st5, …, st100`) and the shared stores (`NDCS/ListProgEvalData.lean`) were
printed by `#eval` and are all checked by the kernel.

* `value`: `dpValue .triple 3 primes100 schedNs (10^42) 45 = 740943169920884361184480746096100086802961`. This equals the value
  `max(dp.values())` printed by `no_singleton` of `verify_general.py` with `N = 102`.
* `bound`: by `NDCS.ListProg.dp_sound`, for every admissible assignment of roles and absent pairs,
  `10^42 · ∑_{3 ≤ k ≤ 102} stageCost k ≤ 740943169920884361184480746096100086802961`, i.e. the sum of the paper's binary stage costs
  over these stages (truncated at `C + B + J < 45`) is at most `0.740943…`.
-/
import NDCS.ListProgEvalData

namespace NDCS

namespace ListProg

namespace Eval

namespace Triple

open GridCert

/-- The initial states. -/
def st0 : States := [((0, 0, 0), 0)]

/-- The states after stage `7`. -/
def st5 : States :=
  [((0, 0, 0), 86399711399711399711399711399711399711403), ((0, 1, 0), 142676767676767676767676767676767676767680), ((0, 2, 0), 155303030303030303030303030303030303030307), ((0, 3, 0), 157467532467532467532467532467532467532471)]

/-- The states after stage `12`. -/
def st10 : States :=
  [((0, 0, 0), 122195313767348725529812487715672379690466), ((0, 1, 0), 276390779256669533003871367601664169386455), ((0, 2, 0), 330760588390833237545208034347365311215217), ((0, 3, 0), 351119429145378279758363807247571504059787)]

/-- The states after stage `17`. -/
def st15 : States :=
  [((0, 0, 0), 128608539714275725260816909978142599843340), ((0, 1, 0), 326473559349851494109304448513905185156916), ((0, 2, 0), 406324370518339471437513123199017303597081), ((0, 3, 0), 440888988068403803125198037862307217338676)]

/-- The states after stage `22`. -/
def st20 : States :=
  [((0, 0, 0), 132068731657311073071729930392859021612810), ((0, 1, 0), 357924592847163549213667275880743675726429), ((0, 2, 0), 456334238661582192801917855775783952351322), ((0, 3, 0), 502027308525062669323830855471640747335481)]

/-- The states after stage `27`. -/
def st25 : States :=
  [((0, 0, 0), 133926568013415691727224564538697371300391), ((0, 1, 0), 378552111002938064875211456391480916733487), ((0, 2, 0), 490204358123674422429393143916703375453941), ((0, 3, 0), 544077522153456676166655067826053405880845)]

/-- The states after stage `32`. -/
def st30 : States :=
  [((0, 0, 0), 136081871295922548785042577654815097000385), ((0, 1, 0), 398674229278938146701157345380545975922999), ((0, 2, 0), 522581299632907541977922664578153250365057), ((0, 3, 0), 584012052578838111169974041006333255946223)]

/-- The states after stage `37`. -/
def st35 : States :=
  [((0, 0, 0), 137114441126630453031475648708984688924575), ((0, 1, 0), 410164600960933138178168452227355245832387), ((0, 2, 0), 541595262072468207220038217961132828050459), ((0, 3, 0), 607730939005887781476135680522111807838244)]

/-- The states after stage `42`. -/
def st40 : States :=
  [((0, 0, 0), 137932651298706872850415744785168465877983), ((0, 1, 0), 419570566775456215758054708243013961560447), ((0, 2, 0), 557227259585213158630040377980620970528608), ((0, 3, 0), 627276866383396847395997791174015889051563)]

/-- The states after stage `47`. -/
def st45 : States :=
  [((0, 0, 0), 138798443432282204836322279292699594017158), ((0, 1, 0), 428653303206503845381467200496199786316513), ((0, 2, 0), 572165019558028896449641499442949734861904), ((0, 3, 0), 645891333958491324041052380512313642637455)]

/-- The states after stage `52`. -/
def st50 : States :=
  [((0, 0, 0), 139657329360599418416541804527909097818393), ((0, 1, 0), 437060400577218191583641614660542478834552), ((0, 2, 0), 585881568668093692390256122124903867961281), ((0, 3, 0), 662938541131263843066788128362104537252021)]

/-- The states after stage `57`. -/
def st55 : States :=
  [((0, 0, 0), 140424820274082389838649740375383922005255), ((0, 1, 0), 444445572284231710171819481026853296508467), ((0, 2, 0), 597921817952610652076096867137665634625384), ((0, 3, 0), 677900709896548969600317234613028055328388)]

/-- The states after stage `62`. -/
def st60 : States :=
  [((0, 0, 0), 140764346511646230943841064306683925034003), ((0, 1, 0), 448678616904410643860826963516365632981430), ((0, 2, 0), 605061024651805214200530391300035334207638), ((0, 3, 0), 686882124461232817957876477553084723762002)]

/-- The states after stage `67`. -/
def st65 : States :=
  [((0, 0, 0), 141100805426633207417640195622906750724629), ((0, 1, 0), 452628811229087277657329531096339751247418), ((0, 2, 0), 611678248840277588377104955911562183348187), ((0, 3, 0), 695189026624114280790011496093771293241225)]

/-- The states after stage `72`. -/
def st70 : States :=
  [((0, 0, 0), 141435229057175748312677771822280572497375), ((0, 1, 0), 456372024777431624131436199173525944348398), ((0, 2, 0), 617914865308643841777242285722784678746043), ((0, 3, 0), 703004463074058158625608084456780893890802)]

/-- The states after stage `77`. -/
def st75 : States :=
  [((0, 0, 0), 141772376114291581804674271405825994796130), ((0, 1, 0), 459998526153832786454102381200697351738836), ((0, 2, 0), 623929646637580530395815480619720632217892), ((0, 3, 0), 710530716726505616546698535677301772537303)]

/-- The states after stage `82`. -/
def st80 : States :=
  [((0, 0, 0), 142108617259402085593649590537067604765613), ((0, 1, 0), 463493654474218886931032776974724614361555), ((0, 2, 0), 629703821501933013825571362723114317843677), ((0, 3, 0), 717746522328031110606086925437162263983289)]

/-- The states after stage `87`. -/
def st85 : States :=
  [((0, 0, 0), 142444836465575324988524926641690854639464), ((0, 1, 0), 466885814287617986433403197438108994509122), ((0, 2, 0), 635288632592197369846729721974688718389901), ((0, 3, 0), 724717668773504418071366176725957718266184)]

/-- The states after stage `92`. -/
def st90 : States :=
  [((0, 0, 0), 142783997245402257812952208867456956496913), ((0, 1, 0), 470217971288551163791056342800062939552996), ((0, 2, 0), 640757802698595450655602013637549873647908), ((0, 3, 0), 731537399681913969255651443468866587452893)]

/-- The states after stage `97`. -/
def st95 : States :=
  [((0, 0, 0), 143079908775675999913772789011487462649005), ((0, 1, 0), 473139504855191749904542588108203267338013), ((0, 2, 0), 645559118652916920411799186081102925383557), ((0, 3, 0), 737526958165647352256325529530050629406974)]

/-- The states after stage `102`. -/
def st100 : States :=
  [((0, 0, 0), 143207821767501800348278229582399670523042), ((0, 1, 0), 474739115974945795027988242768345785558325), ((0, 2, 0), 648269118920027571768185980650678953659022), ((0, 3, 0), 740943169920884361184480746096100086802961)]

theorem chunk0 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 0).take (5 - 0))
    (3 + 0) store0 st0 = (store5, st5) := by
  decide +kernel

theorem chunk5 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 5).take (10 - 5))
    (3 + 5) store5 st5 = (store10, st10) := by
  decide +kernel

theorem chunk10 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 10).take (15 - 10))
    (3 + 10) store10 st10 = (store15, st15) := by
  decide +kernel

theorem chunk15 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 15).take (20 - 15))
    (3 + 15) store15 st15 = (store20, st20) := by
  decide +kernel

theorem chunk20 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 20).take (25 - 20))
    (3 + 20) store20 st20 = (store25, st25) := by
  decide +kernel

theorem chunk25 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 25).take (30 - 25))
    (3 + 25) store25 st25 = (store30, st30) := by
  decide +kernel

theorem chunk30 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 30).take (35 - 30))
    (3 + 30) store30 st30 = (store35, st35) := by
  decide +kernel

theorem chunk35 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 35).take (40 - 35))
    (3 + 35) store35 st35 = (store40, st40) := by
  decide +kernel

theorem chunk40 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 40).take (45 - 40))
    (3 + 40) store40 st40 = (store45, st45) := by
  decide +kernel

theorem chunk45 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 45).take (50 - 45))
    (3 + 45) store45 st45 = (store50, st50) := by
  decide +kernel

theorem chunk50 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 50).take (55 - 50))
    (3 + 50) store50 st50 = (store55, st55) := by
  decide +kernel

theorem chunk55 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 55).take (60 - 55))
    (3 + 55) store55 st55 = (store60, st60) := by
  decide +kernel

theorem chunk60 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 60).take (65 - 60))
    (3 + 60) store60 st60 = (store65, st65) := by
  decide +kernel

theorem chunk65 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 65).take (70 - 65))
    (3 + 65) store65 st65 = (store70, st70) := by
  decide +kernel

theorem chunk70 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 70).take (75 - 70))
    (3 + 70) store70 st70 = (store75, st75) := by
  decide +kernel

theorem chunk75 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 75).take (80 - 75))
    (3 + 75) store75 st75 = (store80, st80) := by
  decide +kernel

theorem chunk80 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 80).take (85 - 80))
    (3 + 80) store80 st80 = (store85, st85) := by
  decide +kernel

theorem chunk85 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 85).take (90 - 85))
    (3 + 85) store85 st85 = (store90, st90) := by
  decide +kernel

theorem chunk90 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 90).take (95 - 90))
    (3 + 90) store90 st90 = (store95, st95) := by
  decide +kernel

theorem chunk95 : dpRun .triple 3 tabTriple primes100 schedNs ((primes100.drop 95).take (100 - 95))
    (3 + 95) store95 st95 = (store100, st100) := by
  decide +kernel

theorem maxV_st100 : maxV st100 = 740943169920884361184480746096100086802961 := by decide

/-- The value of the program for `triple` on the first 100 stages. -/
theorem value : dpValue .triple 3 primes100 schedNs (10 ^ 42) 45 = 740943169920884361184480746096100086802961 := by
  unfold dpValue
  rw [numTab_triple, dpGo_eq_run, run_from_zero]
  change maxV (dpRun .triple 3 tabTriple primes100 schedNs (primes100.drop 0) (3 + 0) store0 st0).2 = _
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

/-- **The bound on the first 100 stages** for `triple`: for every admissible assignment of roles
and absent pairs on the stages `3, …, 102`, `10^42` times the sum of the paper's binary stage costs is
at most `740943169920884361184480746096100086802961`. -/
theorem bound (ρ : ℕ → Role) (cutF : ℕ → ℕ)
    (hA : Admissible .triple 3 (2 + primes100.length) ρ cutF) :
    ((10 ^ 42 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico 3 (3 + primes100.length),
      stageCost .triple primes100 schedNs 45 ρ cutF k ≤ 740943169920884361184480746096100086802961 := by
  have h := dp_sound .triple 3 primes100 schedNs good_primes100 (10 ^ 42) 45 (by norm_num) probCheck_100
    ρ cutF hA
  rw [value] at h
  exact_mod_cast h

end Triple

end Eval

end ListProg

end NDCS
