/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: kernel run of the list program, label `rank4`, stages `3 … 502`

Part of the full kernel run (`N = 2500`) of the dynamic program `dpRun .rank4 3` of
`NDCS/ListProg.lean` (schedule `ns`, `W = 10^42`, `L = 45`; data conventions in
`NDCS/ListRunDefs.lean`). Each `c<a>` checks by `decide +kernel` that the states after the stages
`3 + a, …, 3 + b - 1` (`b = a + 5`, or `2498` at the end) are the given ones, starting from the store
`Stores.S<a>` and the given states; the states were printed by `#eval` and carry no trust.
`seg` chains them (with the store equations `Stores.sS<a>`): the run from stage `3` equals
the run from stage `503`. It is used in `NDCS/ListRunValue<label>.lean` to evaluate `dpValue`.
-/
import NDCS.ListRunStore1

namespace NDCS

namespace ListProg

namespace Run

namespace Rank40

open GridCert Stores Eval

theorem c0 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 0).take (5 - 0)) (3 + 0) S0
    (decStates 1 0)).2 =
    (decStates 1 90458152958152958152958152958152958152962) := by
  decide +kernel

theorem c5 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 5).take (10 - 5)) (3 + 5) S5
    (decStates 1 90458152958152958152958152958152958152962)).2 =
    (decStates 1 159000292032963475940149757557882896352800) := by
  decide +kernel

theorem c10 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 10).take (15 - 10)) (3 + 10) S10
    (decStates 1 159000292032963475940149757557882896352800)).2 =
    (decStates 1 198215369744856868600771128275702523911525) := by
  decide +kernel

theorem c15 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 15).take (20 - 15)) (3 + 15) S15
    (decStates 1 198215369744856868600771128275702523911525)).2 =
    (decStates 1 231219978535866365256624701134187239903270) := by
  decide +kernel

theorem c20 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 20).take (25 - 20)) (3 + 20) S20
    (decStates 1 231219978535866365256624701134187239903270)).2 =
    (decStates 1 254756209632078179034667939700837036852990) := by
  decide +kernel

theorem c25 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 25).take (30 - 25)) (3 + 25) S25
    (decStates 1 254756209632078179034667939700837036852990)).2 =
    (decStates 1 279454473701040296585081236817041135271819) := by
  decide +kernel

theorem c30 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 30).take (35 - 30)) (3 + 30) S30
    (decStates 1 279454473701040296585081236817041135271819)).2 =
    (decStates 1 298740372782779067910300887709317320967205) := by
  decide +kernel

theorem c35 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 35).take (40 - 35)) (3 + 35) S35
    (decStates 1 298740372782779067910300887709317320967205)).2 =
    (decStates 1 316669470557527404134616642983736082449579) := by
  decide +kernel

theorem c40 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 40).take (45 - 40)) (3 + 40) S40
    (decStates 1 316669470557527404134616642983736082449579)).2 =
    (decStates 1 334237430895120948965073289974646410185835) := by
  decide +kernel

theorem c45 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 45).take (50 - 45)) (3 + 45) S45
    (decStates 1 334237430895120948965073289974646410185835)).2 =
    (decStates 1 350682420363406328518712828959407746699961) := by
  decide +kernel

theorem c50 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 50).take (55 - 50)) (3 + 50) S50
    (decStates 1 350682420363406328518712828959407746699961)).2 =
    (decStates 1 365710311460395351223782988789538064175436) := by
  decide +kernel

theorem c55 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 55).take (60 - 55)) (3 + 55) S55
    (decStates 1 365710311460395351223782988789538064175436)).2 =
    (decStates 1 376439710610148614962504357534801500337670) := by
  decide +kernel

theorem c60 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 60).take (65 - 60)) (3 + 60) S60
    (decStates 1 376439710610148614962504357534801500337670)).2 =
    (decStates 1 386490653000755114639203836883938793380302) := by
  decide +kernel

theorem c65 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 65).take (70 - 65)) (3 + 65) S65
    (decStates 1 386490653000755114639203836883938793380302)).2 =
    (decStates 1 396044138842705060882120586998010992403235) := by
  decide +kernel

theorem c70 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 70).take (75 - 70)) (3 + 70) S70
    (decStates 1 396044138842705060882120586998010992403235)).2 =
    (decStates 1 405323426455911696290311382361073735844866) := by
  decide +kernel

theorem c75 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 75).take (80 - 75)) (3 + 75) S75
    (decStates 1 405323426455911696290311382361073735844866)).2 =
    (decStates 1 414286249949380380812633211689655272364011) := by
  decide +kernel

theorem c80 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 80).take (85 - 80)) (3 + 80) S80
    (decStates 1 414286249949380380812633211689655272364011)).2 =
    (decStates 1 423001726348483721402349052410609969932291) := by
  decide +kernel

theorem c85 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 85).take (90 - 85)) (3 + 85) S85
    (decStates 1 423001726348483721402349052410609969932291)).2 =
    (decStates 1 431577662416465770450481006545440177841071) := by
  decide +kernel

theorem c90 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 90).take (95 - 90)) (3 + 90) S90
    (decStates 1 431577662416465770450481006545440177841071)).2 =
    (decStates 1 439243747139043820954911847516452905371852) := by
  decide +kernel

theorem c95 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 95).take (100 - 95)) (3 + 95) S95
    (decStates 1 439243747139043820954911847516452905371852)).2 =
    (decStates 1 444050465983049226571988572112924260858325) := by
  decide +kernel

theorem c100 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 100).take (105 - 100)) (3 + 100) S100
    (decStates 1 444050465983049226571988572112924260858325)).2 =
    (decStates 1 448665805901964384078952743416512756810710) := by
  decide +kernel

theorem c105 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 105).take (110 - 105)) (3 + 105) S105
    (decStates 1 448665805901964384078952743416512756810710)).2 =
    (decStates 1 453201691797478332381264323439714171255913) := by
  decide +kernel

theorem c110 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 110).take (115 - 110)) (3 + 110) S110
    (decStates 1 453201691797478332381264323439714171255913)).2 =
    (decStates 1 457684311378358582160733015342585404709174) := by
  decide +kernel

theorem c115 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 115).take (120 - 115)) (3 + 115) S115
    (decStates 1 457684311378358582160733015342585404709174)).2 =
    (decStates 1 462102219829427527271305625977221500338511) := by
  decide +kernel

theorem c120 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 120).take (125 - 120)) (3 + 120) S120
    (decStates 1 462102219829427527271305625977221500338511)).2 =
    (decStates 1 466407245713923834703692254020067849938014) := by
  decide +kernel

theorem c125 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 125).take (130 - 125)) (3 + 125) S125
    (decStates 1 466407245713923834703692254020067849938014)).2 =
    (decStates 1 470547907093519849971987299337466478852904) := by
  decide +kernel

theorem c130 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 130).take (135 - 130)) (3 + 130) S130
    (decStates 1 470547907093519849971987299337466478852904)).2 =
    (decStates 1 474622725029213393685672164123705054575368) := by
  decide +kernel

theorem c135 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 135).take (140 - 135)) (3 + 135) S135
    (decStates 1 474622725029213393685672164123705054575368)).2 =
    (decStates 1 478540845573204564518603641488039962060637) := by
  decide +kernel

theorem c140 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 140).take (145 - 140)) (3 + 140) S140
    (decStates 1 478540845573204564518603641488039962060637)).2 =
    (decStates 1 482407278199269110092734035105371981115169) := by
  decide +kernel

theorem c145 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 145).take (150 - 145)) (3 + 145) S145
    (decStates 1 482407278199269110092734035105371981115169)).2 =
    (decStates 1 486198840567573603982588153669730654288859) := by
  decide +kernel

theorem c150 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 150).take (155 - 150)) (3 + 150) S150
    (decStates 1 486198840567573603982588153669730654288859)).2 =
    (decStates 1 489916352474512091940903887471661608434493) := by
  decide +kernel

theorem c155 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 155).take (160 - 155)) (3 + 155) S155
    (decStates 1 489916352474512091940903887471661608434493)).2 =
    (decStates 1 493529833969326140201649435846360571364142) := by
  decide +kernel

theorem c160 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 160).take (165 - 160)) (3 + 160) S160
    (decStates 1 493529833969326140201649435846360571364142)).2 =
    (decStates 1 496766375981193322659974682975588790585969) := by
  decide +kernel

theorem c165 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 165).take (170 - 165)) (3 + 165) S165
    (decStates 1 496766375981193322659974682975588790585969)).2 =
    (decStates 1 498765088977946246822808699524058370183540) := by
  decide +kernel

theorem c170 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 170).take (175 - 170)) (3 + 170) S170
    (decStates 1 498765088977946246822808699524058370183540)).2 =
    (decStates 1 500751280841530175430529860733602733528166) := by
  decide +kernel

theorem c175 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 175).take (180 - 175)) (3 + 175) S175
    (decStates 1 500751280841530175430529860733602733528166)).2 =
    (decStates 1 502703996609767143292516102684555574541534) := by
  decide +kernel

theorem c180 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 180).take (185 - 180)) (3 + 180) S180
    (decStates 1 502703996609767143292516102684555574541534)).2 =
    (decStates 1 504637284373633770251751810709353039353470) := by
  decide +kernel

theorem c185 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 185).take (190 - 185)) (3 + 185) S185
    (decStates 1 504637284373633770251751810709353039353470)).2 =
    (decStates 1 506520873086744034635737574068352331936133) := by
  decide +kernel

theorem c190 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 190).take (195 - 190)) (3 + 190) S190
    (decStates 1 506520873086744034635737574068352331936133)).2 =
    (decStates 1 508349474927937234813708444315977771243243) := by
  decide +kernel

theorem c195 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 195).take (200 - 195)) (3 + 195) S195
    (decStates 1 508349474927937234813708444315977771243243)).2 =
    (decStates 1 510145130198160952639022765745357598945013) := by
  decide +kernel

theorem c200 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 200).take (205 - 200)) (3 + 200) S200
    (decStates 1 510145130198160952639022765745357598945013)).2 =
    (decStates 1 511906733170150618927380197627704190611230) := by
  decide +kernel

theorem c205 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 205).take (210 - 205)) (3 + 205) S205
    (decStates 1 511906733170150618927380197627704190611230)).2 =
    (decStates 1 513647513084820031333621345293944341323255) := by
  decide +kernel

theorem c210 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 210).take (215 - 210)) (3 + 210) S210
    (decStates 1 513647513084820031333621345293944341323255)).2 =
    (decStates 1 515388116370325238509977526064057683626029) := by
  decide +kernel

theorem c215 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 215).take (220 - 215)) (3 + 215) S215
    (decStates 1 515388116370325238509977526064057683626029)).2 =
    (decStates 1 517051767745242117702761441133047560850483) := by
  decide +kernel

theorem c220 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 220).take (225 - 220)) (3 + 220) S220
    (decStates 1 517051767745242117702761441133047560850483)).2 =
    (decStates 1 518668785490472809378246837240827622553686) := by
  decide +kernel

theorem c225 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 225).take (230 - 225)) (3 + 225) S225
    (decStates 1 518668785490472809378246837240827622553686)).2 =
    (decStates 1 520280755125333592039052683718279102063599) := by
  decide +kernel

theorem c230 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 230).take (235 - 230)) (3 + 230) S230
    (decStates 1 520280755125333592039052683718279102063599)).2 =
    (decStates 1 521876314591180388835144942126422678936984) := by
  decide +kernel

theorem c235 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 235).take (240 - 235)) (3 + 235) S235
    (decStates 1 521876314591180388835144942126422678936984)).2 =
    (decStates 1 523461384186661819611267782378256355922084) := by
  decide +kernel

theorem c240 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 240).take (245 - 240)) (3 + 240) S240
    (decStates 1 523461384186661819611267782378256355922084)).2 =
    (decStates 1 525014983602024492810073173580101021388621) := by
  decide +kernel

theorem c245 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 245).take (250 - 245)) (3 + 245) S245
    (decStates 1 525014983602024492810073173580101021388621)).2 =
    (decStates 1 526554576636155656670327762690827880194666) := by
  decide +kernel

theorem c250 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 250).take (255 - 250)) (3 + 250) S250
    (decStates 1 526554576636155656670327762690827880194666)).2 =
    (decStates 1 528086526485578298850993729161272141833365) := by
  decide +kernel

theorem c255 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 255).take (260 - 255)) (3 + 255) S255
    (decStates 1 528086526485578298850993729161272141833365)).2 =
    (decStates 1 529599428962939454162675425962850499937481) := by
  decide +kernel

theorem c260 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 260).take (265 - 260)) (3 + 260) S260
    (decStates 1 529599428962939454162675425962850499937481)).2 =
    (decStates 1 531085012821543417801107771488776309403221) := by
  decide +kernel

theorem c265 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 265).take (270 - 265)) (3 + 265) S265
    (decStates 1 531085012821543417801107771488776309403221)).2 =
    (decStates 1 532548965259218200321802557394088304364074) := by
  decide +kernel

theorem c270 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 270).take (275 - 270)) (3 + 270) S270
    (decStates 1 532548965259218200321802557394088304364074)).2 =
    (decStates 1 533993265968772268438140993823772632025989) := by
  decide +kernel

theorem c275 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 275).take (280 - 275)) (3 + 275) S275
    (decStates 1 533993265968772268438140993823772632025989)).2 =
    (decStates 1 535418207702693387373774098854740646578803) := by
  decide +kernel

theorem c280 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 280).take (285 - 280)) (3 + 280) S280
    (decStates 1 535418207702693387373774098854740646578803)).2 =
    (decStates 1 536810144407540146972268212256157494381533) := by
  decide +kernel

theorem c285 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 285).take (290 - 285)) (3 + 285) S285
    (decStates 1 536810144407540146972268212256157494381533)).2 =
    (decStates 1 538196991735384848223040221273676402653677) := by
  decide +kernel

theorem c290 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 290).take (295 - 290)) (3 + 290) S290
    (decStates 1 538196991735384848223040221273676402653677)).2 =
    (decStates 1 538944836874951219054683014089352705816198) := by
  decide +kernel

theorem c295 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 295).take (300 - 295)) (3 + 295) S295
    (decStates 1 538944836874951219054683014089352705816198)).2 =
    (decStates 1 539678699005091714362094451425610039773111) := by
  decide +kernel

theorem c300 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 300).take (305 - 300)) (3 + 300) S300
    (decStates 1 539678699005091714362094451425610039773111)).2 =
    (decStates 1 540414374234007109954865322976981506214985) := by
  decide +kernel

theorem c305 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 305).take (310 - 305)) (3 + 305) S305
    (decStates 1 540414374234007109954865322976981506214985)).2 =
    (decStates 1 541142399472656377793459879110461318750504) := by
  decide +kernel

theorem c310 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 310).take (315 - 310)) (3 + 310) S310
    (decStates 1 541142399472656377793459879110461318750504)).2 =
    (decStates 1 541862105427921882267677372033132827258035) := by
  decide +kernel

theorem c315 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 315).take (320 - 315)) (3 + 315) S315
    (decStates 1 541862105427921882267677372033132827258035)).2 =
    (decStates 1 542574009233826450266433898394970673993880) := by
  decide +kernel

theorem c320 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 320).take (325 - 320)) (3 + 320) S320
    (decStates 1 542574009233826450266433898394970673993880)).2 =
    (decStates 1 543281663067235277960638789634336373941381) := by
  decide +kernel

theorem c325 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 325).take (330 - 325)) (3 + 325) S325
    (decStates 1 543281663067235277960638789634336373941381)).2 =
    (decStates 1 543967458177165125370157459683612669483484) := by
  decide +kernel

theorem c330 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 330).take (335 - 330)) (3 + 330) S330
    (decStates 1 543967458177165125370157459683612669483484)).2 =
    (decStates 1 544645755516034848339824587259869728096808) := by
  decide +kernel

theorem c335 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 335).take (340 - 335)) (3 + 335) S335
    (decStates 1 544645755516034848339824587259869728096808)).2 =
    (decStates 1 545319570162105424056831287784047673675323) := by
  decide +kernel

theorem c340 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 340).take (345 - 340)) (3 + 340) S340
    (decStates 1 545319570162105424056831287784047673675323)).2 =
    (decStates 1 545984938173440086128697864024323327229586) := by
  decide +kernel

theorem c345 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 345).take (350 - 345)) (3 + 345) S345
    (decStates 1 545984938173440086128697864024323327229586)).2 =
    (decStates 1 546645285882612183774848600780744729257098) := by
  decide +kernel

theorem c350 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 350).take (355 - 350)) (3 + 350) S350
    (decStates 1 546645285882612183774848600780744729257098)).2 =
    (decStates 1 547303441585911809148678739872278913657288) := by
  decide +kernel

theorem c355 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 355).take (360 - 355)) (3 + 355) S355
    (decStates 1 547303441585911809148678739872278913657288)).2 =
    (decStates 1 547955525477388748774711374671573538832674) := by
  decide +kernel

theorem c360 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 360).take (365 - 360)) (3 + 360) S360
    (decStates 1 547955525477388748774711374671573538832674)).2 =
    (decStates 1 548600779333276642507423346204372057657180) := by
  decide +kernel

theorem c365 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 365).take (370 - 365)) (3 + 365) S365
    (decStates 1 548600779333276642507423346204372057657180)).2 =
    (decStates 1 549229188515855578636655579516332351144753) := by
  decide +kernel

theorem c370 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 370).take (375 - 370)) (3 + 370) S370
    (decStates 1 549229188515855578636655579516332351144753)).2 =
    (decStates 1 549851748265089219982038659816569435218264) := by
  decide +kernel

theorem c375 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 375).take (380 - 375)) (3 + 375) S375
    (decStates 1 549851748265089219982038659816569435218264)).2 =
    (decStates 1 550464214405846371997909135736703532071244) := by
  decide +kernel

theorem c380 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 380).take (385 - 380)) (3 + 380) S380
    (decStates 1 550464214405846371997909135736703532071244)).2 =
    (decStates 1 551068659241581582618224712675271903454177) := by
  decide +kernel

theorem c385 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 385).take (390 - 385)) (3 + 385) S385
    (decStates 1 551068659241581582618224712675271903454177)).2 =
    (decStates 1 551672048513320450506543692824808539584869) := by
  decide +kernel

theorem c390 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 390).take (395 - 390)) (3 + 390) S390
    (decStates 1 551672048513320450506543692824808539584869)).2 =
    (decStates 1 552275253875072078382360185509356051603690) := by
  decide +kernel

theorem c395 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 395).take (400 - 395)) (3 + 395) S395
    (decStates 1 552275253875072078382360185509356051603690)).2 =
    (decStates 1 552875862129998823269571593877245352186795) := by
  decide +kernel

theorem c400 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 400).take (405 - 400)) (3 + 400) S400
    (decStates 1 552875862129998823269571593877245352186795)).2 =
    (decStates 1 553469533145440401469907748588670452565454) := by
  decide +kernel

theorem c405 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 405).take (410 - 405)) (3 + 405) S405
    (decStates 1 553469533145440401469907748588670452565454)).2 =
    (decStates 1 554059537533109959775522420476994769489763) := by
  decide +kernel

theorem c410 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 410).take (415 - 410)) (3 + 410) S410
    (decStates 1 554059537533109959775522420476994769489763)).2 =
    (decStates 1 554644246601261566331135998565928257131107) := by
  decide +kernel

theorem c415 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 415).take (420 - 415)) (3 + 415) S415
    (decStates 1 554644246601261566331135998565928257131107)).2 =
    (decStates 1 555222321832433490732397290232460558309145) := by
  decide +kernel

theorem c420 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 420).take (425 - 420)) (3 + 420) S420
    (decStates 1 555222321832433490732397290232460558309145)).2 =
    (decStates 1 555793754410616342618436812938963362703612) := by
  decide +kernel

theorem c425 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 425).take (430 - 425)) (3 + 425) S425
    (decStates 1 555793754410616342618436812938963362703612)).2 =
    (decStates 1 556359574887602674593141879489588627379219) := by
  decide +kernel

theorem c430 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 430).take (435 - 430)) (3 + 430) S430
    (decStates 1 556359574887602674593141879489588627379219)).2 =
    (decStates 1 556919567205374795682482110473681846751635) := by
  decide +kernel

theorem c435 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 435).take (440 - 435)) (3 + 435) S435
    (decStates 1 556919567205374795682482110473681846751635)).2 =
    (decStates 1 557474357371091455405202742370792631142308) := by
  decide +kernel

theorem c440 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 440).take (445 - 440)) (3 + 440) S440
    (decStates 1 557474357371091455405202742370792631142308)).2 =
    (decStates 1 558020971474746001465888677049456548704935) := by
  decide +kernel

theorem c445 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 445).take (450 - 445)) (3 + 445) S445
    (decStates 1 558020971474746001465888677049456548704935)).2 =
    (decStates 1 558560866576182180854573516907563646149806) := by
  decide +kernel

theorem c450 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 450).take (455 - 450)) (3 + 450) S450
    (decStates 1 558560866576182180854573516907563646149806)).2 =
    (decStates 1 559097325905591375038827427034564945774948) := by
  decide +kernel

theorem c455 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 455).take (460 - 455)) (3 + 455) S455
    (decStates 1 559097325905591375038827427034564945774948)).2 =
    (decStates 1 559629073546505754340259944409687293185039) := by
  decide +kernel

theorem c460 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 460).take (465 - 460)) (3 + 460) S460
    (decStates 1 559629073546505754340259944409687293185039)).2 =
    (decStates 1 560154564189681428439651372733031622756717) := by
  decide +kernel

theorem c465 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 465).take (470 - 465)) (3 + 465) S465
    (decStates 1 560154564189681428439651372733031622756717)).2 =
    (decStates 1 560679144943653871806510744833663284161971) := by
  decide +kernel

theorem c470 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 470).take (475 - 470)) (3 + 470) S470
    (decStates 1 560679144943653871806510744833663284161971)).2 =
    (decStates 1 561200758227911496816045264693230283908506) := by
  decide +kernel

theorem c475 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 475).take (480 - 475)) (3 + 475) S475
    (decStates 1 561200758227911496816045264693230283908506)).2 =
    (decStates 1 561716870963353977466992005700447378919946) := by
  decide +kernel

theorem c480 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 480).take (485 - 480)) (3 + 480) S480
    (decStates 1 561716870963353977466992005700447378919946)).2 =
    (decStates 1 562228253219670081173139562608643201423187) := by
  decide +kernel

theorem c485 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 485).take (490 - 485)) (3 + 485) S485
    (decStates 1 562228253219670081173139562608643201423187)).2 =
    (decStates 1 562734908113120173625496587724923714522778) := by
  decide +kernel

theorem c490 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 490).take (495 - 490)) (3 + 490) S490
    (decStates 1 562734908113120173625496587724923714522778)).2 =
    (decStates 1 563240304180709216907042004223365771526227) := by
  decide +kernel

theorem c495 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 495).take (500 - 495)) (3 + 495) S495
    (decStates 1 563240304180709216907042004223365771526227)).2 =
    (decStates 1 563669990912383406817901885137843886731519) := by
  decide +kernel

/-- The run from stage `3` equals the run from stage `503`. -/
theorem seg : dpRun .rank4 3 tabRank4 qsAll schedNs (qsAll.drop 0) (3 + 0) S0
    (decStates 1 0) =
    dpRun .rank4 3 tabRank4 qsAll schedNs (qsAll.drop 500) (3 + 500) S500
    (decStates 1 563669990912383406817901885137843886731519) := by
  rw [run_chain _ _ _ 0 5 (by norm_num) (by norm_num) _ _ _ _ sS0 c0]
  rw [run_chain _ _ _ 5 10 (by norm_num) (by norm_num) _ _ _ _ sS5 c5]
  rw [run_chain _ _ _ 10 15 (by norm_num) (by norm_num) _ _ _ _ sS10 c10]
  rw [run_chain _ _ _ 15 20 (by norm_num) (by norm_num) _ _ _ _ sS15 c15]
  rw [run_chain _ _ _ 20 25 (by norm_num) (by norm_num) _ _ _ _ sS20 c20]
  rw [run_chain _ _ _ 25 30 (by norm_num) (by norm_num) _ _ _ _ sS25 c25]
  rw [run_chain _ _ _ 30 35 (by norm_num) (by norm_num) _ _ _ _ sS30 c30]
  rw [run_chain _ _ _ 35 40 (by norm_num) (by norm_num) _ _ _ _ sS35 c35]
  rw [run_chain _ _ _ 40 45 (by norm_num) (by norm_num) _ _ _ _ sS40 c40]
  rw [run_chain _ _ _ 45 50 (by norm_num) (by norm_num) _ _ _ _ sS45 c45]
  rw [run_chain _ _ _ 50 55 (by norm_num) (by norm_num) _ _ _ _ sS50 c50]
  rw [run_chain _ _ _ 55 60 (by norm_num) (by norm_num) _ _ _ _ sS55 c55]
  rw [run_chain _ _ _ 60 65 (by norm_num) (by norm_num) _ _ _ _ sS60 c60]
  rw [run_chain _ _ _ 65 70 (by norm_num) (by norm_num) _ _ _ _ sS65 c65]
  rw [run_chain _ _ _ 70 75 (by norm_num) (by norm_num) _ _ _ _ sS70 c70]
  rw [run_chain _ _ _ 75 80 (by norm_num) (by norm_num) _ _ _ _ sS75 c75]
  rw [run_chain _ _ _ 80 85 (by norm_num) (by norm_num) _ _ _ _ sS80 c80]
  rw [run_chain _ _ _ 85 90 (by norm_num) (by norm_num) _ _ _ _ sS85 c85]
  rw [run_chain _ _ _ 90 95 (by norm_num) (by norm_num) _ _ _ _ sS90 c90]
  rw [run_chain _ _ _ 95 100 (by norm_num) (by norm_num) _ _ _ _ sS95 c95]
  rw [run_chain _ _ _ 100 105 (by norm_num) (by norm_num) _ _ _ _ sS100 c100]
  rw [run_chain _ _ _ 105 110 (by norm_num) (by norm_num) _ _ _ _ sS105 c105]
  rw [run_chain _ _ _ 110 115 (by norm_num) (by norm_num) _ _ _ _ sS110 c110]
  rw [run_chain _ _ _ 115 120 (by norm_num) (by norm_num) _ _ _ _ sS115 c115]
  rw [run_chain _ _ _ 120 125 (by norm_num) (by norm_num) _ _ _ _ sS120 c120]
  rw [run_chain _ _ _ 125 130 (by norm_num) (by norm_num) _ _ _ _ sS125 c125]
  rw [run_chain _ _ _ 130 135 (by norm_num) (by norm_num) _ _ _ _ sS130 c130]
  rw [run_chain _ _ _ 135 140 (by norm_num) (by norm_num) _ _ _ _ sS135 c135]
  rw [run_chain _ _ _ 140 145 (by norm_num) (by norm_num) _ _ _ _ sS140 c140]
  rw [run_chain _ _ _ 145 150 (by norm_num) (by norm_num) _ _ _ _ sS145 c145]
  rw [run_chain _ _ _ 150 155 (by norm_num) (by norm_num) _ _ _ _ sS150 c150]
  rw [run_chain _ _ _ 155 160 (by norm_num) (by norm_num) _ _ _ _ sS155 c155]
  rw [run_chain _ _ _ 160 165 (by norm_num) (by norm_num) _ _ _ _ sS160 c160]
  rw [run_chain _ _ _ 165 170 (by norm_num) (by norm_num) _ _ _ _ sS165 c165]
  rw [run_chain _ _ _ 170 175 (by norm_num) (by norm_num) _ _ _ _ sS170 c170]
  rw [run_chain _ _ _ 175 180 (by norm_num) (by norm_num) _ _ _ _ sS175 c175]
  rw [run_chain _ _ _ 180 185 (by norm_num) (by norm_num) _ _ _ _ sS180 c180]
  rw [run_chain _ _ _ 185 190 (by norm_num) (by norm_num) _ _ _ _ sS185 c185]
  rw [run_chain _ _ _ 190 195 (by norm_num) (by norm_num) _ _ _ _ sS190 c190]
  rw [run_chain _ _ _ 195 200 (by norm_num) (by norm_num) _ _ _ _ sS195 c195]
  rw [run_chain _ _ _ 200 205 (by norm_num) (by norm_num) _ _ _ _ sS200 c200]
  rw [run_chain _ _ _ 205 210 (by norm_num) (by norm_num) _ _ _ _ sS205 c205]
  rw [run_chain _ _ _ 210 215 (by norm_num) (by norm_num) _ _ _ _ sS210 c210]
  rw [run_chain _ _ _ 215 220 (by norm_num) (by norm_num) _ _ _ _ sS215 c215]
  rw [run_chain _ _ _ 220 225 (by norm_num) (by norm_num) _ _ _ _ sS220 c220]
  rw [run_chain _ _ _ 225 230 (by norm_num) (by norm_num) _ _ _ _ sS225 c225]
  rw [run_chain _ _ _ 230 235 (by norm_num) (by norm_num) _ _ _ _ sS230 c230]
  rw [run_chain _ _ _ 235 240 (by norm_num) (by norm_num) _ _ _ _ sS235 c235]
  rw [run_chain _ _ _ 240 245 (by norm_num) (by norm_num) _ _ _ _ sS240 c240]
  rw [run_chain _ _ _ 245 250 (by norm_num) (by norm_num) _ _ _ _ sS245 c245]
  rw [run_chain _ _ _ 250 255 (by norm_num) (by norm_num) _ _ _ _ sS250 c250]
  rw [run_chain _ _ _ 255 260 (by norm_num) (by norm_num) _ _ _ _ sS255 c255]
  rw [run_chain _ _ _ 260 265 (by norm_num) (by norm_num) _ _ _ _ sS260 c260]
  rw [run_chain _ _ _ 265 270 (by norm_num) (by norm_num) _ _ _ _ sS265 c265]
  rw [run_chain _ _ _ 270 275 (by norm_num) (by norm_num) _ _ _ _ sS270 c270]
  rw [run_chain _ _ _ 275 280 (by norm_num) (by norm_num) _ _ _ _ sS275 c275]
  rw [run_chain _ _ _ 280 285 (by norm_num) (by norm_num) _ _ _ _ sS280 c280]
  rw [run_chain _ _ _ 285 290 (by norm_num) (by norm_num) _ _ _ _ sS285 c285]
  rw [run_chain _ _ _ 290 295 (by norm_num) (by norm_num) _ _ _ _ sS290 c290]
  rw [run_chain _ _ _ 295 300 (by norm_num) (by norm_num) _ _ _ _ sS295 c295]
  rw [run_chain _ _ _ 300 305 (by norm_num) (by norm_num) _ _ _ _ sS300 c300]
  rw [run_chain _ _ _ 305 310 (by norm_num) (by norm_num) _ _ _ _ sS305 c305]
  rw [run_chain _ _ _ 310 315 (by norm_num) (by norm_num) _ _ _ _ sS310 c310]
  rw [run_chain _ _ _ 315 320 (by norm_num) (by norm_num) _ _ _ _ sS315 c315]
  rw [run_chain _ _ _ 320 325 (by norm_num) (by norm_num) _ _ _ _ sS320 c320]
  rw [run_chain _ _ _ 325 330 (by norm_num) (by norm_num) _ _ _ _ sS325 c325]
  rw [run_chain _ _ _ 330 335 (by norm_num) (by norm_num) _ _ _ _ sS330 c330]
  rw [run_chain _ _ _ 335 340 (by norm_num) (by norm_num) _ _ _ _ sS335 c335]
  rw [run_chain _ _ _ 340 345 (by norm_num) (by norm_num) _ _ _ _ sS340 c340]
  rw [run_chain _ _ _ 345 350 (by norm_num) (by norm_num) _ _ _ _ sS345 c345]
  rw [run_chain _ _ _ 350 355 (by norm_num) (by norm_num) _ _ _ _ sS350 c350]
  rw [run_chain _ _ _ 355 360 (by norm_num) (by norm_num) _ _ _ _ sS355 c355]
  rw [run_chain _ _ _ 360 365 (by norm_num) (by norm_num) _ _ _ _ sS360 c360]
  rw [run_chain _ _ _ 365 370 (by norm_num) (by norm_num) _ _ _ _ sS365 c365]
  rw [run_chain _ _ _ 370 375 (by norm_num) (by norm_num) _ _ _ _ sS370 c370]
  rw [run_chain _ _ _ 375 380 (by norm_num) (by norm_num) _ _ _ _ sS375 c375]
  rw [run_chain _ _ _ 380 385 (by norm_num) (by norm_num) _ _ _ _ sS380 c380]
  rw [run_chain _ _ _ 385 390 (by norm_num) (by norm_num) _ _ _ _ sS385 c385]
  rw [run_chain _ _ _ 390 395 (by norm_num) (by norm_num) _ _ _ _ sS390 c390]
  rw [run_chain _ _ _ 395 400 (by norm_num) (by norm_num) _ _ _ _ sS395 c395]
  rw [run_chain _ _ _ 400 405 (by norm_num) (by norm_num) _ _ _ _ sS400 c400]
  rw [run_chain _ _ _ 405 410 (by norm_num) (by norm_num) _ _ _ _ sS405 c405]
  rw [run_chain _ _ _ 410 415 (by norm_num) (by norm_num) _ _ _ _ sS410 c410]
  rw [run_chain _ _ _ 415 420 (by norm_num) (by norm_num) _ _ _ _ sS415 c415]
  rw [run_chain _ _ _ 420 425 (by norm_num) (by norm_num) _ _ _ _ sS420 c420]
  rw [run_chain _ _ _ 425 430 (by norm_num) (by norm_num) _ _ _ _ sS425 c425]
  rw [run_chain _ _ _ 430 435 (by norm_num) (by norm_num) _ _ _ _ sS430 c430]
  rw [run_chain _ _ _ 435 440 (by norm_num) (by norm_num) _ _ _ _ sS435 c435]
  rw [run_chain _ _ _ 440 445 (by norm_num) (by norm_num) _ _ _ _ sS440 c440]
  rw [run_chain _ _ _ 445 450 (by norm_num) (by norm_num) _ _ _ _ sS445 c445]
  rw [run_chain _ _ _ 450 455 (by norm_num) (by norm_num) _ _ _ _ sS450 c450]
  rw [run_chain _ _ _ 455 460 (by norm_num) (by norm_num) _ _ _ _ sS455 c455]
  rw [run_chain _ _ _ 460 465 (by norm_num) (by norm_num) _ _ _ _ sS460 c460]
  rw [run_chain _ _ _ 465 470 (by norm_num) (by norm_num) _ _ _ _ sS465 c465]
  rw [run_chain _ _ _ 470 475 (by norm_num) (by norm_num) _ _ _ _ sS470 c470]
  rw [run_chain _ _ _ 475 480 (by norm_num) (by norm_num) _ _ _ _ sS475 c475]
  rw [run_chain _ _ _ 480 485 (by norm_num) (by norm_num) _ _ _ _ sS480 c480]
  rw [run_chain _ _ _ 485 490 (by norm_num) (by norm_num) _ _ _ _ sS485 c485]
  rw [run_chain _ _ _ 490 495 (by norm_num) (by norm_num) _ _ _ _ sS490 c490]
  rw [run_chain _ _ _ 495 500 (by norm_num) (by norm_num) _ _ _ _ sS495 c495]

end Rank40

end Run

end ListProg

end NDCS
