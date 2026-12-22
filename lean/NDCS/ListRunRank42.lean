/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: kernel run of the list program, label `rank4`, stages `1003 … 1502`

Part of the full kernel run (`N = 2500`) of the dynamic program `dpRun .rank4 3` of
`NDCS/ListProg.lean` (schedule `ns`, `W = 10^42`, `L = 45`; data conventions in
`NDCS/ListRunDefs.lean`). Each `c<a>` checks by `decide +kernel` that the states after the stages
`3 + a, …, 3 + b - 1` (`b = a + 5`, or `2498` at the end) are the given ones, starting from the store
`Stores.S<a>` and the given states; the states were printed by `#eval` and carry no trust.
`seg` chains them (with the store equations `Stores.sS<a>`): the run from stage `1003` equals
the run from stage `1503`. It is used in `NDCS/ListRunValue<label>.lean` to evaluate `dpValue`.
-/
import NDCS.ListRunStore3

namespace NDCS

namespace ListProg

namespace Run

namespace Rank42

open GridCert Stores Eval

theorem c1000 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1000).take (1005 - 1000)) (3 + 1000) S1000
    (decStates 1 582228274151207427598738736178620545642574)).2 =
    (decStates 1 582320045704929432880178993821252642967965) := by
  decide +kernel

theorem c1005 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1005).take (1010 - 1005)) (3 + 1005) S1005
    (decStates 1 582320045704929432880178993821252642967965)).2 =
    (decStates 1 582411093663294501155545365993759939087131) := by
  decide +kernel

theorem c1010 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1010).take (1015 - 1010)) (3 + 1010) S1010
    (decStates 1 582411093663294501155545365993759939087131)).2 =
    (decStates 1 582501728242800764476070125605500473662558) := by
  decide +kernel

theorem c1015 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1015).take (1020 - 1015)) (3 + 1015) S1015
    (decStates 1 582501728242800764476070125605500473662558)).2 =
    (decStates 1 582592316492782312607822931974117696660831) := by
  decide +kernel

theorem c1020 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1020).take (1025 - 1020)) (3 + 1020) S1020
    (decStates 1 582592316492782312607822931974117696660831)).2 =
    (decStates 1 582682399142375540972145824369833095819709) := by
  decide +kernel

theorem c1025 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1025).take (1030 - 1025)) (3 + 1025) S1025
    (decStates 1 582682399142375540972145824369833095819709)).2 =
    (decStates 1 582772105543749391937555400371514110723936) := by
  decide +kernel

theorem c1030 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1030).take (1035 - 1030)) (3 + 1030) S1030
    (decStates 1 582772105543749391937555400371514110723936)).2 =
    (decStates 1 582861706099218333604288752974542511176955) := by
  decide +kernel

theorem c1035 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1035).take (1040 - 1035)) (3 + 1035) S1035
    (decStates 1 582861706099218333604288752974542511176955)).2 =
    (decStates 1 582951116145511911007571151258099363689117) := by
  decide +kernel

theorem c1040 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1040).take (1045 - 1040)) (3 + 1040) S1040
    (decStates 1 582951116145511911007571151258099363689117)).2 =
    (decStates 1 583040200405194935596879940133508159731743) := by
  decide +kernel

theorem c1045 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1045).take (1050 - 1045)) (3 + 1045) S1045
    (decStates 1 583040200405194935596879940133508159731743)).2 =
    (decStates 1 583128823594735516539944192046971363300423) := by
  decide +kernel

theorem c1050 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1050).take (1055 - 1050)) (3 + 1050) S1050
    (decStates 1 583128823594735516539944192046971363300423)).2 =
    (decStates 1 583217118730062665225152776335655981531695) := by
  decide +kernel

theorem c1055 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1055).take (1060 - 1055)) (3 + 1055) S1055
    (decStates 1 583217118730062665225152776335655981531695)).2 =
    (decStates 1 583304873668157108763105894876084404498604) := by
  decide +kernel

theorem c1060 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1060).take (1065 - 1060)) (3 + 1060) S1060
    (decStates 1 583304873668157108763105894876084404498604)).2 =
    (decStates 1 583392248040235159328707156284397130700322) := by
  decide +kernel

theorem c1065 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1065).take (1070 - 1065)) (3 + 1065) S1065
    (decStates 1 583392248040235159328707156284397130700322)).2 =
    (decStates 1 583479227896217331542173371453222583341070) := by
  decide +kernel

theorem c1070 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1070).take (1075 - 1070)) (3 + 1070) S1070
    (decStates 1 583479227896217331542173371453222583341070)).2 =
    (decStates 1 583565964128021723688465786121627647052493) := by
  decide +kernel

theorem c1075 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1075).take (1080 - 1075)) (3 + 1075) S1075
    (decStates 1 583565964128021723688465786121627647052493)).2 =
    (decStates 1 583652441328383194683714109345860259837164) := by
  decide +kernel

theorem c1080 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1080).take (1085 - 1080)) (3 + 1080) S1080
    (decStates 1 583652441328383194683714109345860259837164)).2 =
    (decStates 1 583738873211651685513086509108919181906926) := by
  decide +kernel

theorem c1085 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1085).take (1090 - 1085)) (3 + 1085) S1085
    (decStates 1 583738873211651685513086509108919181906926)).2 =
    (decStates 1 583825165137946722974488778404131035705705) := by
  decide +kernel

theorem c1090 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1090).take (1095 - 1090)) (3 + 1090) S1090
    (decStates 1 583825165137946722974488778404131035705705)).2 =
    (decStates 1 583911152109555696203292539073158845179964) := by
  decide +kernel

theorem c1095 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1095).take (1100 - 1095)) (3 + 1095) S1095
    (decStates 1 583911152109555696203292539073158845179964)).2 =
    (decStates 1 583996868065980635792862529838437155080020) := by
  decide +kernel

theorem c1100 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1100).take (1105 - 1100)) (3 + 1100) S1100
    (decStates 1 583996868065980635792862529838437155080020)).2 =
    (decStates 1 584082432559964888649105812864276420755303) := by
  decide +kernel

theorem c1105 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1105).take (1110 - 1105)) (3 + 1105) S1105
    (decStates 1 584082432559964888649105812864276420755303)).2 =
    (decStates 1 584167450342888471990461225662798325566410) := by
  decide +kernel

theorem c1110 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1110).take (1115 - 1110)) (3 + 1110) S1110
    (decStates 1 584167450342888471990461225662798325566410)).2 =
    (decStates 1 584252124764470064593717850110170314922006) := by
  decide +kernel

theorem c1115 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1115).take (1120 - 1115)) (3 + 1115) S1115
    (decStates 1 584252124764470064593717850110170314922006)).2 =
    (decStates 1 584336545437348939094855333282702566310396) := by
  decide +kernel

theorem c1120 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1120).take (1125 - 1120)) (3 + 1120) S1120
    (decStates 1 584336545437348939094855333282702566310396)).2 =
    (decStates 1 584420746212221797456043387789363969743825) := by
  decide +kernel

theorem c1125 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1125).take (1130 - 1125)) (3 + 1125) S1125
    (decStates 1 584420746212221797456043387789363969743825)).2 =
    (decStates 1 584504360886083868705321226064868424124836) := by
  decide +kernel

theorem c1130 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1130).take (1135 - 1130)) (3 + 1130) S1130
    (decStates 1 584504360886083868705321226064868424124836)).2 =
    (decStates 1 584587691681899770724563216141892070528726) := by
  decide +kernel

theorem c1135 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1135).take (1140 - 1135)) (3 + 1135) S1135
    (decStates 1 584587691681899770724563216141892070528726)).2 =
    (decStates 1 584670792396087778947485814005754895946563) := by
  decide +kernel

theorem c1140 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1140).take (1145 - 1140)) (3 + 1140) S1140
    (decStates 1 584670792396087778947485814005754895946563)).2 =
    (decStates 1 584753641638857901594657752256386031748818) := by
  decide +kernel

theorem c1145 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1145).take (1150 - 1145)) (3 + 1145) S1145
    (decStates 1 584753641638857901594657752256386031748818)).2 =
    (decStates 1 584836055680231266356654107638437151126042) := by
  decide +kernel

theorem c1150 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1150).take (1155 - 1150)) (3 + 1150) S1150
    (decStates 1 584836055680231266356654107638437151126042)).2 =
    (decStates 1 584918175875644062839179407376900200353388) := by
  decide +kernel

theorem c1155 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1155).take (1160 - 1155)) (3 + 1155) S1155
    (decStates 1 584918175875644062839179407376900200353388)).2 =
    (decStates 1 584999988376918638695606572089247900522075) := by
  decide +kernel

theorem c1160 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1160).take (1165 - 1160)) (3 + 1160) S1160
    (decStates 1 584999988376918638695606572089247900522075)).2 =
    (decStates 1 585081558706724423147858280306296637411747) := by
  decide +kernel

theorem c1165 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1165).take (1170 - 1165)) (3 + 1165) S1165
    (decStates 1 585081558706724423147858280306296637411747)).2 =
    (decStates 1 585163072750233663263108103429929533782938) := by
  decide +kernel

theorem c1170 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1170).take (1175 - 1170)) (3 + 1170) S1170
    (decStates 1 585163072750233663263108103429929533782938)).2 =
    (decStates 1 585244435791865804889944694381029963665598) := by
  decide +kernel

theorem c1175 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1175).take (1180 - 1175)) (3 + 1175) S1175
    (decStates 1 585244435791865804889944694381029963665598)).2 =
    (decStates 1 585325414628389554267183273986051819399969) := by
  decide +kernel

theorem c1180 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1180).take (1185 - 1180)) (3 + 1180) S1180
    (decStates 1 585325414628389554267183273986051819399969)).2 =
    (decStates 1 585405759795061084916283845814076012764868) := by
  decide +kernel

theorem c1185 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1185).take (1190 - 1185)) (3 + 1185) S1185
    (decStates 1 585405759795061084916283845814076012764868)).2 =
    (decStates 1 585485851052583433530551793041759981214015) := by
  decide +kernel

theorem c1190 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1190).take (1195 - 1190)) (3 + 1190) S1190
    (decStates 1 585485851052583433530551793041759981214015)).2 =
    (decStates 1 585565610046075313941826472279637120375101) := by
  decide +kernel

theorem c1195 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1195).take (1200 - 1195)) (3 + 1195) S1195
    (decStates 1 585565610046075313941826472279637120375101)).2 =
    (decStates 1 585644958371510336745936137606459018099650) := by
  decide +kernel

theorem c1200 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1200).take (1205 - 1200)) (3 + 1200) S1200
    (decStates 1 585644958371510336745936137606459018099650)).2 =
    (decStates 1 585724070411860145766652234070132290346611) := by
  decide +kernel

theorem c1205 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1205).take (1210 - 1205)) (3 + 1205) S1205
    (decStates 1 585724070411860145766652234070132290346611)).2 =
    (decStates 1 585802945088669471912893730416231436932123) := by
  decide +kernel

theorem c1210 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1210).take (1215 - 1210)) (3 + 1210) S1210
    (decStates 1 585802945088669471912893730416231436932123)).2 =
    (decStates 1 585881613473709318355013528129730032904645) := by
  decide +kernel

theorem c1215 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1215).take (1220 - 1215)) (3 + 1215) S1215
    (decStates 1 585881613473709318355013528129730032904645)).2 =
    (decStates 1 585960004269728563226095370164779657262916) := by
  decide +kernel

theorem c1220 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1220).take (1225 - 1220)) (3 + 1220) S1220
    (decStates 1 585960004269728563226095370164779657262916)).2 =
    (decStates 1 586038071951676485542387227791353341244011) := by
  decide +kernel

theorem c1225 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1225).take (1230 - 1225)) (3 + 1225) S1225
    (decStates 1 586038071951676485542387227791353341244011)).2 =
    (decStates 1 586115513014372648290249744554168174560906) := by
  decide +kernel

theorem c1230 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1230).take (1235 - 1230)) (3 + 1230) S1230
    (decStates 1 586115513014372648290249744554168174560906)).2 =
    (decStates 1 586192322254351675866146189613842227814107) := by
  decide +kernel

theorem c1235 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1235).take (1240 - 1235)) (3 + 1235) S1235
    (decStates 1 586192322254351675866146189613842227814107)).2 =
    (decStates 1 586268939015193646979117865032522106273719) := by
  decide +kernel

theorem c1240 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1240).take (1245 - 1240)) (3 + 1240) S1240
    (decStates 1 586268939015193646979117865032522106273719)).2 =
    (decStates 1 586345225359662046750382348311199311317584) := by
  decide +kernel

theorem c1245 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1245).take (1250 - 1245)) (3 + 1245) S1245
    (decStates 1 586345225359662046750382348311199311317584)).2 =
    (decStates 1 586421385647003136530512793695019348264781) := by
  decide +kernel

theorem c1250 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1250).take (1255 - 1250)) (3 + 1250) S1250
    (decStates 1 586421385647003136530512793695019348264781)).2 =
    (decStates 1 586497004248536707851388820378405416241227) := by
  decide +kernel

theorem c1255 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1255).take (1260 - 1255)) (3 + 1255) S1255
    (decStates 1 586497004248536707851388820378405416241227)).2 =
    (decStates 1 586572426263342146603790710767632144660316) := by
  decide +kernel

theorem c1260 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1260).take (1265 - 1260)) (3 + 1260) S1260
    (decStates 1 586572426263342146603790710767632144660316)).2 =
    (decStates 1 586647564937977084751548264577315594948453) := by
  decide +kernel

theorem c1265 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1265).take (1270 - 1265)) (3 + 1265) S1265
    (decStates 1 586647564937977084751548264577315594948453)).2 =
    (decStates 1 586722541995240363323690901545043789365471) := by
  decide +kernel

theorem c1270 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1270).take (1275 - 1270)) (3 + 1270) S1270
    (decStates 1 586722541995240363323690901545043789365471)).2 =
    (decStates 1 586796838691839855384744118387262352400091) := by
  decide +kernel

theorem c1275 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1275).take (1280 - 1275)) (3 + 1275) S1275
    (decStates 1 586796838691839855384744118387262352400091)).2 =
    (decStates 1 586870789621270123252859084775422710718001) := by
  decide +kernel

theorem c1280 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1280).take (1285 - 1280)) (3 + 1280) S1280
    (decStates 1 586870789621270123252859084775422710718001)).2 =
    (decStates 1 586944424950095836478923265368544075240255) := by
  decide +kernel

theorem c1285 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1285).take (1290 - 1285)) (3 + 1285) S1285
    (decStates 1 586944424950095836478923265368544075240255)).2 =
    (decStates 1 587017462996727449884949254289732917105992) := by
  decide +kernel

theorem c1290 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1290).take (1295 - 1290)) (3 + 1290) S1290
    (decStates 1 587017462996727449884949254289732917105992)).2 =
    (decStates 1 587090136715992251200781342551605129023842) := by
  decide +kernel

theorem c1295 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1295).take (1300 - 1295)) (3 + 1295) S1295
    (decStates 1 587090136715992251200781342551605129023842)).2 =
    (decStates 1 587162559020989349573807038387524309954538) := by
  decide +kernel

theorem c1300 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1300).take (1305 - 1300)) (3 + 1300) S1300
    (decStates 1 587162559020989349573807038387524309954538)).2 =
    (decStates 1 587234593307079629977413756864499246694337) := by
  decide +kernel

theorem c1305 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1305).take (1310 - 1305)) (3 + 1305) S1305
    (decStates 1 587234593307079629977413756864499246694337)).2 =
    (decStates 1 587306357199617510979915754951260484300664) := by
  decide +kernel

theorem c1310 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1310).take (1315 - 1310)) (3 + 1310) S1310
    (decStates 1 587306357199617510979915754951260484300664)).2 =
    (decStates 1 587377534007763116856551542543005575256876) := by
  decide +kernel

theorem c1315 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1315).take (1320 - 1315)) (3 + 1315) S1315
    (decStates 1 587377534007763116856551542543005575256876)).2 =
    (decStates 1 587448304996032894690822845794654469458527) := by
  decide +kernel

theorem c1320 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1320).take (1325 - 1320)) (3 + 1320) S1320
    (decStates 1 587448304996032894690822845794654469458527)).2 =
    (decStates 1 587518850454533796053489049463153667039413) := by
  decide +kernel

theorem c1325 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1325).take (1330 - 1325)) (3 + 1325) S1325
    (decStates 1 587518850454533796053489049463153667039413)).2 =
    (decStates 1 587588903863393470291406120114855310569955) := by
  decide +kernel

theorem c1330 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1330).take (1335 - 1330)) (3 + 1330) S1330
    (decStates 1 587588903863393470291406120114855310569955)).2 =
    (decStates 1 587658598123531175271017885647749736709679) := by
  decide +kernel

theorem c1335 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1335).take (1340 - 1335)) (3 + 1335) S1335
    (decStates 1 587658598123531175271017885647749736709679)).2 =
    (decStates 1 587727704351668156763099362259855346226301) := by
  decide +kernel

theorem c1340 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1340).take (1345 - 1340)) (3 + 1340) S1340
    (decStates 1 587727704351668156763099362259855346226301)).2 =
    (decStates 1 587796576622825808441174516599126484475559) := by
  decide +kernel

theorem c1345 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1345).take (1350 - 1345)) (3 + 1345) S1345
    (decStates 1 587796576622825808441174516599126484475559)).2 =
    (decStates 1 587865112098748815340140460666144110246765) := by
  decide +kernel

theorem c1350 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1350).take (1355 - 1350)) (3 + 1350) S1350
    (decStates 1 587865112098748815340140460666144110246765)).2 =
    (decStates 1 587933349926426183574081676999226327527435) := by
  decide +kernel

theorem c1355 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1355).take (1360 - 1355)) (3 + 1355) S1355
    (decStates 1 587933349926426183574081676999226327527435)).2 =
    (decStates 1 588000986136246198988132382566216253418447) := by
  decide +kernel

theorem c1360 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1360).take (1365 - 1360)) (3 + 1360) S1360
    (decStates 1 588000986136246198988132382566216253418447)).2 =
    (decStates 1 588068363364901209218017731681326816224392) := by
  decide +kernel

theorem c1365 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1365).take (1370 - 1365)) (3 + 1365) S1365
    (decStates 1 588068363364901209218017731681326816224392)).2 =
    (decStates 1 588135414040825067781853653831004232534531) := by
  decide +kernel

theorem c1370 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1370).take (1375 - 1370)) (3 + 1370) S1370
    (decStates 1 588135414040825067781853653831004232534531)).2 =
    (decStates 1 588201965944612481889789355575761023452647) := by
  decide +kernel

theorem c1375 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1375).take (1380 - 1375)) (3 + 1375) S1375
    (decStates 1 588201965944612481889789355575761023452647)).2 =
    (decStates 1 588268080665113816998138531247858454357604) := by
  decide +kernel

theorem c1380 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1380).take (1385 - 1380)) (3 + 1380) S1380
    (decStates 1 588268080665113816998138531247858454357604)).2 =
    (decStates 1 588333890177333195831209508664904983309096) := by
  decide +kernel

theorem c1385 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1385).take (1390 - 1385)) (3 + 1385) S1385
    (decStates 1 588333890177333195831209508664904983309096)).2 =
    (decStates 1 588399383430916239906955541745185937171819) := by
  decide +kernel

theorem c1390 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1390).take (1395 - 1390)) (3 + 1390) S1390
    (decStates 1 588399383430916239906955541745185937171819)).2 =
    (decStates 1 588464271273462522585536279938998348169362) := by
  decide +kernel

theorem c1395 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1395).take (1400 - 1395)) (3 + 1395) S1395
    (decStates 1 588464271273462522585536279938998348169362)).2 =
    (decStates 1 588528631942756321005486701015335893437400) := by
  decide +kernel

theorem c1400 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1400).take (1405 - 1400)) (3 + 1400) S1400
    (decStates 1 588528631942756321005486701015335893437400)).2 =
    (decStates 1 588592573365462951631287553524782049867050) := by
  decide +kernel

theorem c1405 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1405).take (1410 - 1405)) (3 + 1405) S1405
    (decStates 1 588592573365462951631287553524782049867050)).2 =
    (decStates 1 588656011023982385010216522529661789877805) := by
  decide +kernel

theorem c1410 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1410).take (1415 - 1410)) (3 + 1410) S1410
    (decStates 1 588656011023982385010216522529661789877805)).2 =
    (decStates 1 588719131481096732784414301952525383756208) := by
  decide +kernel

theorem c1415 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1415).take (1420 - 1415)) (3 + 1415) S1415
    (decStates 1 588719131481096732784414301952525383756208)).2 =
    (decStates 1 588782083433689339394753770214898695824513) := by
  decide +kernel

theorem c1420 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1420).take (1425 - 1420)) (3 + 1420) S1420
    (decStates 1 588782083433689339394753770214898695824513)).2 =
    (decStates 1 588844579987646000558574775175988551373085) := by
  decide +kernel

theorem c1425 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1425).take (1430 - 1425)) (3 + 1425) S1425
    (decStates 1 588844579987646000558574775175988551373085)).2 =
    (decStates 1 588906805943057430330352093207891800560176) := by
  decide +kernel

theorem c1430 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1430).take (1435 - 1430)) (3 + 1430) S1430
    (decStates 1 588906805943057430330352093207891800560176)).2 =
    (decStates 1 588968839830256940243692461158724154745637) := by
  decide +kernel

theorem c1435 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1435).take (1440 - 1435)) (3 + 1435) S1435
    (decStates 1 588968839830256940243692461158724154745637)).2 =
    (decStates 1 589030471213280306756579627025986654100357) := by
  decide +kernel

theorem c1440 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1440).take (1445 - 1440)) (3 + 1440) S1440
    (decStates 1 589030471213280306756579627025986654100357)).2 =
    (decStates 1 589091700016416705905272457359674970090248) := by
  decide +kernel

theorem c1445 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1445).take (1450 - 1445)) (3 + 1445) S1445
    (decStates 1 589091700016416705905272457359674970090248)).2 =
    (decStates 1 589152614573268950638268933724660061388008) := by
  decide +kernel

theorem c1450 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1450).take (1455 - 1450)) (3 + 1450) S1450
    (decStates 1 589152614573268950638268933724660061388008)).2 =
    (decStates 1 589213194087046775150307929450028743945331) := by
  decide +kernel

theorem c1455 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1455).take (1460 - 1455)) (3 + 1455) S1455
    (decStates 1 589213194087046775150307929450028743945331)).2 =
    (decStates 1 589273232197321698983085158084142308731531) := by
  decide +kernel

theorem c1460 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1460).take (1465 - 1460)) (3 + 1460) S1460
    (decStates 1 589273232197321698983085158084142308731531)).2 =
    (decStates 1 589332996731622659068621742379759739967820) := by
  decide +kernel

theorem c1465 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1465).take (1470 - 1465)) (3 + 1465) S1465
    (decStates 1 589332996731622659068621742379759739967820)).2 =
    (decStates 1 589392502799907149965798356836962290455029) := by
  decide +kernel

theorem c1470 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1470).take (1475 - 1470)) (3 + 1470) S1470
    (decStates 1 589392502799907149965798356836962290455029)).2 =
    (decStates 1 589451484501545428181342186312320883712494) := by
  decide +kernel

theorem c1475 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1475).take (1480 - 1475)) (3 + 1475) S1475
    (decStates 1 589451484501545428181342186312320883712494)).2 =
    (decStates 1 589510130474009672946801959677099104920479) := by
  decide +kernel

theorem c1480 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1480).take (1485 - 1480)) (3 + 1480) S1480
    (decStates 1 589510130474009672946801959677099104920479)).2 =
    (decStates 1 589568486202056466086867876256567739492755) := by
  decide +kernel

theorem c1485 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1485).take (1490 - 1485)) (3 + 1485) S1485
    (decStates 1 589568486202056466086867876256567739492755)).2 =
    (decStates 1 589626495721050442055842979731749968285521) := by
  decide +kernel

theorem c1490 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1490).take (1495 - 1490)) (3 + 1490) S1490
    (decStates 1 589626495721050442055842979731749968285521)).2 =
    (decStates 1 589684304843662161073347827042347255262016) := by
  decide +kernel

theorem c1495 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1495).take (1500 - 1495)) (3 + 1495) S1495
    (decStates 1 589684304843662161073347827042347255262016)).2 =
    (decStates 1 589741862613716556434239514775553645718101) := by
  decide +kernel

/-- The run from stage `1003` equals the run from stage `1503`. -/
theorem seg : dpRun .rank4 3 tabRank4 qsAll schedNs (qsAll.drop 1000) (3 + 1000) S1000
    (decStates 1 582228274151207427598738736178620545642574) =
    dpRun .rank4 3 tabRank4 qsAll schedNs (qsAll.drop 1500) (3 + 1500) S1500
    (decStates 1 589741862613716556434239514775553645718101) := by
  rw [run_chain _ _ _ 1000 1005 (by norm_num) (by norm_num) _ _ _ _ sS1000 c1000]
  rw [run_chain _ _ _ 1005 1010 (by norm_num) (by norm_num) _ _ _ _ sS1005 c1005]
  rw [run_chain _ _ _ 1010 1015 (by norm_num) (by norm_num) _ _ _ _ sS1010 c1010]
  rw [run_chain _ _ _ 1015 1020 (by norm_num) (by norm_num) _ _ _ _ sS1015 c1015]
  rw [run_chain _ _ _ 1020 1025 (by norm_num) (by norm_num) _ _ _ _ sS1020 c1020]
  rw [run_chain _ _ _ 1025 1030 (by norm_num) (by norm_num) _ _ _ _ sS1025 c1025]
  rw [run_chain _ _ _ 1030 1035 (by norm_num) (by norm_num) _ _ _ _ sS1030 c1030]
  rw [run_chain _ _ _ 1035 1040 (by norm_num) (by norm_num) _ _ _ _ sS1035 c1035]
  rw [run_chain _ _ _ 1040 1045 (by norm_num) (by norm_num) _ _ _ _ sS1040 c1040]
  rw [run_chain _ _ _ 1045 1050 (by norm_num) (by norm_num) _ _ _ _ sS1045 c1045]
  rw [run_chain _ _ _ 1050 1055 (by norm_num) (by norm_num) _ _ _ _ sS1050 c1050]
  rw [run_chain _ _ _ 1055 1060 (by norm_num) (by norm_num) _ _ _ _ sS1055 c1055]
  rw [run_chain _ _ _ 1060 1065 (by norm_num) (by norm_num) _ _ _ _ sS1060 c1060]
  rw [run_chain _ _ _ 1065 1070 (by norm_num) (by norm_num) _ _ _ _ sS1065 c1065]
  rw [run_chain _ _ _ 1070 1075 (by norm_num) (by norm_num) _ _ _ _ sS1070 c1070]
  rw [run_chain _ _ _ 1075 1080 (by norm_num) (by norm_num) _ _ _ _ sS1075 c1075]
  rw [run_chain _ _ _ 1080 1085 (by norm_num) (by norm_num) _ _ _ _ sS1080 c1080]
  rw [run_chain _ _ _ 1085 1090 (by norm_num) (by norm_num) _ _ _ _ sS1085 c1085]
  rw [run_chain _ _ _ 1090 1095 (by norm_num) (by norm_num) _ _ _ _ sS1090 c1090]
  rw [run_chain _ _ _ 1095 1100 (by norm_num) (by norm_num) _ _ _ _ sS1095 c1095]
  rw [run_chain _ _ _ 1100 1105 (by norm_num) (by norm_num) _ _ _ _ sS1100 c1100]
  rw [run_chain _ _ _ 1105 1110 (by norm_num) (by norm_num) _ _ _ _ sS1105 c1105]
  rw [run_chain _ _ _ 1110 1115 (by norm_num) (by norm_num) _ _ _ _ sS1110 c1110]
  rw [run_chain _ _ _ 1115 1120 (by norm_num) (by norm_num) _ _ _ _ sS1115 c1115]
  rw [run_chain _ _ _ 1120 1125 (by norm_num) (by norm_num) _ _ _ _ sS1120 c1120]
  rw [run_chain _ _ _ 1125 1130 (by norm_num) (by norm_num) _ _ _ _ sS1125 c1125]
  rw [run_chain _ _ _ 1130 1135 (by norm_num) (by norm_num) _ _ _ _ sS1130 c1130]
  rw [run_chain _ _ _ 1135 1140 (by norm_num) (by norm_num) _ _ _ _ sS1135 c1135]
  rw [run_chain _ _ _ 1140 1145 (by norm_num) (by norm_num) _ _ _ _ sS1140 c1140]
  rw [run_chain _ _ _ 1145 1150 (by norm_num) (by norm_num) _ _ _ _ sS1145 c1145]
  rw [run_chain _ _ _ 1150 1155 (by norm_num) (by norm_num) _ _ _ _ sS1150 c1150]
  rw [run_chain _ _ _ 1155 1160 (by norm_num) (by norm_num) _ _ _ _ sS1155 c1155]
  rw [run_chain _ _ _ 1160 1165 (by norm_num) (by norm_num) _ _ _ _ sS1160 c1160]
  rw [run_chain _ _ _ 1165 1170 (by norm_num) (by norm_num) _ _ _ _ sS1165 c1165]
  rw [run_chain _ _ _ 1170 1175 (by norm_num) (by norm_num) _ _ _ _ sS1170 c1170]
  rw [run_chain _ _ _ 1175 1180 (by norm_num) (by norm_num) _ _ _ _ sS1175 c1175]
  rw [run_chain _ _ _ 1180 1185 (by norm_num) (by norm_num) _ _ _ _ sS1180 c1180]
  rw [run_chain _ _ _ 1185 1190 (by norm_num) (by norm_num) _ _ _ _ sS1185 c1185]
  rw [run_chain _ _ _ 1190 1195 (by norm_num) (by norm_num) _ _ _ _ sS1190 c1190]
  rw [run_chain _ _ _ 1195 1200 (by norm_num) (by norm_num) _ _ _ _ sS1195 c1195]
  rw [run_chain _ _ _ 1200 1205 (by norm_num) (by norm_num) _ _ _ _ sS1200 c1200]
  rw [run_chain _ _ _ 1205 1210 (by norm_num) (by norm_num) _ _ _ _ sS1205 c1205]
  rw [run_chain _ _ _ 1210 1215 (by norm_num) (by norm_num) _ _ _ _ sS1210 c1210]
  rw [run_chain _ _ _ 1215 1220 (by norm_num) (by norm_num) _ _ _ _ sS1215 c1215]
  rw [run_chain _ _ _ 1220 1225 (by norm_num) (by norm_num) _ _ _ _ sS1220 c1220]
  rw [run_chain _ _ _ 1225 1230 (by norm_num) (by norm_num) _ _ _ _ sS1225 c1225]
  rw [run_chain _ _ _ 1230 1235 (by norm_num) (by norm_num) _ _ _ _ sS1230 c1230]
  rw [run_chain _ _ _ 1235 1240 (by norm_num) (by norm_num) _ _ _ _ sS1235 c1235]
  rw [run_chain _ _ _ 1240 1245 (by norm_num) (by norm_num) _ _ _ _ sS1240 c1240]
  rw [run_chain _ _ _ 1245 1250 (by norm_num) (by norm_num) _ _ _ _ sS1245 c1245]
  rw [run_chain _ _ _ 1250 1255 (by norm_num) (by norm_num) _ _ _ _ sS1250 c1250]
  rw [run_chain _ _ _ 1255 1260 (by norm_num) (by norm_num) _ _ _ _ sS1255 c1255]
  rw [run_chain _ _ _ 1260 1265 (by norm_num) (by norm_num) _ _ _ _ sS1260 c1260]
  rw [run_chain _ _ _ 1265 1270 (by norm_num) (by norm_num) _ _ _ _ sS1265 c1265]
  rw [run_chain _ _ _ 1270 1275 (by norm_num) (by norm_num) _ _ _ _ sS1270 c1270]
  rw [run_chain _ _ _ 1275 1280 (by norm_num) (by norm_num) _ _ _ _ sS1275 c1275]
  rw [run_chain _ _ _ 1280 1285 (by norm_num) (by norm_num) _ _ _ _ sS1280 c1280]
  rw [run_chain _ _ _ 1285 1290 (by norm_num) (by norm_num) _ _ _ _ sS1285 c1285]
  rw [run_chain _ _ _ 1290 1295 (by norm_num) (by norm_num) _ _ _ _ sS1290 c1290]
  rw [run_chain _ _ _ 1295 1300 (by norm_num) (by norm_num) _ _ _ _ sS1295 c1295]
  rw [run_chain _ _ _ 1300 1305 (by norm_num) (by norm_num) _ _ _ _ sS1300 c1300]
  rw [run_chain _ _ _ 1305 1310 (by norm_num) (by norm_num) _ _ _ _ sS1305 c1305]
  rw [run_chain _ _ _ 1310 1315 (by norm_num) (by norm_num) _ _ _ _ sS1310 c1310]
  rw [run_chain _ _ _ 1315 1320 (by norm_num) (by norm_num) _ _ _ _ sS1315 c1315]
  rw [run_chain _ _ _ 1320 1325 (by norm_num) (by norm_num) _ _ _ _ sS1320 c1320]
  rw [run_chain _ _ _ 1325 1330 (by norm_num) (by norm_num) _ _ _ _ sS1325 c1325]
  rw [run_chain _ _ _ 1330 1335 (by norm_num) (by norm_num) _ _ _ _ sS1330 c1330]
  rw [run_chain _ _ _ 1335 1340 (by norm_num) (by norm_num) _ _ _ _ sS1335 c1335]
  rw [run_chain _ _ _ 1340 1345 (by norm_num) (by norm_num) _ _ _ _ sS1340 c1340]
  rw [run_chain _ _ _ 1345 1350 (by norm_num) (by norm_num) _ _ _ _ sS1345 c1345]
  rw [run_chain _ _ _ 1350 1355 (by norm_num) (by norm_num) _ _ _ _ sS1350 c1350]
  rw [run_chain _ _ _ 1355 1360 (by norm_num) (by norm_num) _ _ _ _ sS1355 c1355]
  rw [run_chain _ _ _ 1360 1365 (by norm_num) (by norm_num) _ _ _ _ sS1360 c1360]
  rw [run_chain _ _ _ 1365 1370 (by norm_num) (by norm_num) _ _ _ _ sS1365 c1365]
  rw [run_chain _ _ _ 1370 1375 (by norm_num) (by norm_num) _ _ _ _ sS1370 c1370]
  rw [run_chain _ _ _ 1375 1380 (by norm_num) (by norm_num) _ _ _ _ sS1375 c1375]
  rw [run_chain _ _ _ 1380 1385 (by norm_num) (by norm_num) _ _ _ _ sS1380 c1380]
  rw [run_chain _ _ _ 1385 1390 (by norm_num) (by norm_num) _ _ _ _ sS1385 c1385]
  rw [run_chain _ _ _ 1390 1395 (by norm_num) (by norm_num) _ _ _ _ sS1390 c1390]
  rw [run_chain _ _ _ 1395 1400 (by norm_num) (by norm_num) _ _ _ _ sS1395 c1395]
  rw [run_chain _ _ _ 1400 1405 (by norm_num) (by norm_num) _ _ _ _ sS1400 c1400]
  rw [run_chain _ _ _ 1405 1410 (by norm_num) (by norm_num) _ _ _ _ sS1405 c1405]
  rw [run_chain _ _ _ 1410 1415 (by norm_num) (by norm_num) _ _ _ _ sS1410 c1410]
  rw [run_chain _ _ _ 1415 1420 (by norm_num) (by norm_num) _ _ _ _ sS1415 c1415]
  rw [run_chain _ _ _ 1420 1425 (by norm_num) (by norm_num) _ _ _ _ sS1420 c1420]
  rw [run_chain _ _ _ 1425 1430 (by norm_num) (by norm_num) _ _ _ _ sS1425 c1425]
  rw [run_chain _ _ _ 1430 1435 (by norm_num) (by norm_num) _ _ _ _ sS1430 c1430]
  rw [run_chain _ _ _ 1435 1440 (by norm_num) (by norm_num) _ _ _ _ sS1435 c1435]
  rw [run_chain _ _ _ 1440 1445 (by norm_num) (by norm_num) _ _ _ _ sS1440 c1440]
  rw [run_chain _ _ _ 1445 1450 (by norm_num) (by norm_num) _ _ _ _ sS1445 c1445]
  rw [run_chain _ _ _ 1450 1455 (by norm_num) (by norm_num) _ _ _ _ sS1450 c1450]
  rw [run_chain _ _ _ 1455 1460 (by norm_num) (by norm_num) _ _ _ _ sS1455 c1455]
  rw [run_chain _ _ _ 1460 1465 (by norm_num) (by norm_num) _ _ _ _ sS1460 c1460]
  rw [run_chain _ _ _ 1465 1470 (by norm_num) (by norm_num) _ _ _ _ sS1465 c1465]
  rw [run_chain _ _ _ 1470 1475 (by norm_num) (by norm_num) _ _ _ _ sS1470 c1470]
  rw [run_chain _ _ _ 1475 1480 (by norm_num) (by norm_num) _ _ _ _ sS1475 c1475]
  rw [run_chain _ _ _ 1480 1485 (by norm_num) (by norm_num) _ _ _ _ sS1480 c1480]
  rw [run_chain _ _ _ 1485 1490 (by norm_num) (by norm_num) _ _ _ _ sS1485 c1485]
  rw [run_chain _ _ _ 1490 1495 (by norm_num) (by norm_num) _ _ _ _ sS1490 c1490]
  rw [run_chain _ _ _ 1495 1500 (by norm_num) (by norm_num) _ _ _ _ sS1495 c1495]

end Rank42

end Run

end ListProg

end NDCS
