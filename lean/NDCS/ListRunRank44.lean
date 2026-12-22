/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: kernel run of the list program, label `rank4`, stages `2003 … 2500`

Part of the full kernel run (`N = 2500`) of the dynamic program `dpRun .rank4 3` of
`NDCS/ListProg.lean` (schedule `ns`, `W = 10^42`, `L = 45`; data conventions in
`NDCS/ListRunDefs.lean`). Each `c<a>` checks by `decide +kernel` that the states after the stages
`3 + a, …, 3 + b - 1` (`b = a + 5`, or `2498` at the end) are the given ones, starting from the store
`Stores.S<a>` and the given states; the states were printed by `#eval` and carry no trust.
`seg` chains them (with the store equations `Stores.sS<a>`): the run from stage `2003` equals
the run from stage `2501`. It is used in `NDCS/ListRunValue<label>.lean` to evaluate `dpValue`.
-/
import NDCS.ListRunStore4

namespace NDCS

namespace ListProg

namespace Run

namespace Rank44

open GridCert Stores Eval

theorem c2000 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2000).take (2005 - 2000)) (3 + 2000) S2000
    (decStates 1 593749932662148034976052485497598015796060)).2 =
    (decStates 1 593779041517081096340825876384738162099344) := by
  decide +kernel

theorem c2005 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2005).take (2010 - 2005)) (3 + 2005) S2005
    (decStates 1 593779041517081096340825876384738162099344)).2 =
    (decStates 1 593808098627177472959178253745871534512765) := by
  decide +kernel

theorem c2010 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2010).take (2015 - 2010)) (3 + 2010) S2010
    (decStates 1 593808098627177472959178253745871534512765)).2 =
    (decStates 1 593837139785484014434278741448678231562015) := by
  decide +kernel

theorem c2015 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2015).take (2020 - 2015)) (3 + 2015) S2015
    (decStates 1 593837139785484014434278741448678231562015)).2 =
    (decStates 1 593866087336851164820213510908372227770036) := by
  decide +kernel

theorem c2020 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2020).take (2025 - 2020)) (3 + 2020) S2020
    (decStates 1 593866087336851164820213510908372227770036)).2 =
    (decStates 1 593894998397908452530908279303660662511216) := by
  decide +kernel

theorem c2025 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2025).take (2030 - 2025)) (3 + 2025) S2025
    (decStates 1 593894998397908452530908279303660662511216)).2 =
    (decStates 1 593923818360367383089417489914868929998586) := by
  decide +kernel

theorem c2030 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2030).take (2035 - 2030)) (3 + 2030) S2030
    (decStates 1 593923818360367383089417489914868929998586)).2 =
    (decStates 1 593952553249701058275650516724309760567611) := by
  decide +kernel

theorem c2035 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2035).take (2040 - 2035)) (3 + 2035) S2035
    (decStates 1 593952553249701058275650516724309760567611)).2 =
    (decStates 1 593981229000546183763694644973152414480883) := by
  decide +kernel

theorem c2040 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2040).take (2045 - 2040)) (3 + 2040) S2040
    (decStates 1 593981229000546183763694644973152414480883)).2 =
    (decStates 1 594009817418042705490873113600389749647621) := by
  decide +kernel

theorem c2045 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2045).take (2050 - 2045)) (3 + 2045) S2045
    (decStates 1 594009817418042705490873113600389749647621)).2 =
    (decStates 1 594038319776114293466226269250012504841772) := by
  decide +kernel

theorem c2050 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2050).take (2055 - 2050)) (3 + 2050) S2050
    (decStates 1 594038319776114293466226269250012504841772)).2 =
    (decStates 1 594066800189056978788628169037199197572641) := by
  decide +kernel

theorem c2055 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2055).take (2060 - 2055)) (3 + 2055) S2055
    (decStates 1 594066800189056978788628169037199197572641)).2 =
    (decStates 1 594095231781897348216411713374721261593940) := by
  decide +kernel

theorem c2060 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2060).take (2065 - 2060)) (3 + 2060) S2060
    (decStates 1 594095231781897348216411713374721261593940)).2 =
    (decStates 1 594123611063428095457408759178789564549516) := by
  decide +kernel

theorem c2065 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2065).take (2070 - 2065)) (3 + 2065) S2065
    (decStates 1 594123611063428095457408759178789564549516)).2 =
    (decStates 1 594151942476182411120193603509279261528321) := by
  decide +kernel

theorem c2070 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2070).take (2075 - 2070)) (3 + 2070) S2070
    (decStates 1 594151942476182411120193603509279261528321)).2 =
    (decStates 1 594180202911901046743241525292591740580722) := by
  decide +kernel

theorem c2075 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2075).take (2080 - 2075)) (3 + 2075) S2075
    (decStates 1 594180202911901046743241525292591740580722)).2 =
    (decStates 1 594208443074832686685633030031829153205111) := by
  decide +kernel

theorem c2080 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2080).take (2085 - 2080)) (3 + 2080) S2080
    (decStates 1 594208443074832686685633030031829153205111)).2 =
    (decStates 1 594236604136892587026472080532756881253483) := by
  decide +kernel

theorem c2085 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2085).take (2090 - 2085)) (3 + 2085) S2085
    (decStates 1 594236604136892587026472080532756881253483)).2 =
    (decStates 1 594264734325233284237744831096552763136412) := by
  decide +kernel

theorem c2090 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2090).take (2095 - 2090)) (3 + 2090) S2090
    (decStates 1 594264734325233284237744831096552763136412)).2 =
    (decStates 1 594292819790886191990029108267857212311200) := by
  decide +kernel

theorem c2095 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2095).take (2100 - 2095)) (3 + 2095) S2095
    (decStates 1 594292819790886191990029108267857212311200)).2 =
    (decStates 1 594320869581553327253349468195664968220288) := by
  decide +kernel

theorem c2100 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2100).take (2105 - 2100)) (3 + 2100) S2100
    (decStates 1 594320869581553327253349468195664968220288)).2 =
    (decStates 1 594348844806057151796998907709215340651718) := by
  decide +kernel

theorem c2105 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2105).take (2110 - 2105)) (3 + 2105) S2105
    (decStates 1 594348844806057151796998907709215340651718)).2 =
    (decStates 1 594376756854943338876790256242316423755788) := by
  decide +kernel

theorem c2110 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2110).take (2115 - 2110)) (3 + 2110) S2110
    (decStates 1 594376756854943338876790256242316423755788)).2 =
    (decStates 1 594404643167830123333723204594090218727594) := by
  decide +kernel

theorem c2115 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2115).take (2120 - 2115)) (3 + 2115) S2115
    (decStates 1 594404643167830123333723204594090218727594)).2 =
    (decStates 1 594432456019539898952054662287889209754483) := by
  decide +kernel

theorem c2120 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2120).take (2125 - 2120)) (3 + 2120) S2120
    (decStates 1 594432456019539898952054662287889209754483)).2 =
    (decStates 1 594460205634796908312633965462048653486364) := by
  decide +kernel

theorem c2125 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2125).take (2130 - 2125)) (3 + 2125) S2125
    (decStates 1 594460205634796908312633965462048653486364)).2 =
    (decStates 1 594487818879785969743207699976046209352793) := by
  decide +kernel

theorem c2130 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2130).take (2135 - 2130)) (3 + 2130) S2130
    (decStates 1 594487818879785969743207699976046209352793)).2 =
    (decStates 1 594515325158165906745508482960850609655524) := by
  decide +kernel

theorem c2135 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2135).take (2140 - 2135)) (3 + 2135) S2135
    (decStates 1 594515325158165906745508482960850609655524)).2 =
    (decStates 1 594542766009986117564974614408551139097621) := by
  decide +kernel

theorem c2140 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2140).take (2145 - 2140)) (3 + 2140) S2140
    (decStates 1 594542766009986117564974614408551139097621)).2 =
    (decStates 1 594570132544589479242806320373987774158439) := by
  decide +kernel

theorem c2145 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2145).take (2150 - 2145)) (3 + 2145) S2145
    (decStates 1 594570132544589479242806320373987774158439)).2 =
    (decStates 1 594597332917182971899497244602372224207940) := by
  decide +kernel

theorem c2150 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2150).take (2155 - 2150)) (3 + 2150) S2150
    (decStates 1 594597332917182971899497244602372224207940)).2 =
    (decStates 1 594624460259807767103363033719263200818776) := by
  decide +kernel

theorem c2155 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2155).take (2160 - 2155)) (3 + 2155) S2155
    (decStates 1 594624460259807767103363033719263200818776)).2 =
    (decStates 1 594651484933365330110498918282857199257863) := by
  decide +kernel

theorem c2160 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2160).take (2165 - 2160)) (3 + 2160) S2160
    (decStates 1 594651484933365330110498918282857199257863)).2 =
    (decStates 1 594678430103337525058317873319203389749781) := by
  decide +kernel

theorem c2165 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2165).take (2170 - 2165)) (3 + 2165) S2165
    (decStates 1 594678430103337525058317873319203389749781)).2 =
    (decStates 1 594705304600608711890745363889862622714708) := by
  decide +kernel

theorem c2170 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2170).take (2175 - 2170)) (3 + 2170) S2170
    (decStates 1 594705304600608711890745363889862622714708)).2 =
    (decStates 1 594732074663317114146520370078356652365838) := by
  decide +kernel

theorem c2175 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2175).take (2180 - 2175)) (3 + 2175) S2175
    (decStates 1 594732074663317114146520370078356652365838)).2 =
    (decStates 1 594758795725803030693647325345919113913778) := by
  decide +kernel

theorem c2180 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2180).take (2185 - 2180)) (3 + 2180) S2180
    (decStates 1 594758795725803030693647325345919113913778)).2 =
    (decStates 1 594785464511395029169699972581060390659821) := by
  decide +kernel

theorem c2185 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2185).take (2190 - 2185)) (3 + 2185) S2185
    (decStates 1 594785464511395029169699972581060390659821)).2 =
    (decStates 1 594812042195850510507602762844006580503208) := by
  decide +kernel

theorem c2190 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2190).take (2195 - 2190)) (3 + 2190) S2190
    (decStates 1 594812042195850510507602762844006580503208)).2 =
    (decStates 1 594838524485080587042876964168301190648508) := by
  decide +kernel

theorem c2195 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2195).take (2200 - 2195)) (3 + 2195) S2195
    (decStates 1 594838524485080587042876964168301190648508)).2 =
    (decStates 1 594864981186188336462064295353960611889615) := by
  decide +kernel

theorem c2200 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2200).take (2205 - 2200)) (3 + 2200) S2200
    (decStates 1 594864981186188336462064295353960611889615)).2 =
    (decStates 1 594891440070108027470850430293983444572292) := by
  decide +kernel

theorem c2205 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2205).take (2210 - 2205)) (3 + 2205) S2205
    (decStates 1 594891440070108027470850430293983444572292)).2 =
    (decStates 1 594917888164320330775485800548470410894657) := by
  decide +kernel

theorem c2210 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2210).take (2215 - 2210)) (3 + 2210) S2210
    (decStates 1 594917888164320330775485800548470410894657)).2 =
    (decStates 1 594944279377677354361143151387336066148621) := by
  decide +kernel

theorem c2215 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2215).take (2220 - 2215)) (3 + 2215) S2215
    (decStates 1 594944279377677354361143151387336066148621)).2 =
    (decStates 1 594970621096337552062115113805274472143191) := by
  decide +kernel

theorem c2220 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2220).take (2225 - 2220)) (3 + 2220) S2220
    (decStates 1 594970621096337552062115113805274472143191)).2 =
    (decStates 1 594996866587905775292688939176529062723127) := by
  decide +kernel

theorem c2225 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2225).take (2230 - 2225)) (3 + 2225) S2225
    (decStates 1 594996866587905775292688939176529062723127)).2 =
    (decStates 1 595022989296573671689909823478147278506045) := by
  decide +kernel

theorem c2230 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2230).take (2235 - 2230)) (3 + 2230) S2230
    (decStates 1 595022989296573671689909823478147278506045)).2 =
    (decStates 1 595049062440310651805262912506025755037310) := by
  decide +kernel

theorem c2235 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2235).take (2240 - 2235)) (3 + 2235) S2235
    (decStates 1 595049062440310651805262912506025755037310)).2 =
    (decStates 1 595075087031136497649242030933473227090816) := by
  decide +kernel

theorem c2240 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2240).take (2245 - 2240)) (3 + 2240) S2240
    (decStates 1 595075087031136497649242030933473227090816)).2 =
    (decStates 1 595101035648670151971361718360347843497320) := by
  decide +kernel

theorem c2245 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2245).take (2250 - 2245)) (3 + 2245) S2245
    (decStates 1 595101035648670151971361718360347843497320)).2 =
    (decStates 1 595126912549697188268552572487010123524873) := by
  decide +kernel

theorem c2250 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2250).take (2255 - 2250)) (3 + 2250) S2250
    (decStates 1 595126912549697188268552572487010123524873)).2 =
    (decStates 1 595152719813392843555146662731840997283549) := by
  decide +kernel

theorem c2255 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2255).take (2260 - 2255)) (3 + 2255) S2255
    (decStates 1 595152719813392843555146662731840997283549)).2 =
    (decStates 1 595178489780665944061478027705574306193871) := by
  decide +kernel

theorem c2260 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2260).take (2265 - 2260)) (3 + 2260) S2260
    (decStates 1 595178489780665944061478027705574306193871)).2 =
    (decStates 1 595204221342496839583956900576460768193485) := by
  decide +kernel

theorem c2265 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2265).take (2270 - 2265)) (3 + 2265) S2265
    (decStates 1 595204221342496839583956900576460768193485)).2 =
    (decStates 1 595229890518321354853115592845492163526430) := by
  decide +kernel

theorem c2270 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2270).take (2275 - 2270)) (3 + 2270) S2270
    (decStates 1 595229890518321354853115592845492163526430)).2 =
    (decStates 1 595255512804721736415389636521821561501053) := by
  decide +kernel

theorem c2275 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2275).take (2280 - 2275)) (3 + 2275) S2275
    (decStates 1 595255512804721736415389636521821561501053)).2 =
    (decStates 1 595281103705422465837528308712721325986442) := by
  decide +kernel

theorem c2280 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2280).take (2285 - 2280)) (3 + 2280) S2280
    (decStates 1 595281103705422465837528308712721325986442)).2 =
    (decStates 1 595306635232093317799163417644292836673256) := by
  decide +kernel

theorem c2285 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2285).take (2290 - 2285)) (3 + 2285) S2285
    (decStates 1 595306635232093317799163417644292836673256)).2 =
    (decStates 1 595332081551040831820384158905404198429660) := by
  decide +kernel

theorem c2290 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2290).take (2295 - 2290)) (3 + 2290) S2290
    (decStates 1 595332081551040831820384158905404198429660)).2 =
    (decStates 1 595357425298014063171545804119801196344997) := by
  decide +kernel

theorem c2295 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2295).take (2300 - 2295)) (3 + 2295) S2295
    (decStates 1 595357425298014063171545804119801196344997)).2 =
    (decStates 1 595382747533985549961230274124005675231914) := by
  decide +kernel

theorem c2300 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2300).take (2305 - 2300)) (3 + 2300) S2300
    (decStates 1 595382747533985549961230274124005675231914)).2 =
    (decStates 1 595408022579261894726587517680347002290021) := by
  decide +kernel

theorem c2305 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2305).take (2310 - 2305)) (3 + 2305) S2305
    (decStates 1 595408022579261894726587517680347002290021)).2 =
    (decStates 1 595433220794833109573215212196156547693656) := by
  decide +kernel

theorem c2310 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2310).take (2315 - 2310)) (3 + 2310) S2310
    (decStates 1 595433220794833109573215212196156547693656)).2 =
    (decStates 1 595458337095595999552975441076038624927126) := by
  decide +kernel

theorem c2315 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2315).take (2320 - 2315)) (3 + 2315) S2315
    (decStates 1 595458337095595999552975441076038624927126)).2 =
    (decStates 1 595483389829626306093488150600675463441671) := by
  decide +kernel

theorem c2320 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2320).take (2325 - 2320)) (3 + 2320) S2320
    (decStates 1 595483389829626306093488150600675463441671)).2 =
    (decStates 1 595508342557158571497214901704848410940365) := by
  decide +kernel

theorem c2325 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2325).take (2330 - 2325)) (3 + 2325) S2325
    (decStates 1 595508342557158571497214901704848410940365)).2 =
    (decStates 1 595533182380055878899549157891304767333506) := by
  decide +kernel

theorem c2330 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2330).take (2335 - 2330)) (3 + 2330) S2330
    (decStates 1 595533182380055878899549157891304767333506)).2 =
    (decStates 1 595557967729568375226892971995144870464861) := by
  decide +kernel

theorem c2335 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2335).take (2340 - 2335)) (3 + 2335) S2335
    (decStates 1 595557967729568375226892971995144870464861)).2 =
    (decStates 1 595582734705391274535670998626639548263575) := by
  decide +kernel

theorem c2340 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2340).take (2345 - 2340)) (3 + 2340) S2340
    (decStates 1 595582734705391274535670998626639548263575)).2 =
    (decStates 1 595607386136826334134608511737232886264135) := by
  decide +kernel

theorem c2345 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2345).take (2350 - 2345)) (3 + 2345) S2345
    (decStates 1 595607386136826334134608511737232886264135)).2 =
    (decStates 1 595631962028148035216386335852730179437949) := by
  decide +kernel

theorem c2350 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2350).take (2355 - 2350)) (3 + 2350) S2350
    (decStates 1 595631962028148035216386335852730179437949)).2 =
    (decStates 1 595656482372486779935119223979334882691630) := by
  decide +kernel

theorem c2355 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2355).take (2360 - 2355)) (3 + 2355) S2355
    (decStates 1 595656482372486779935119223979334882691630)).2 =
    (decStates 1 595680940191131995220847522037184184682548) := by
  decide +kernel

theorem c2360 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2360).take (2365 - 2360)) (3 + 2360) S2360
    (decStates 1 595680940191131995220847522037184184682548)).2 =
    (decStates 1 595705375070800093627890226360513893871309) := by
  decide +kernel

theorem c2365 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2365).take (2370 - 2365)) (3 + 2365) S2365
    (decStates 1 595705375070800093627890226360513893871309)).2 =
    (decStates 1 595729732533825241117403045916805138289166) := by
  decide +kernel

theorem c2370 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2370).take (2375 - 2370)) (3 + 2370) S2370
    (decStates 1 595729732533825241117403045916805138289166)).2 =
    (decStates 1 595754008664990759086577401525167010342804) := by
  decide +kernel

theorem c2375 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2375).take (2380 - 2375)) (3 + 2375) S2375
    (decStates 1 595754008664990759086577401525167010342804)).2 =
    (decStates 1 595778245810499604845556602059352886881854) := by
  decide +kernel

theorem c2380 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2380).take (2385 - 2380)) (3 + 2380) S2380
    (decStates 1 595778245810499604845556602059352886881854)).2 =
    (decStates 1 595802447848954026503620861808330306868688) := by
  decide +kernel

theorem c2385 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2385).take (2390 - 2385)) (3 + 2385) S2385
    (decStates 1 595802447848954026503620861808330306868688)).2 =
    (decStates 1 595826537281511579895116162281006502488823) := by
  decide +kernel

theorem c2390 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2390).take (2395 - 2390)) (3 + 2390) S2390
    (decStates 1 595826537281511579895116162281006502488823)).2 =
    (decStates 1 595850557238251320650311852258866139977560) := by
  decide +kernel

theorem c2395 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2395).take (2400 - 2395)) (3 + 2395) S2395
    (decStates 1 595850557238251320650311852258866139977560)).2 =
    (decStates 1 595874497048080068807401220009098927729472) := by
  decide +kernel

theorem c2400 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2400).take (2405 - 2400)) (3 + 2400) S2400
    (decStates 1 595874497048080068807401220009098927729472)).2 =
    (decStates 1 595898395673692575134487313068640786574443) := by
  decide +kernel

theorem c2405 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2405).take (2410 - 2405)) (3 + 2405) S2405
    (decStates 1 595898395673692575134487313068640786574443)).2 =
    (decStates 1 595922192860332375755065330076445110931409) := by
  decide +kernel

theorem c2410 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2410).take (2415 - 2410)) (3 + 2410) S2410
    (decStates 1 595922192860332375755065330076445110931409)).2 =
    (decStates 1 595945976766407014910368139843816397595608) := by
  decide +kernel

theorem c2415 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2415).take (2420 - 2415)) (3 + 2415) S2415
    (decStates 1 595945976766407014910368139843816397595608)).2 =
    (decStates 1 595969703800117646629479622781391919545516) := by
  decide +kernel

theorem c2420 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2420).take (2425 - 2420)) (3 + 2420) S2420
    (decStates 1 595969703800117646629479622781391919545516)).2 =
    (decStates 1 595993407695038393460596384204226090161172) := by
  decide +kernel

theorem c2425 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2425).take (2430 - 2425)) (3 + 2425) S2425
    (decStates 1 595993407695038393460596384204226090161172)).2 =
    (decStates 1 596017070070431106833028228770397058035364) := by
  decide +kernel

theorem c2430 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2430).take (2435 - 2430)) (3 + 2430) S2430
    (decStates 1 596017070070431106833028228770397058035364)).2 =
    (decStates 1 596040637966502877133054149650906087954828) := by
  decide +kernel

theorem c2435 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2435).take (2440 - 2435)) (3 + 2435) S2435
    (decStates 1 596040637966502877133054149650906087954828)).2 =
    (decStates 1 596064138312228833134336946184266279152688) := by
  decide +kernel

theorem c2440 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2440).take (2445 - 2440)) (3 + 2440) S2440
    (decStates 1 596064138312228833134336946184266279152688)).2 =
    (decStates 1 596087583573779540206157382065123741277644) := by
  decide +kernel

theorem c2445 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2445).take (2450 - 2445)) (3 + 2445) S2445
    (decStates 1 596087583573779540206157382065123741277644)).2 =
    (decStates 1 596110971799346210107512427580490529368184) := by
  decide +kernel

theorem c2450 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2450).take (2455 - 2450)) (3 + 2450) S2450
    (decStates 1 596110971799346210107512427580490529368184)).2 =
    (decStates 1 596134314407085064401861342900363655077265) := by
  decide +kernel

theorem c2455 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2455).take (2460 - 2455)) (3 + 2455) S2455
    (decStates 1 596134314407085064401861342900363655077265)).2 =
    (decStates 1 596157554328666040330100333055272986234895) := by
  decide +kernel

theorem c2460 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2460).take (2465 - 2460)) (3 + 2460) S2460
    (decStates 1 596157554328666040330100333055272986234895)).2 =
    (decStates 1 596180712552805606427869585784950046395811) := by
  decide +kernel

theorem c2465 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2465).take (2470 - 2465)) (3 + 2465) S2465
    (decStates 1 596180712552805606427869585784950046395811)).2 =
    (decStates 1 596203833540932224112376458433969746432430) := by
  decide +kernel

theorem c2470 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2470).take (2475 - 2470)) (3 + 2470) S2470
    (decStates 1 596203833540932224112376458433969746432430)).2 =
    (decStates 1 596226920999291041828367128016324315914208) := by
  decide +kernel

theorem c2475 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2475).take (2480 - 2475)) (3 + 2475) S2475
    (decStates 1 596226920999291041828367128016324315914208)).2 =
    (decStates 1 596249965427613362825204696703054519429405) := by
  decide +kernel

theorem c2480 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2480).take (2485 - 2480)) (3 + 2480) S2480
    (decStates 1 596249965427613362825204696703054519429405)).2 =
    (decStates 1 596272976179603947186311985184536026213722) := by
  decide +kernel

theorem c2485 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2485).take (2490 - 2485)) (3 + 2485) S2485
    (decStates 1 596272976179603947186311985184536026213722)).2 =
    (decStates 1 596295883740482986042108854710494098461967) := by
  decide +kernel

theorem c2490 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2490).take (2495 - 2490)) (3 + 2490) S2490
    (decStates 1 596295883740482986042108854710494098461967)).2 =
    (decStates 1 596318718101887241286390534865638743266672) := by
  decide +kernel

theorem c2495 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 2495).take (2498 - 2495)) (3 + 2495) S2495
    (decStates 1 596318718101887241286390534865638743266672)).2 =
    (decStates 1 596332410016268538399852073636952093206110) := by
  decide +kernel

/-- The run from stage `2003` equals the run from stage `2501`. -/
theorem seg : dpRun .rank4 3 tabRank4 qsAll schedNs (qsAll.drop 2000) (3 + 2000) S2000
    (decStates 1 593749932662148034976052485497598015796060) =
    dpRun .rank4 3 tabRank4 qsAll schedNs (qsAll.drop 2498) (3 + 2498) (storeGo schedNs ((qsAll.drop 2495).take (2498 - 2495)) (3 + 2495) S2495)
    (decStates 1 596332410016268538399852073636952093206110) := by
  rw [run_chain _ _ _ 2000 2005 (by norm_num) (by norm_num) _ _ _ _ sS2000 c2000]
  rw [run_chain _ _ _ 2005 2010 (by norm_num) (by norm_num) _ _ _ _ sS2005 c2005]
  rw [run_chain _ _ _ 2010 2015 (by norm_num) (by norm_num) _ _ _ _ sS2010 c2010]
  rw [run_chain _ _ _ 2015 2020 (by norm_num) (by norm_num) _ _ _ _ sS2015 c2015]
  rw [run_chain _ _ _ 2020 2025 (by norm_num) (by norm_num) _ _ _ _ sS2020 c2020]
  rw [run_chain _ _ _ 2025 2030 (by norm_num) (by norm_num) _ _ _ _ sS2025 c2025]
  rw [run_chain _ _ _ 2030 2035 (by norm_num) (by norm_num) _ _ _ _ sS2030 c2030]
  rw [run_chain _ _ _ 2035 2040 (by norm_num) (by norm_num) _ _ _ _ sS2035 c2035]
  rw [run_chain _ _ _ 2040 2045 (by norm_num) (by norm_num) _ _ _ _ sS2040 c2040]
  rw [run_chain _ _ _ 2045 2050 (by norm_num) (by norm_num) _ _ _ _ sS2045 c2045]
  rw [run_chain _ _ _ 2050 2055 (by norm_num) (by norm_num) _ _ _ _ sS2050 c2050]
  rw [run_chain _ _ _ 2055 2060 (by norm_num) (by norm_num) _ _ _ _ sS2055 c2055]
  rw [run_chain _ _ _ 2060 2065 (by norm_num) (by norm_num) _ _ _ _ sS2060 c2060]
  rw [run_chain _ _ _ 2065 2070 (by norm_num) (by norm_num) _ _ _ _ sS2065 c2065]
  rw [run_chain _ _ _ 2070 2075 (by norm_num) (by norm_num) _ _ _ _ sS2070 c2070]
  rw [run_chain _ _ _ 2075 2080 (by norm_num) (by norm_num) _ _ _ _ sS2075 c2075]
  rw [run_chain _ _ _ 2080 2085 (by norm_num) (by norm_num) _ _ _ _ sS2080 c2080]
  rw [run_chain _ _ _ 2085 2090 (by norm_num) (by norm_num) _ _ _ _ sS2085 c2085]
  rw [run_chain _ _ _ 2090 2095 (by norm_num) (by norm_num) _ _ _ _ sS2090 c2090]
  rw [run_chain _ _ _ 2095 2100 (by norm_num) (by norm_num) _ _ _ _ sS2095 c2095]
  rw [run_chain _ _ _ 2100 2105 (by norm_num) (by norm_num) _ _ _ _ sS2100 c2100]
  rw [run_chain _ _ _ 2105 2110 (by norm_num) (by norm_num) _ _ _ _ sS2105 c2105]
  rw [run_chain _ _ _ 2110 2115 (by norm_num) (by norm_num) _ _ _ _ sS2110 c2110]
  rw [run_chain _ _ _ 2115 2120 (by norm_num) (by norm_num) _ _ _ _ sS2115 c2115]
  rw [run_chain _ _ _ 2120 2125 (by norm_num) (by norm_num) _ _ _ _ sS2120 c2120]
  rw [run_chain _ _ _ 2125 2130 (by norm_num) (by norm_num) _ _ _ _ sS2125 c2125]
  rw [run_chain _ _ _ 2130 2135 (by norm_num) (by norm_num) _ _ _ _ sS2130 c2130]
  rw [run_chain _ _ _ 2135 2140 (by norm_num) (by norm_num) _ _ _ _ sS2135 c2135]
  rw [run_chain _ _ _ 2140 2145 (by norm_num) (by norm_num) _ _ _ _ sS2140 c2140]
  rw [run_chain _ _ _ 2145 2150 (by norm_num) (by norm_num) _ _ _ _ sS2145 c2145]
  rw [run_chain _ _ _ 2150 2155 (by norm_num) (by norm_num) _ _ _ _ sS2150 c2150]
  rw [run_chain _ _ _ 2155 2160 (by norm_num) (by norm_num) _ _ _ _ sS2155 c2155]
  rw [run_chain _ _ _ 2160 2165 (by norm_num) (by norm_num) _ _ _ _ sS2160 c2160]
  rw [run_chain _ _ _ 2165 2170 (by norm_num) (by norm_num) _ _ _ _ sS2165 c2165]
  rw [run_chain _ _ _ 2170 2175 (by norm_num) (by norm_num) _ _ _ _ sS2170 c2170]
  rw [run_chain _ _ _ 2175 2180 (by norm_num) (by norm_num) _ _ _ _ sS2175 c2175]
  rw [run_chain _ _ _ 2180 2185 (by norm_num) (by norm_num) _ _ _ _ sS2180 c2180]
  rw [run_chain _ _ _ 2185 2190 (by norm_num) (by norm_num) _ _ _ _ sS2185 c2185]
  rw [run_chain _ _ _ 2190 2195 (by norm_num) (by norm_num) _ _ _ _ sS2190 c2190]
  rw [run_chain _ _ _ 2195 2200 (by norm_num) (by norm_num) _ _ _ _ sS2195 c2195]
  rw [run_chain _ _ _ 2200 2205 (by norm_num) (by norm_num) _ _ _ _ sS2200 c2200]
  rw [run_chain _ _ _ 2205 2210 (by norm_num) (by norm_num) _ _ _ _ sS2205 c2205]
  rw [run_chain _ _ _ 2210 2215 (by norm_num) (by norm_num) _ _ _ _ sS2210 c2210]
  rw [run_chain _ _ _ 2215 2220 (by norm_num) (by norm_num) _ _ _ _ sS2215 c2215]
  rw [run_chain _ _ _ 2220 2225 (by norm_num) (by norm_num) _ _ _ _ sS2220 c2220]
  rw [run_chain _ _ _ 2225 2230 (by norm_num) (by norm_num) _ _ _ _ sS2225 c2225]
  rw [run_chain _ _ _ 2230 2235 (by norm_num) (by norm_num) _ _ _ _ sS2230 c2230]
  rw [run_chain _ _ _ 2235 2240 (by norm_num) (by norm_num) _ _ _ _ sS2235 c2235]
  rw [run_chain _ _ _ 2240 2245 (by norm_num) (by norm_num) _ _ _ _ sS2240 c2240]
  rw [run_chain _ _ _ 2245 2250 (by norm_num) (by norm_num) _ _ _ _ sS2245 c2245]
  rw [run_chain _ _ _ 2250 2255 (by norm_num) (by norm_num) _ _ _ _ sS2250 c2250]
  rw [run_chain _ _ _ 2255 2260 (by norm_num) (by norm_num) _ _ _ _ sS2255 c2255]
  rw [run_chain _ _ _ 2260 2265 (by norm_num) (by norm_num) _ _ _ _ sS2260 c2260]
  rw [run_chain _ _ _ 2265 2270 (by norm_num) (by norm_num) _ _ _ _ sS2265 c2265]
  rw [run_chain _ _ _ 2270 2275 (by norm_num) (by norm_num) _ _ _ _ sS2270 c2270]
  rw [run_chain _ _ _ 2275 2280 (by norm_num) (by norm_num) _ _ _ _ sS2275 c2275]
  rw [run_chain _ _ _ 2280 2285 (by norm_num) (by norm_num) _ _ _ _ sS2280 c2280]
  rw [run_chain _ _ _ 2285 2290 (by norm_num) (by norm_num) _ _ _ _ sS2285 c2285]
  rw [run_chain _ _ _ 2290 2295 (by norm_num) (by norm_num) _ _ _ _ sS2290 c2290]
  rw [run_chain _ _ _ 2295 2300 (by norm_num) (by norm_num) _ _ _ _ sS2295 c2295]
  rw [run_chain _ _ _ 2300 2305 (by norm_num) (by norm_num) _ _ _ _ sS2300 c2300]
  rw [run_chain _ _ _ 2305 2310 (by norm_num) (by norm_num) _ _ _ _ sS2305 c2305]
  rw [run_chain _ _ _ 2310 2315 (by norm_num) (by norm_num) _ _ _ _ sS2310 c2310]
  rw [run_chain _ _ _ 2315 2320 (by norm_num) (by norm_num) _ _ _ _ sS2315 c2315]
  rw [run_chain _ _ _ 2320 2325 (by norm_num) (by norm_num) _ _ _ _ sS2320 c2320]
  rw [run_chain _ _ _ 2325 2330 (by norm_num) (by norm_num) _ _ _ _ sS2325 c2325]
  rw [run_chain _ _ _ 2330 2335 (by norm_num) (by norm_num) _ _ _ _ sS2330 c2330]
  rw [run_chain _ _ _ 2335 2340 (by norm_num) (by norm_num) _ _ _ _ sS2335 c2335]
  rw [run_chain _ _ _ 2340 2345 (by norm_num) (by norm_num) _ _ _ _ sS2340 c2340]
  rw [run_chain _ _ _ 2345 2350 (by norm_num) (by norm_num) _ _ _ _ sS2345 c2345]
  rw [run_chain _ _ _ 2350 2355 (by norm_num) (by norm_num) _ _ _ _ sS2350 c2350]
  rw [run_chain _ _ _ 2355 2360 (by norm_num) (by norm_num) _ _ _ _ sS2355 c2355]
  rw [run_chain _ _ _ 2360 2365 (by norm_num) (by norm_num) _ _ _ _ sS2360 c2360]
  rw [run_chain _ _ _ 2365 2370 (by norm_num) (by norm_num) _ _ _ _ sS2365 c2365]
  rw [run_chain _ _ _ 2370 2375 (by norm_num) (by norm_num) _ _ _ _ sS2370 c2370]
  rw [run_chain _ _ _ 2375 2380 (by norm_num) (by norm_num) _ _ _ _ sS2375 c2375]
  rw [run_chain _ _ _ 2380 2385 (by norm_num) (by norm_num) _ _ _ _ sS2380 c2380]
  rw [run_chain _ _ _ 2385 2390 (by norm_num) (by norm_num) _ _ _ _ sS2385 c2385]
  rw [run_chain _ _ _ 2390 2395 (by norm_num) (by norm_num) _ _ _ _ sS2390 c2390]
  rw [run_chain _ _ _ 2395 2400 (by norm_num) (by norm_num) _ _ _ _ sS2395 c2395]
  rw [run_chain _ _ _ 2400 2405 (by norm_num) (by norm_num) _ _ _ _ sS2400 c2400]
  rw [run_chain _ _ _ 2405 2410 (by norm_num) (by norm_num) _ _ _ _ sS2405 c2405]
  rw [run_chain _ _ _ 2410 2415 (by norm_num) (by norm_num) _ _ _ _ sS2410 c2410]
  rw [run_chain _ _ _ 2415 2420 (by norm_num) (by norm_num) _ _ _ _ sS2415 c2415]
  rw [run_chain _ _ _ 2420 2425 (by norm_num) (by norm_num) _ _ _ _ sS2420 c2420]
  rw [run_chain _ _ _ 2425 2430 (by norm_num) (by norm_num) _ _ _ _ sS2425 c2425]
  rw [run_chain _ _ _ 2430 2435 (by norm_num) (by norm_num) _ _ _ _ sS2430 c2430]
  rw [run_chain _ _ _ 2435 2440 (by norm_num) (by norm_num) _ _ _ _ sS2435 c2435]
  rw [run_chain _ _ _ 2440 2445 (by norm_num) (by norm_num) _ _ _ _ sS2440 c2440]
  rw [run_chain _ _ _ 2445 2450 (by norm_num) (by norm_num) _ _ _ _ sS2445 c2445]
  rw [run_chain _ _ _ 2450 2455 (by norm_num) (by norm_num) _ _ _ _ sS2450 c2450]
  rw [run_chain _ _ _ 2455 2460 (by norm_num) (by norm_num) _ _ _ _ sS2455 c2455]
  rw [run_chain _ _ _ 2460 2465 (by norm_num) (by norm_num) _ _ _ _ sS2460 c2460]
  rw [run_chain _ _ _ 2465 2470 (by norm_num) (by norm_num) _ _ _ _ sS2465 c2465]
  rw [run_chain _ _ _ 2470 2475 (by norm_num) (by norm_num) _ _ _ _ sS2470 c2470]
  rw [run_chain _ _ _ 2475 2480 (by norm_num) (by norm_num) _ _ _ _ sS2475 c2475]
  rw [run_chain _ _ _ 2480 2485 (by norm_num) (by norm_num) _ _ _ _ sS2480 c2480]
  rw [run_chain _ _ _ 2485 2490 (by norm_num) (by norm_num) _ _ _ _ sS2485 c2485]
  rw [run_chain _ _ _ 2490 2495 (by norm_num) (by norm_num) _ _ _ _ sS2490 c2490]
  rw [run_chain _ _ _ 2495 2498 (by norm_num) (by norm_num) _ _ _ _ rfl c2495]

end Rank44

end Run

end ListProg

end NDCS
