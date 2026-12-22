/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: kernel run of the list program, label `rank4`, stages `1503 … 2002`

Part of the full kernel run (`N = 2500`) of the dynamic program `dpRun .rank4 3` of
`NDCS/ListProg.lean` (schedule `ns`, `W = 10^42`, `L = 45`; data conventions in
`NDCS/ListRunDefs.lean`). Each `c<a>` checks by `decide +kernel` that the states after the stages
`3 + a, …, 3 + b - 1` (`b = a + 5`, or `2498` at the end) are the given ones, starting from the store
`Stores.S<a>` and the given states; the states were printed by `#eval` and carry no trust.
`seg` chains them (with the store equations `Stores.sS<a>`): the run from stage `1503` equals
the run from stage `2003`. It is used in `NDCS/ListRunValue<label>.lean` to evaluate `dpValue`.
-/
import NDCS.ListRunStore4

namespace NDCS

namespace ListProg

namespace Run

namespace Rank43

open GridCert Stores Eval

theorem c1500 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1500).take (1505 - 1500)) (3 + 1500) S1500
    (decStates 1 589741862613716556434239514775553645718101)).2 =
    (decStates 1 589799118348966434216458169735307621045473) := by
  decide +kernel

theorem c1505 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1505).take (1510 - 1505)) (3 + 1505) S1505
    (decStates 1 589799118348966434216458169735307621045473)).2 =
    (decStates 1 589856096685705331234156490963308152007993) := by
  decide +kernel

theorem c1510 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1510).take (1515 - 1510)) (3 + 1510) S1510
    (decStates 1 589856096685705331234156490963308152007993)).2 =
    (decStates 1 589912742505246484972048935076065256837588) := by
  decide +kernel

theorem c1515 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1515).take (1520 - 1515)) (3 + 1515) S1515
    (decStates 1 589912742505246484972048935076065256837588)).2 =
    (decStates 1 589968976183843301366987383251655456783396) := by
  decide +kernel

theorem c1520 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1520).take (1525 - 1520)) (3 + 1520) S1520
    (decStates 1 589968976183843301366987383251655456783396)).2 =
    (decStates 1 590024758586421242800717787287252805831508) := by
  decide +kernel

theorem c1525 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1525).take (1530 - 1525)) (3 + 1525) S1525
    (decStates 1 590024758586421242800717787287252805831508)).2 =
    (decStates 1 590080203202151991942208130289307529819836) := by
  decide +kernel

theorem c1530 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1530).take (1535 - 1530)) (3 + 1530) S1530
    (decStates 1 590080203202151991942208130289307529819836)).2 =
    (decStates 1 590135045867113415753651764248330670070353) := by
  decide +kernel

theorem c1535 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1535).take (1540 - 1535)) (3 + 1535) S1535
    (decStates 1 590135045867113415753651764248330670070353)).2 =
    (decStates 1 590189721571476445465251883120326662574406) := by
  decide +kernel

theorem c1540 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1540).take (1545 - 1540)) (3 + 1540) S1540
    (decStates 1 590189721571476445465251883120326662574406)).2 =
    (decStates 1 590244098082786729216192852958978151652068) := by
  decide +kernel

theorem c1545 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1545).take (1550 - 1545)) (3 + 1545) S1545
    (decStates 1 590244098082786729216192852958978151652068)).2 =
    (decStates 1 590298213977152569458163774323213622286394) := by
  decide +kernel

theorem c1550 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1550).take (1555 - 1550)) (3 + 1550) S1550
    (decStates 1 590298213977152569458163774323213622286394)).2 =
    (decStates 1 590351972187005924907382221723223831877887) := by
  decide +kernel

theorem c1555 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1555).take (1560 - 1555)) (3 + 1555) S1555
    (decStates 1 590351972187005924907382221723223831877887)).2 =
    (decStates 1 590405271241056051648046153920528473469230) := by
  decide +kernel

theorem c1560 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1560).take (1565 - 1560)) (3 + 1560) S1560
    (decStates 1 590405271241056051648046153920528473469230)).2 =
    (decStates 1 590458212577030409305669766473873559569959) := by
  decide +kernel

theorem c1565 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1565).take (1570 - 1565)) (3 + 1565) S1565
    (decStates 1 590458212577030409305669766473873559569959)).2 =
    (decStates 1 590510891906773369017577537075449284029242) := by
  decide +kernel

theorem c1570 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1570).take (1575 - 1570)) (3 + 1570) S1570
    (decStates 1 590510891906773369017577537075449284029242)).2 =
    (decStates 1 590563141735970984830558660909164895052892) := by
  decide +kernel

theorem c1575 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1575).take (1580 - 1575)) (3 + 1575) S1575
    (decStates 1 590563141735970984830558660909164895052892)).2 =
    (decStates 1 590614891560265173511740535590445166620914) := by
  decide +kernel

theorem c1580 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1580).take (1585 - 1580)) (3 + 1580) S1580
    (decStates 1 590614891560265173511740535590445166620914)).2 =
    (decStates 1 590666317040204525046559452092035341150913) := by
  decide +kernel

theorem c1585 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1585).take (1590 - 1585)) (3 + 1585) S1585
    (decStates 1 590666317040204525046559452092035341150913)).2 =
    (decStates 1 590717248434066714039743736531035075655945) := by
  decide +kernel

theorem c1590 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1590).take (1595 - 1590)) (3 + 1590) S1590
    (decStates 1 590717248434066714039743736531035075655945)).2 =
    (decStates 1 590767813147798913277037833517670419270304) := by
  decide +kernel

theorem c1595 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1595).take (1600 - 1595)) (3 + 1595) S1595
    (decStates 1 590767813147798913277037833517670419270304)).2 =
    (decStates 1 590818053295574533995858398189177019393264) := by
  decide +kernel

theorem c1600 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1600).take (1605 - 1600)) (3 + 1600) S1600
    (decStates 1 590818053295574533995858398189177019393264)).2 =
    (decStates 1 590867717941603016189391486227294702157887) := by
  decide +kernel

theorem c1605 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1605).take (1610 - 1605)) (3 + 1605) S1605
    (decStates 1 590867717941603016189391486227294702157887)).2 =
    (decStates 1 590916951692380510647927680493357588400298) := by
  decide +kernel

theorem c1610 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1610).take (1615 - 1610)) (3 + 1610) S1610
    (decStates 1 590916951692380510647927680493357588400298)).2 =
    (decStates 1 590965727610078917854203593386649086170983) := by
  decide +kernel

theorem c1615 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1615).take (1620 - 1615)) (3 + 1615) S1615
    (decStates 1 590965727610078917854203593386649086170983)).2 =
    (decStates 1 591014366965441682000627824338067703533315) := by
  decide +kernel

theorem c1620 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1620).take (1625 - 1620)) (3 + 1620) S1620
    (decStates 1 591014366965441682000627824338067703533315)).2 =
    (decStates 1 591062768401917669345153804547118404895034) := by
  decide +kernel

theorem c1625 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1625).take (1630 - 1625)) (3 + 1625) S1625
    (decStates 1 591062768401917669345153804547118404895034)).2 =
    (decStates 1 591110862779056053114039624817792766998467) := by
  decide +kernel

theorem c1630 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1630).take (1635 - 1630)) (3 + 1630) S1630
    (decStates 1 591110862779056053114039624817792766998467)).2 =
    (decStates 1 591158499677525345263268200866134396783624) := by
  decide +kernel

theorem c1635 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1635).take (1640 - 1635)) (3 + 1635) S1635
    (decStates 1 591158499677525345263268200866134396783624)).2 =
    (decStates 1 591205747581347085149497917771910136948186) := by
  decide +kernel

theorem c1640 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1640).take (1645 - 1640)) (3 + 1640) S1640
    (decStates 1 591205747581347085149497917771910136948186)).2 =
    (decStates 1 591252796556381744879808749591649429778186) := by
  decide +kernel

theorem c1645 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1645).take (1650 - 1645)) (3 + 1645) S1645
    (decStates 1 591252796556381744879808749591649429778186)).2 =
    (decStates 1 591299371248260527661742653136706509424424) := by
  decide +kernel

theorem c1650 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1650).take (1655 - 1650)) (3 + 1650) S1650
    (decStates 1 591299371248260527661742653136706509424424)).2 =
    (decStates 1 591345494378676717941957829069373022650015) := by
  decide +kernel

theorem c1655 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1655).take (1660 - 1655)) (3 + 1655) S1655
    (decStates 1 591345494378676717941957829069373022650015)).2 =
    (decStates 1 591391229247830840369881566098719254717392) := by
  decide +kernel

theorem c1660 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1660).take (1665 - 1660)) (3 + 1660) S1660
    (decStates 1 591391229247830840369881566098719254717392)).2 =
    (decStates 1 591436385235816540932150155563865449808593) := by
  decide +kernel

theorem c1665 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1665).take (1670 - 1665)) (3 + 1665) S1665
    (decStates 1 591436385235816540932150155563865449808593)).2 =
    (decStates 1 591481114160701492582099269514891198103814) := by
  decide +kernel

theorem c1670 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1670).take (1675 - 1670)) (3 + 1670) S1670
    (decStates 1 591481114160701492582099269514891198103814)).2 =
    (decStates 1 591525245173591273687785597151501422203195) := by
  decide +kernel

theorem c1675 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1675).take (1680 - 1675)) (3 + 1675) S1675
    (decStates 1 591525245173591273687785597151501422203195)).2 =
    (decStates 1 591568876239348023324240670276880040460764) := by
  decide +kernel

theorem c1680 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1680).take (1685 - 1680)) (3 + 1680) S1680
    (decStates 1 591568876239348023324240670276880040460764)).2 =
    (decStates 1 591612052167863155646379655908142873524153) := by
  decide +kernel

theorem c1685 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1685).take (1690 - 1685)) (3 + 1685) S1685
    (decStates 1 591612052167863155646379655908142873524153)).2 =
    (decStates 1 591654946713859125713235337395202260507888) := by
  decide +kernel

theorem c1690 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1690).take (1695 - 1690)) (3 + 1690) S1690
    (decStates 1 591654946713859125713235337395202260507888)).2 =
    (decStates 1 591697594396756239169127330491143650519397) := by
  decide +kernel

theorem c1695 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1695).take (1700 - 1695)) (3 + 1695) S1695
    (decStates 1 591697594396756239169127330491143650519397)).2 =
    (decStates 1 591739723040635108252148020111048310824134) := by
  decide +kernel

theorem c1700 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1700).take (1705 - 1700)) (3 + 1700) S1700
    (decStates 1 591739723040635108252148020111048310824134)).2 =
    (decStates 1 591781608328499156183182082547438690366696) := by
  decide +kernel

theorem c1705 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1705).take (1710 - 1705)) (3 + 1705) S1705
    (decStates 1 591781608328499156183182082547438690366696)).2 =
    (decStates 1 591823134466411760402854235446672461700593) := by
  decide +kernel

theorem c1710 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1710).take (1715 - 1710)) (3 + 1710) S1710
    (decStates 1 591823134466411760402854235446672461700593)).2 =
    (decStates 1 591864339471272797574627285324791552608837) := by
  decide +kernel

theorem c1715 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1715).take (1720 - 1715)) (3 + 1715) S1715
    (decStates 1 591864339471272797574627285324791552608837)).2 =
    (decStates 1 591905108593983423780646980474442053277274) := by
  decide +kernel

theorem c1720 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1720).take (1725 - 1720)) (3 + 1720) S1720
    (decStates 1 591905108593983423780646980474442053277274)).2 =
    (decStates 1 591945594811944734291693162322477192218054) := by
  decide +kernel

theorem c1725 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1725).take (1730 - 1725)) (3 + 1725) S1725
    (decStates 1 591945594811944734291693162322477192218054)).2 =
    (decStates 1 591985899646828000377357282811382631785187) := by
  decide +kernel

theorem c1730 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1730).take (1735 - 1730)) (3 + 1730) S1730
    (decStates 1 591985899646828000377357282811382631785187)).2 =
    (decStates 1 592025891444870901467961076883217903923177) := by
  decide +kernel

theorem c1735 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1735).take (1740 - 1735)) (3 + 1735) S1735
    (decStates 1 592025891444870901467961076883217903923177)).2 =
    (decStates 1 592065553059976085662203724371134759479567) := by
  decide +kernel

theorem c1740 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1740).take (1745 - 1740)) (3 + 1740) S1740
    (decStates 1 592065553059976085662203724371134759479567)).2 =
    (decStates 1 592104892852704385511443568553106503575279) := by
  decide +kernel

theorem c1745 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1745).take (1750 - 1745)) (3 + 1745) S1745
    (decStates 1 592104892852704385511443568553106503575279)).2 =
    (decStates 1 592143847746923429883723494249789903757540) := by
  decide +kernel

theorem c1750 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1750).take (1755 - 1750)) (3 + 1750) S1750
    (decStates 1 592143847746923429883723494249789903757540)).2 =
    (decStates 1 592182326447569763525756554568352679374675) := by
  decide +kernel

theorem c1755 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1755).take (1760 - 1755)) (3 + 1755) S1755
    (decStates 1 592182326447569763525756554568352679374675)).2 =
    (decStates 1 592220238171688744921908109459329105052121) := by
  decide +kernel

theorem c1760 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1760).take (1765 - 1760)) (3 + 1760) S1760
    (decStates 1 592220238171688744921908109459329105052121)).2 =
    (decStates 1 592257853298274494831773109891908256238551) := by
  decide +kernel

theorem c1765 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1765).take (1770 - 1765)) (3 + 1765) S1765
    (decStates 1 592257853298274494831773109891908256238551)).2 =
    (decStates 1 592295163309865283192207280691242981484159) := by
  decide +kernel

theorem c1770 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1770).take (1775 - 1770)) (3 + 1770) S1770
    (decStates 1 592295163309865283192207280691242981484159)).2 =
    (decStates 1 592332052909996797058910229077939997418120) := by
  decide +kernel

theorem c1775 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1775).take (1780 - 1775)) (3 + 1775) S1775
    (decStates 1 592332052909996797058910229077939997418120)).2 =
    (decStates 1 592368567562206226070275687174977968528200) := by
  decide +kernel

theorem c1780 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1780).take (1785 - 1780)) (3 + 1780) S1780
    (decStates 1 592368567562206226070275687174977968528200)).2 =
    (decStates 1 592404879014522918065325351874193745281396) := by
  decide +kernel

theorem c1785 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1785).take (1790 - 1785)) (3 + 1785) S1785
    (decStates 1 592404879014522918065325351874193745281396)).2 =
    (decStates 1 592440950065059632147608659797623621880846) := by
  decide +kernel

theorem c1790 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1790).take (1795 - 1790)) (3 + 1790) S1790
    (decStates 1 592440950065059632147608659797623621880846)).2 =
    (decStates 1 592476690688690839120647808949874222388182) := by
  decide +kernel

theorem c1795 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1795).take (1800 - 1795)) (3 + 1795) S1795
    (decStates 1 592476690688690839120647808949874222388182)).2 =
    (decStates 1 592512149613961458316389675047943713778374) := by
  decide +kernel

theorem c1800 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1800).take (1805 - 1800)) (3 + 1800) S1800
    (decStates 1 592512149613961458316389675047943713778374)).2 =
    (decStates 1 592547225160601716329087681266149772187781) := by
  decide +kernel

theorem c1805 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1805).take (1810 - 1805)) (3 + 1805) S1805
    (decStates 1 592547225160601716329087681266149772187781)).2 =
    (decStates 1 592581929810951300809599300899589281492182) := by
  decide +kernel

theorem c1810 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1810).take (1815 - 1810)) (3 + 1810) S1810
    (decStates 1 592581929810951300809599300899589281492182)).2 =
    (decStates 1 592616142973146575035746633593749071357694) := by
  decide +kernel

theorem c1815 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1815).take (1820 - 1815)) (3 + 1815) S1815
    (decStates 1 592616142973146575035746633593749071357694)).2 =
    (decStates 1 592649989787253198554451132799056295729892) := by
  decide +kernel

theorem c1820 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1820).take (1825 - 1820)) (3 + 1820) S1820
    (decStates 1 592649989787253198554451132799056295729892)).2 =
    (decStates 1 592683542155352373359267783681594668036080) := by
  decide +kernel

theorem c1825 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1825).take (1830 - 1825)) (3 + 1825) S1825
    (decStates 1 592683542155352373359267783681594668036080)).2 =
    (decStates 1 592716832014331604919171095524825956617606) := by
  decide +kernel

theorem c1830 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1830).take (1835 - 1830)) (3 + 1830) S1830
    (decStates 1 592716832014331604919171095524825956617606)).2 =
    (decStates 1 592749707590320541873934032630632755508236) := by
  decide +kernel

theorem c1835 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1835).take (1840 - 1835)) (3 + 1835) S1835
    (decStates 1 592749707590320541873934032630632755508236)).2 =
    (decStates 1 592782312106416612019772825584443364659306) := by
  decide +kernel

theorem c1840 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1840).take (1845 - 1840)) (3 + 1840) S1840
    (decStates 1 592782312106416612019772825584443364659306)).2 =
    (decStates 1 592814684802480649539460328251100409674344) := by
  decide +kernel

theorem c1845 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1845).take (1850 - 1845)) (3 + 1845) S1845
    (decStates 1 592814684802480649539460328251100409674344)).2 =
    (decStates 1 592846482205205456862395182198073162749766) := by
  decide +kernel

theorem c1850 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1850).take (1855 - 1850)) (3 + 1850) S1850
    (decStates 1 592846482205205456862395182198073162749766)).2 =
    (decStates 1 592878047265812748179516828432686766787794) := by
  decide +kernel

theorem c1855 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1855).take (1860 - 1855)) (3 + 1855) S1855
    (decStates 1 592878047265812748179516828432686766787794)).2 =
    (decStates 1 592909198087326074682865122849847109422961) := by
  decide +kernel

theorem c1860 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1860).take (1865 - 1860)) (3 + 1860) S1860
    (decStates 1 592909198087326074682865122849847109422961)).2 =
    (decStates 1 592940114264601595516354235517689988868073) := by
  decide +kernel

theorem c1865 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1865).take (1870 - 1865)) (3 + 1865) S1865
    (decStates 1 592940114264601595516354235517689988868073)).2 =
    (decStates 1 592970998772756210825464650794359069140283) := by
  decide +kernel

theorem c1870 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1870).take (1875 - 1870)) (3 + 1870) S1870
    (decStates 1 592970998772756210825464650794359069140283)).2 =
    (decStates 1 593001871071354928362373248920146487751633) := by
  decide +kernel

theorem c1875 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1875).take (1880 - 1875)) (3 + 1875) S1875
    (decStates 1 593001871071354928362373248920146487751633)).2 =
    (decStates 1 593032640319064598762975947337758686648776) := by
  decide +kernel

theorem c1880 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1880).take (1885 - 1880)) (3 + 1880) S1880
    (decStates 1 593032640319064598762975947337758686648776)).2 =
    (decStates 1 593063342676523236600477938078305474173962) := by
  decide +kernel

theorem c1885 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1885).take (1890 - 1885)) (3 + 1885) S1885
    (decStates 1 593063342676523236600477938078305474173962)).2 =
    (decStates 1 593093980773560506897905512516223767874813) := by
  decide +kernel

theorem c1890 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1890).take (1895 - 1890)) (3 + 1890) S1890
    (decStates 1 593093980773560506897905512516223767874813)).2 =
    (decStates 1 593124485393682216077891220513507400292226) := by
  decide +kernel

theorem c1895 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1895).take (1900 - 1895)) (3 + 1895) S1895
    (decStates 1 593124485393682216077891220513507400292226)).2 =
    (decStates 1 593154932167473485305763096911175997527762) := by
  decide +kernel

theorem c1900 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1900).take (1905 - 1900)) (3 + 1900) S1900
    (decStates 1 593154932167473485305763096911175997527762)).2 =
    (decStates 1 593185322205615079747020828065615309564663) := by
  decide +kernel

theorem c1905 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1905).take (1910 - 1905)) (3 + 1905) S1905
    (decStates 1 593185322205615079747020828065615309564663)).2 =
    (decStates 1 593215672001350117711584918081844248112167) := by
  decide +kernel

theorem c1910 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1910).take (1915 - 1910)) (3 + 1910) S1910
    (decStates 1 593215672001350117711584918081844248112167)).2 =
    (decStates 1 593245914421370727699141941582501668312135) := by
  decide +kernel

theorem c1915 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1915).take (1920 - 1915)) (3 + 1915) S1915
    (decStates 1 593245914421370727699141941582501668312135)).2 =
    (decStates 1 593276086187061273513727516751434833198666) := by
  decide +kernel

theorem c1920 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1920).take (1925 - 1920)) (3 + 1920) S1920
    (decStates 1 593276086187061273513727516751434833198666)).2 =
    (decStates 1 593306192242074531486040799986790706990299) := by
  decide +kernel

theorem c1925 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1925).take (1930 - 1925)) (3 + 1925) S1925
    (decStates 1 593306192242074531486040799986790706990299)).2 =
    (decStates 1 593336267677561038976609841829649090443874) := by
  decide +kernel

theorem c1930 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1930).take (1935 - 1930)) (3 + 1930) S1930
    (decStates 1 593336267677561038976609841829649090443874)).2 =
    (decStates 1 593366271136957059788423818698308337389917) := by
  decide +kernel

theorem c1935 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1935).take (1940 - 1935)) (3 + 1935) S1935
    (decStates 1 593366271136957059788423818698308337389917)).2 =
    (decStates 1 593396157870563783173983067417428894184155) := by
  decide +kernel

theorem c1940 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1940).take (1945 - 1940)) (3 + 1940) S1940
    (decStates 1 593396157870563783173983067417428894184155)).2 =
    (decStates 1 593425952847067643053106974779825341009333) := by
  decide +kernel

theorem c1945 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1945).take (1950 - 1945)) (3 + 1945) S1945
    (decStates 1 593425952847067643053106974779825341009333)).2 =
    (decStates 1 593455693176321076525504881682099735376124) := by
  decide +kernel

theorem c1950 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1950).take (1955 - 1950)) (3 + 1950) S1950
    (decStates 1 593455693176321076525504881682099735376124)).2 =
    (decStates 1 593485392394230896441258549920086760649451) := by
  decide +kernel

theorem c1955 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1955).take (1960 - 1955)) (3 + 1955) S1955
    (decStates 1 593485392394230896441258549920086760649451)).2 =
    (decStates 1 593515033161561660567493525320508983638442) := by
  decide +kernel

theorem c1960 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1960).take (1965 - 1960)) (3 + 1960) S1960
    (decStates 1 593515033161561660567493525320508983638442)).2 =
    (decStates 1 593544649744035989305574384433335720755753) := by
  decide +kernel

theorem c1965 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1965).take (1970 - 1965)) (3 + 1965) S1965
    (decStates 1 593544649744035989305574384433335720755753)).2 =
    (decStates 1 593574200459852948740137793069507401873969) := by
  decide +kernel

theorem c1970 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1970).take (1975 - 1970)) (3 + 1970) S1970
    (decStates 1 593574200459852948740137793069507401873969)).2 =
    (decStates 1 593603671837783378856080884350981604224306) := by
  decide +kernel

theorem c1975 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1975).take (1980 - 1975)) (3 + 1975) S1975
    (decStates 1 593603671837783378856080884350981604224306)).2 =
    (decStates 1 593633066307324120582890567993642294908082) := by
  decide +kernel

theorem c1980 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1980).take (1985 - 1980)) (3 + 1980) S1980
    (decStates 1 593633066307324120582890567993642294908082)).2 =
    (decStates 1 593662393729085530657764108494863375697576) := by
  decide +kernel

theorem c1985 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1985).take (1990 - 1985)) (3 + 1985) S1985
    (decStates 1 593662393729085530657764108494863375697576)).2 =
    (decStates 1 593691608063734675804007415544482381574243) := by
  decide +kernel

theorem c1990 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1990).take (1995 - 1990)) (3 + 1990) S1990
    (decStates 1 593691608063734675804007415544482381574243)).2 =
    (decStates 1 593720785352755373693697126975145547438987) := by
  decide +kernel

theorem c1995 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 1995).take (2000 - 1995)) (3 + 1995) S1995
    (decStates 1 593720785352755373693697126975145547438987)).2 =
    (decStates 1 593749932662148034976052485497598015796060) := by
  decide +kernel

/-- The run from stage `1503` equals the run from stage `2003`. -/
theorem seg : dpRun .rank4 3 tabRank4 qsAll schedNs (qsAll.drop 1500) (3 + 1500) S1500
    (decStates 1 589741862613716556434239514775553645718101) =
    dpRun .rank4 3 tabRank4 qsAll schedNs (qsAll.drop 2000) (3 + 2000) S2000
    (decStates 1 593749932662148034976052485497598015796060) := by
  rw [run_chain _ _ _ 1500 1505 (by norm_num) (by norm_num) _ _ _ _ sS1500 c1500]
  rw [run_chain _ _ _ 1505 1510 (by norm_num) (by norm_num) _ _ _ _ sS1505 c1505]
  rw [run_chain _ _ _ 1510 1515 (by norm_num) (by norm_num) _ _ _ _ sS1510 c1510]
  rw [run_chain _ _ _ 1515 1520 (by norm_num) (by norm_num) _ _ _ _ sS1515 c1515]
  rw [run_chain _ _ _ 1520 1525 (by norm_num) (by norm_num) _ _ _ _ sS1520 c1520]
  rw [run_chain _ _ _ 1525 1530 (by norm_num) (by norm_num) _ _ _ _ sS1525 c1525]
  rw [run_chain _ _ _ 1530 1535 (by norm_num) (by norm_num) _ _ _ _ sS1530 c1530]
  rw [run_chain _ _ _ 1535 1540 (by norm_num) (by norm_num) _ _ _ _ sS1535 c1535]
  rw [run_chain _ _ _ 1540 1545 (by norm_num) (by norm_num) _ _ _ _ sS1540 c1540]
  rw [run_chain _ _ _ 1545 1550 (by norm_num) (by norm_num) _ _ _ _ sS1545 c1545]
  rw [run_chain _ _ _ 1550 1555 (by norm_num) (by norm_num) _ _ _ _ sS1550 c1550]
  rw [run_chain _ _ _ 1555 1560 (by norm_num) (by norm_num) _ _ _ _ sS1555 c1555]
  rw [run_chain _ _ _ 1560 1565 (by norm_num) (by norm_num) _ _ _ _ sS1560 c1560]
  rw [run_chain _ _ _ 1565 1570 (by norm_num) (by norm_num) _ _ _ _ sS1565 c1565]
  rw [run_chain _ _ _ 1570 1575 (by norm_num) (by norm_num) _ _ _ _ sS1570 c1570]
  rw [run_chain _ _ _ 1575 1580 (by norm_num) (by norm_num) _ _ _ _ sS1575 c1575]
  rw [run_chain _ _ _ 1580 1585 (by norm_num) (by norm_num) _ _ _ _ sS1580 c1580]
  rw [run_chain _ _ _ 1585 1590 (by norm_num) (by norm_num) _ _ _ _ sS1585 c1585]
  rw [run_chain _ _ _ 1590 1595 (by norm_num) (by norm_num) _ _ _ _ sS1590 c1590]
  rw [run_chain _ _ _ 1595 1600 (by norm_num) (by norm_num) _ _ _ _ sS1595 c1595]
  rw [run_chain _ _ _ 1600 1605 (by norm_num) (by norm_num) _ _ _ _ sS1600 c1600]
  rw [run_chain _ _ _ 1605 1610 (by norm_num) (by norm_num) _ _ _ _ sS1605 c1605]
  rw [run_chain _ _ _ 1610 1615 (by norm_num) (by norm_num) _ _ _ _ sS1610 c1610]
  rw [run_chain _ _ _ 1615 1620 (by norm_num) (by norm_num) _ _ _ _ sS1615 c1615]
  rw [run_chain _ _ _ 1620 1625 (by norm_num) (by norm_num) _ _ _ _ sS1620 c1620]
  rw [run_chain _ _ _ 1625 1630 (by norm_num) (by norm_num) _ _ _ _ sS1625 c1625]
  rw [run_chain _ _ _ 1630 1635 (by norm_num) (by norm_num) _ _ _ _ sS1630 c1630]
  rw [run_chain _ _ _ 1635 1640 (by norm_num) (by norm_num) _ _ _ _ sS1635 c1635]
  rw [run_chain _ _ _ 1640 1645 (by norm_num) (by norm_num) _ _ _ _ sS1640 c1640]
  rw [run_chain _ _ _ 1645 1650 (by norm_num) (by norm_num) _ _ _ _ sS1645 c1645]
  rw [run_chain _ _ _ 1650 1655 (by norm_num) (by norm_num) _ _ _ _ sS1650 c1650]
  rw [run_chain _ _ _ 1655 1660 (by norm_num) (by norm_num) _ _ _ _ sS1655 c1655]
  rw [run_chain _ _ _ 1660 1665 (by norm_num) (by norm_num) _ _ _ _ sS1660 c1660]
  rw [run_chain _ _ _ 1665 1670 (by norm_num) (by norm_num) _ _ _ _ sS1665 c1665]
  rw [run_chain _ _ _ 1670 1675 (by norm_num) (by norm_num) _ _ _ _ sS1670 c1670]
  rw [run_chain _ _ _ 1675 1680 (by norm_num) (by norm_num) _ _ _ _ sS1675 c1675]
  rw [run_chain _ _ _ 1680 1685 (by norm_num) (by norm_num) _ _ _ _ sS1680 c1680]
  rw [run_chain _ _ _ 1685 1690 (by norm_num) (by norm_num) _ _ _ _ sS1685 c1685]
  rw [run_chain _ _ _ 1690 1695 (by norm_num) (by norm_num) _ _ _ _ sS1690 c1690]
  rw [run_chain _ _ _ 1695 1700 (by norm_num) (by norm_num) _ _ _ _ sS1695 c1695]
  rw [run_chain _ _ _ 1700 1705 (by norm_num) (by norm_num) _ _ _ _ sS1700 c1700]
  rw [run_chain _ _ _ 1705 1710 (by norm_num) (by norm_num) _ _ _ _ sS1705 c1705]
  rw [run_chain _ _ _ 1710 1715 (by norm_num) (by norm_num) _ _ _ _ sS1710 c1710]
  rw [run_chain _ _ _ 1715 1720 (by norm_num) (by norm_num) _ _ _ _ sS1715 c1715]
  rw [run_chain _ _ _ 1720 1725 (by norm_num) (by norm_num) _ _ _ _ sS1720 c1720]
  rw [run_chain _ _ _ 1725 1730 (by norm_num) (by norm_num) _ _ _ _ sS1725 c1725]
  rw [run_chain _ _ _ 1730 1735 (by norm_num) (by norm_num) _ _ _ _ sS1730 c1730]
  rw [run_chain _ _ _ 1735 1740 (by norm_num) (by norm_num) _ _ _ _ sS1735 c1735]
  rw [run_chain _ _ _ 1740 1745 (by norm_num) (by norm_num) _ _ _ _ sS1740 c1740]
  rw [run_chain _ _ _ 1745 1750 (by norm_num) (by norm_num) _ _ _ _ sS1745 c1745]
  rw [run_chain _ _ _ 1750 1755 (by norm_num) (by norm_num) _ _ _ _ sS1750 c1750]
  rw [run_chain _ _ _ 1755 1760 (by norm_num) (by norm_num) _ _ _ _ sS1755 c1755]
  rw [run_chain _ _ _ 1760 1765 (by norm_num) (by norm_num) _ _ _ _ sS1760 c1760]
  rw [run_chain _ _ _ 1765 1770 (by norm_num) (by norm_num) _ _ _ _ sS1765 c1765]
  rw [run_chain _ _ _ 1770 1775 (by norm_num) (by norm_num) _ _ _ _ sS1770 c1770]
  rw [run_chain _ _ _ 1775 1780 (by norm_num) (by norm_num) _ _ _ _ sS1775 c1775]
  rw [run_chain _ _ _ 1780 1785 (by norm_num) (by norm_num) _ _ _ _ sS1780 c1780]
  rw [run_chain _ _ _ 1785 1790 (by norm_num) (by norm_num) _ _ _ _ sS1785 c1785]
  rw [run_chain _ _ _ 1790 1795 (by norm_num) (by norm_num) _ _ _ _ sS1790 c1790]
  rw [run_chain _ _ _ 1795 1800 (by norm_num) (by norm_num) _ _ _ _ sS1795 c1795]
  rw [run_chain _ _ _ 1800 1805 (by norm_num) (by norm_num) _ _ _ _ sS1800 c1800]
  rw [run_chain _ _ _ 1805 1810 (by norm_num) (by norm_num) _ _ _ _ sS1805 c1805]
  rw [run_chain _ _ _ 1810 1815 (by norm_num) (by norm_num) _ _ _ _ sS1810 c1810]
  rw [run_chain _ _ _ 1815 1820 (by norm_num) (by norm_num) _ _ _ _ sS1815 c1815]
  rw [run_chain _ _ _ 1820 1825 (by norm_num) (by norm_num) _ _ _ _ sS1820 c1820]
  rw [run_chain _ _ _ 1825 1830 (by norm_num) (by norm_num) _ _ _ _ sS1825 c1825]
  rw [run_chain _ _ _ 1830 1835 (by norm_num) (by norm_num) _ _ _ _ sS1830 c1830]
  rw [run_chain _ _ _ 1835 1840 (by norm_num) (by norm_num) _ _ _ _ sS1835 c1835]
  rw [run_chain _ _ _ 1840 1845 (by norm_num) (by norm_num) _ _ _ _ sS1840 c1840]
  rw [run_chain _ _ _ 1845 1850 (by norm_num) (by norm_num) _ _ _ _ sS1845 c1845]
  rw [run_chain _ _ _ 1850 1855 (by norm_num) (by norm_num) _ _ _ _ sS1850 c1850]
  rw [run_chain _ _ _ 1855 1860 (by norm_num) (by norm_num) _ _ _ _ sS1855 c1855]
  rw [run_chain _ _ _ 1860 1865 (by norm_num) (by norm_num) _ _ _ _ sS1860 c1860]
  rw [run_chain _ _ _ 1865 1870 (by norm_num) (by norm_num) _ _ _ _ sS1865 c1865]
  rw [run_chain _ _ _ 1870 1875 (by norm_num) (by norm_num) _ _ _ _ sS1870 c1870]
  rw [run_chain _ _ _ 1875 1880 (by norm_num) (by norm_num) _ _ _ _ sS1875 c1875]
  rw [run_chain _ _ _ 1880 1885 (by norm_num) (by norm_num) _ _ _ _ sS1880 c1880]
  rw [run_chain _ _ _ 1885 1890 (by norm_num) (by norm_num) _ _ _ _ sS1885 c1885]
  rw [run_chain _ _ _ 1890 1895 (by norm_num) (by norm_num) _ _ _ _ sS1890 c1890]
  rw [run_chain _ _ _ 1895 1900 (by norm_num) (by norm_num) _ _ _ _ sS1895 c1895]
  rw [run_chain _ _ _ 1900 1905 (by norm_num) (by norm_num) _ _ _ _ sS1900 c1900]
  rw [run_chain _ _ _ 1905 1910 (by norm_num) (by norm_num) _ _ _ _ sS1905 c1905]
  rw [run_chain _ _ _ 1910 1915 (by norm_num) (by norm_num) _ _ _ _ sS1910 c1910]
  rw [run_chain _ _ _ 1915 1920 (by norm_num) (by norm_num) _ _ _ _ sS1915 c1915]
  rw [run_chain _ _ _ 1920 1925 (by norm_num) (by norm_num) _ _ _ _ sS1920 c1920]
  rw [run_chain _ _ _ 1925 1930 (by norm_num) (by norm_num) _ _ _ _ sS1925 c1925]
  rw [run_chain _ _ _ 1930 1935 (by norm_num) (by norm_num) _ _ _ _ sS1930 c1930]
  rw [run_chain _ _ _ 1935 1940 (by norm_num) (by norm_num) _ _ _ _ sS1935 c1935]
  rw [run_chain _ _ _ 1940 1945 (by norm_num) (by norm_num) _ _ _ _ sS1940 c1940]
  rw [run_chain _ _ _ 1945 1950 (by norm_num) (by norm_num) _ _ _ _ sS1945 c1945]
  rw [run_chain _ _ _ 1950 1955 (by norm_num) (by norm_num) _ _ _ _ sS1950 c1950]
  rw [run_chain _ _ _ 1955 1960 (by norm_num) (by norm_num) _ _ _ _ sS1955 c1955]
  rw [run_chain _ _ _ 1960 1965 (by norm_num) (by norm_num) _ _ _ _ sS1960 c1960]
  rw [run_chain _ _ _ 1965 1970 (by norm_num) (by norm_num) _ _ _ _ sS1965 c1965]
  rw [run_chain _ _ _ 1970 1975 (by norm_num) (by norm_num) _ _ _ _ sS1970 c1970]
  rw [run_chain _ _ _ 1975 1980 (by norm_num) (by norm_num) _ _ _ _ sS1975 c1975]
  rw [run_chain _ _ _ 1980 1985 (by norm_num) (by norm_num) _ _ _ _ sS1980 c1980]
  rw [run_chain _ _ _ 1985 1990 (by norm_num) (by norm_num) _ _ _ _ sS1985 c1985]
  rw [run_chain _ _ _ 1990 1995 (by norm_num) (by norm_num) _ _ _ _ sS1990 c1990]
  rw [run_chain _ _ _ 1995 2000 (by norm_num) (by norm_num) _ _ _ _ sS1995 c1995]

end Rank43

end Run

end ListProg

end NDCS
