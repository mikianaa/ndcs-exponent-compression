/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6: kernel run of the list program, label `rank4`, stages `503 … 1002`

Part of the full kernel run (`N = 2500`) of the dynamic program `dpRun .rank4 3` of
`NDCS/ListProg.lean` (schedule `ns`, `W = 10^42`, `L = 45`; data conventions in
`NDCS/ListRunDefs.lean`). Each `c<a>` checks by `decide +kernel` that the states after the stages
`3 + a, …, 3 + b - 1` (`b = a + 5`, or `2498` at the end) are the given ones, starting from the store
`Stores.S<a>` and the given states; the states were printed by `#eval` and carry no trust.
`seg` chains them (with the store equations `Stores.sS<a>`): the run from stage `503` equals
the run from stage `1003`. It is used in `NDCS/ListRunValue<label>.lean` to evaluate `dpValue`.
-/
import NDCS.ListRunStore2

namespace NDCS

namespace ListProg

namespace Run

namespace Rank41

open GridCert Stores Eval

theorem c500 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 500).take (505 - 500)) (3 + 500) S500
    (decStates 1 563669990912383406817901885137843886731519)).2 =
    (decStates 1 563981107730879882803625009312823083032453) := by
  decide +kernel

theorem c505 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 505).take (510 - 505)) (3 + 505) S505
    (decStates 1 563981107730879882803625009312823083032453)).2 =
    (decStates 1 564283431067828950569616290624874798594244) := by
  decide +kernel

theorem c510 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 510).take (515 - 510)) (3 + 510) S510
    (decStates 1 564283431067828950569616290624874798594244)).2 =
    (decStates 1 564576228859869849689658576049387794997047) := by
  decide +kernel

theorem c515 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 515).take (520 - 515)) (3 + 515) S515
    (decStates 1 564576228859869849689658576049387794997047)).2 =
    (decStates 1 564860157216538572033865002996668871536557) := by
  decide +kernel

theorem c520 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 520).take (525 - 520)) (3 + 520) S520
    (decStates 1 564860157216538572033865002996668871536557)).2 =
    (decStates 1 565131573114706671478049274450443183451981) := by
  decide +kernel

theorem c525 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 525).take (530 - 525)) (3 + 525) S525
    (decStates 1 565131573114706671478049274450443183451981)).2 =
    (decStates 1 565393359905063317537675053019999415977503) := by
  decide +kernel

theorem c530 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 530).take (535 - 530)) (3 + 530) S530
    (decStates 1 565393359905063317537675053019999415977503)).2 =
    (decStates 1 565651926756134611992786201476837853630366) := by
  decide +kernel

theorem c535 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 535).take (540 - 535)) (3 + 535) S535
    (decStates 1 565651926756134611992786201476837853630366)).2 =
    (decStates 1 565909075465126836101176413050746632961585) := by
  decide +kernel

theorem c540 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 540).take (545 - 540)) (3 + 540) S540
    (decStates 1 565909075465126836101176413050746632961585)).2 =
    (decStates 1 566166427218931492020352278446486429728736) := by
  decide +kernel

theorem c545 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 545).take (550 - 545)) (3 + 545) S545
    (decStates 1 566166427218931492020352278446486429728736)).2 =
    (decStates 1 566421278135358030854787405108654380497494) := by
  decide +kernel

theorem c550 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 550).take (555 - 550)) (3 + 550) S550
    (decStates 1 566421278135358030854787405108654380497494)).2 =
    (decStates 1 566675393837596213257158940337758417879543) := by
  decide +kernel

theorem c555 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 555).take (560 - 555)) (3 + 555) S555
    (decStates 1 566675393837596213257158940337758417879543)).2 =
    (decStates 1 566927855968669208373294650390249350037170) := by
  decide +kernel

theorem c560 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 560).take (565 - 560)) (3 + 560) S560
    (decStates 1 566927855968669208373294650390249350037170)).2 =
    (decStates 1 567178865376828125195409394672707213750863) := by
  decide +kernel

theorem c565 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 565).take (570 - 565)) (3 + 565) S565
    (decStates 1 567178865376828125195409394672707213750863)).2 =
    (decStates 1 567428873675883433633045815392969892400803) := by
  decide +kernel

theorem c570 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 570).take (575 - 570)) (3 + 570) S570
    (decStates 1 567428873675883433633045815392969892400803)).2 =
    (decStates 1 567676523342809223725682341532874343849769) := by
  decide +kernel

theorem c575 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 575).take (580 - 575)) (3 + 575) S575
    (decStates 1 567676523342809223725682341532874343849769)).2 =
    (decStates 1 567922963115535492521754026344855367705851) := by
  decide +kernel

theorem c580 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 580).take (585 - 580)) (3 + 580) S580
    (decStates 1 567922963115535492521754026344855367705851)).2 =
    (decStates 1 568169098086980930192031774810099917974234) := by
  decide +kernel

theorem c585 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 585).take (590 - 585)) (3 + 585) S585
    (decStates 1 568169098086980930192031774810099917974234)).2 =
    (decStates 1 568413636538423182699209566052009219362628) := by
  decide +kernel

theorem c590 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 590).take (595 - 590)) (3 + 590) S590
    (decStates 1 568413636538423182699209566052009219362628)).2 =
    (decStates 1 568655900434766755329970334045047196842111) := by
  decide +kernel

theorem c595 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 595).take (600 - 595)) (3 + 595) S595
    (decStates 1 568655900434766755329970334045047196842111)).2 =
    (decStates 1 568895653569316547268968380398183799555765) := by
  decide +kernel

theorem c600 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 600).take (605 - 600)) (3 + 600) S600
    (decStates 1 568895653569316547268968380398183799555765)).2 =
    (decStates 1 569133732093860645167046379578597580437281) := by
  decide +kernel

theorem c605 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 605).take (610 - 605)) (3 + 605) S605
    (decStates 1 569133732093860645167046379578597580437281)).2 =
    (decStates 1 569370129605894865630287234525249668305992) := by
  decide +kernel

theorem c610 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 610).take (615 - 610)) (3 + 610) S610
    (decStates 1 569370129605894865630287234525249668305992)).2 =
    (decStates 1 569605620424486709651127417401175943379029) := by
  decide +kernel

theorem c615 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 615).take (620 - 615)) (3 + 615) S615
    (decStates 1 569605620424486709651127417401175943379029)).2 =
    (decStates 1 569838901662308787302964468624534024668462) := by
  decide +kernel

theorem c620 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 620).take (625 - 620)) (3 + 620) S620
    (decStates 1 569838901662308787302964468624534024668462)).2 =
    (decStates 1 570069972250767254344703412775042176583595) := by
  decide +kernel

theorem c625 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 625).take (630 - 625)) (3 + 625) S625
    (decStates 1 570069972250767254344703412775042176583595)).2 =
    (decStates 1 570300623059545215496001374967382564409441) := by
  decide +kernel

theorem c630 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 630).take (635 - 630)) (3 + 630) S630
    (decStates 1 570300623059545215496001374967382564409441)).2 =
    (decStates 1 570529433186087115658557823311696317881800) := by
  decide +kernel

theorem c635 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 635).take (640 - 635)) (3 + 635) S635
    (decStates 1 570529433186087115658557823311696317881800)).2 =
    (decStates 1 570756130596767570453707877790231995325657) := by
  decide +kernel

theorem c640 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 640).take (645 - 640)) (3 + 640) S640
    (decStates 1 570756130596767570453707877790231995325657)).2 =
    (decStates 1 570981153378675366091625302032454564813254) := by
  decide +kernel

theorem c645 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 645).take (650 - 645)) (3 + 645) S645
    (decStates 1 570981153378675366091625302032454564813254)).2 =
    (decStates 1 571204321005588925000146052449774407606261) := by
  decide +kernel

theorem c650 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 650).take (655 - 650)) (3 + 650) S650
    (decStates 1 571204321005588925000146052449774407606261)).2 =
    (decStates 1 571424152035353184559068251302785115012210) := by
  decide +kernel

theorem c655 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 655).take (660 - 655)) (3 + 655) S655
    (decStates 1 571424152035353184559068251302785115012210)).2 =
    (decStates 1 571642581968470957055137226613290594284166) := by
  decide +kernel

theorem c660 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 660).take (665 - 660)) (3 + 660) S660
    (decStates 1 571642581968470957055137226613290594284166)).2 =
    (decStates 1 571860323907174918896913855489579404435344) := by
  decide +kernel

theorem c665 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 665).take (670 - 665)) (3 + 665) S665
    (decStates 1 571860323907174918896913855489579404435344)).2 =
    (decStates 1 572077291343761034310059059778916097899773) := by
  decide +kernel

theorem c670 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 670).take (675 - 670)) (3 + 670) S670
    (decStates 1 572077291343761034310059059778916097899773)).2 =
    (decStates 1 572293187445309299174212587471567839283723) := by
  decide +kernel

theorem c675 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 675).take (680 - 675)) (3 + 675) S675
    (decStates 1 572293187445309299174212587471567839283723)).2 =
    (decStates 1 572506682237485085915543705766379310127342) := by
  decide +kernel

theorem c680 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 680).take (685 - 680)) (3 + 680) S680
    (decStates 1 572506682237485085915543705766379310127342)).2 =
    (decStates 1 572718801623676761540140993441755010526416) := by
  decide +kernel

theorem c685 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 685).take (690 - 685)) (3 + 685) S685
    (decStates 1 572718801623676761540140993441755010526416)).2 =
    (decStates 1 572928308181266115313784853894651429389331) := by
  decide +kernel

theorem c690 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 690).take (695 - 690)) (3 + 690) S690
    (decStates 1 572928308181266115313784853894651429389331)).2 =
    (decStates 1 573135727567617327173659246831197305945702) := by
  decide +kernel

theorem c695 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 695).take (700 - 695)) (3 + 695) S695
    (decStates 1 573135727567617327173659246831197305945702)).2 =
    (decStates 1 573340716851747685373728779220217767321441) := by
  decide +kernel

theorem c700 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 700).take (705 - 700)) (3 + 700) S700
    (decStates 1 573340716851747685373728779220217767321441)).2 =
    (decStates 1 573543787498024367414996555559009497451050) := by
  decide +kernel

theorem c705 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 705).take (710 - 705)) (3 + 705) S705
    (decStates 1 573543787498024367414996555559009497451050)).2 =
    (decStates 1 573743729034818312734264606436225436721713) := by
  decide +kernel

theorem c710 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 710).take (715 - 710)) (3 + 710) S710
    (decStates 1 573743729034818312734264606436225436721713)).2 =
    (decStates 1 573942541980279251199126038498120526624723) := by
  decide +kernel

theorem c715 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 715).take (720 - 715)) (3 + 715) S715
    (decStates 1 573942541980279251199126038498120526624723)).2 =
    (decStates 1 574140584083708502472781919285318476004521) := by
  decide +kernel

theorem c720 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 720).take (725 - 720)) (3 + 720) S720
    (decStates 1 574140584083708502472781919285318476004521)).2 =
    (decStates 1 574337050674404099010475048747099339824908) := by
  decide +kernel

theorem c725 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 725).take (730 - 725)) (3 + 725) S725
    (decStates 1 574337050674404099010475048747099339824908)).2 =
    (decStates 1 574532590410972032503441751988243861694344) := by
  decide +kernel

theorem c730 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 730).take (735 - 730)) (3 + 730) S730
    (decStates 1 574532590410972032503441751988243861694344)).2 =
    (decStates 1 574725952762185933178841181074347298599658) := by
  decide +kernel

theorem c735 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 735).take (740 - 735)) (3 + 735) S735
    (decStates 1 574725952762185933178841181074347298599658)).2 =
    (decStates 1 574916175409729957052084556350623842569448) := by
  decide +kernel

theorem c740 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 740).take (745 - 740)) (3 + 740) S740
    (decStates 1 574916175409729957052084556350623842569448)).2 =
    (decStates 1 575105659524044001727335820265110786013250) := by
  decide +kernel

theorem c745 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 745).take (750 - 745)) (3 + 745) S745
    (decStates 1 575105659524044001727335820265110786013250)).2 =
    (decStates 1 575293760213192707642057764647449733672123) := by
  decide +kernel

theorem c750 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 750).take (755 - 750)) (3 + 750) S750
    (decStates 1 575293760213192707642057764647449733672123)).2 =
    (decStates 1 575480120687680449788753324114872193633370) := by
  decide +kernel

theorem c755 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 755).take (760 - 755)) (3 + 755) S755
    (decStates 1 575480120687680449788753324114872193633370)).2 =
    (decStates 1 575663730599083877291068938038789776103505) := by
  decide +kernel

theorem c760 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 760).take (765 - 760)) (3 + 760) S760
    (decStates 1 575663730599083877291068938038789776103505)).2 =
    (decStates 1 575846029872998672884679923019841628048975) := by
  decide +kernel

theorem c765 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 765).take (770 - 765)) (3 + 765) S765
    (decStates 1 575846029872998672884679923019841628048975)).2 =
    (decStates 1 576027631593546899852116579989351859700724) := by
  decide +kernel

theorem c770 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 770).take (775 - 770)) (3 + 770) S770
    (decStates 1 576027631593546899852116579989351859700724)).2 =
    (decStates 1 576208496374171816248594239271531487424823) := by
  decide +kernel

theorem c775 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 775).take (780 - 775)) (3 + 775) S775
    (decStates 1 576208496374171816248594239271531487424823)).2 =
    (decStates 1 576386302570177598555890631603990081729275) := by
  decide +kernel

theorem c780 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 780).take (785 - 780)) (3 + 780) S780
    (decStates 1 576386302570177598555890631603990081729275)).2 =
    (decStates 1 576560243832089259405033022006383829026367) := by
  decide +kernel

theorem c785 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 785).take (790 - 785)) (3 + 785) S785
    (decStates 1 576560243832089259405033022006383829026367)).2 =
    (decStates 1 576732387435405757105986774743249085119418) := by
  decide +kernel

theorem c790 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 790).take (795 - 790)) (3 + 790) S790
    (decStates 1 576732387435405757105986774743249085119418)).2 =
    (decStates 1 576903059680524117220456226232106846114033) := by
  decide +kernel

theorem c795 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 795).take (800 - 795)) (3 + 795) S795
    (decStates 1 576903059680524117220456226232106846114033)).2 =
    (decStates 1 577072016325918127198879550277496468836335) := by
  decide +kernel

theorem c800 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 800).take (805 - 800)) (3 + 800) S800
    (decStates 1 577072016325918127198879550277496468836335)).2 =
    (decStates 1 577238517847207422010909327782546612604695) := by
  decide +kernel

theorem c805 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 805).take (810 - 805)) (3 + 805) S805
    (decStates 1 577238517847207422010909327782546612604695)).2 =
    (decStates 1 577403530921261997258323876461790568287363) := by
  decide +kernel

theorem c810 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 810).take (815 - 810)) (3 + 810) S810
    (decStates 1 577403530921261997258323876461790568287363)).2 =
    (decStates 1 577566729439451349883512072294692391769916) := by
  decide +kernel

theorem c815 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 815).take (820 - 815)) (3 + 815) S815
    (decStates 1 577566729439451349883512072294692391769916)).2 =
    (decStates 1 577728603407743346502524431999854958509668) := by
  decide +kernel

theorem c820 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 820).take (825 - 820)) (3 + 820) S820
    (decStates 1 577728603407743346502524431999854958509668)).2 =
    (decStates 1 577889261071248719102227391407297987090322) := by
  decide +kernel

theorem c825 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 825).take (830 - 825)) (3 + 825) S825
    (decStates 1 577889261071248719102227391407297987090322)).2 =
    (decStates 1 578048925018971774596691701288448109563137) := by
  decide +kernel

theorem c830 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 830).take (835 - 830)) (3 + 830) S830
    (decStates 1 578048925018971774596691701288448109563137)).2 =
    (decStates 1 578206302037489127935720860520553915803364) := by
  decide +kernel

theorem c835 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 835).take (840 - 835)) (3 + 835) S835
    (decStates 1 578206302037489127935720860520553915803364)).2 =
    (decStates 1 578360851242493867967568484602943562425560) := by
  decide +kernel

theorem c840 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 840).take (845 - 840)) (3 + 840) S840
    (decStates 1 578360851242493867967568484602943562425560)).2 =
    (decStates 1 578511832182300539791841690717844929380965) := by
  decide +kernel

theorem c845 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 845).take (850 - 845)) (3 + 845) S845
    (decStates 1 578511832182300539791841690717844929380965)).2 =
    (decStates 1 578661704222676021475298247494194404145945) := by
  decide +kernel

theorem c850 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 850).take (855 - 850)) (3 + 850) S850
    (decStates 1 578661704222676021475298247494194404145945)).2 =
    (decStates 1 578809164489092601151860950649853324661593) := by
  decide +kernel

theorem c855 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 855).take (860 - 855)) (3 + 855) S855
    (decStates 1 578809164489092601151860950649853324661593)).2 =
    (decStates 1 578954322375564419503263306393700786158017) := by
  decide +kernel

theorem c860 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 860).take (865 - 860)) (3 + 860) S860
    (decStates 1 578954322375564419503263306393700786158017)).2 =
    (decStates 1 579098324570513422406491361763808061391827) := by
  decide +kernel

theorem c865 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 865).take (870 - 865)) (3 + 865) S865
    (decStates 1 579098324570513422406491361763808061391827)).2 =
    (decStates 1 579239973361718454733806089976534487006811) := by
  decide +kernel

theorem c870 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 870).take (875 - 870)) (3 + 870) S870
    (decStates 1 579239973361718454733806089976534487006811)).2 =
    (decStates 1 579379699861672686791231824886272813904477) := by
  decide +kernel

theorem c875 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 875).take (880 - 875)) (3 + 875) S875
    (decStates 1 579379699861672686791231824886272813904477)).2 =
    (decStates 1 579517796736821634572420964588365014866638) := by
  decide +kernel

theorem c880 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 880).take (885 - 880)) (3 + 880) S880
    (decStates 1 579517796736821634572420964588365014866638)).2 =
    (decStates 1 579654234263674552720475247748318186019405) := by
  decide +kernel

theorem c885 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 885).take (890 - 885)) (3 + 885) S885
    (decStates 1 579654234263674552720475247748318186019405)).2 =
    (decStates 1 579788375380594430671187765613423336702560) := by
  decide +kernel

theorem c890 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 890).take (895 - 890)) (3 + 890) S890
    (decStates 1 579788375380594430671187765613423336702560)).2 =
    (decStates 1 579920770915230559439283637004036266593097) := by
  decide +kernel

theorem c895 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 895).take (900 - 895)) (3 + 895) S895
    (decStates 1 579920770915230559439283637004036266593097)).2 =
    (decStates 1 580052126326669066529974706468914547566192) := by
  decide +kernel

theorem c900 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 900).take (905 - 900)) (3 + 900) S900
    (decStates 1 580052126326669066529974706468914547566192)).2 =
    (decStates 1 580181782614301137380468691618096437299730) := by
  decide +kernel

theorem c905 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 905).take (910 - 905)) (3 + 905) S905
    (decStates 1 580181782614301137380468691618096437299730)).2 =
    (decStates 1 580308496146264014566845399693072938552674) := by
  decide +kernel

theorem c910 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 910).take (915 - 910)) (3 + 910) S910
    (decStates 1 580308496146264014566845399693072938552674)).2 =
    (decStates 1 580432713404370793780323724697276581931121) := by
  decide +kernel

theorem c915 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 915).take (920 - 915)) (3 + 915) S915
    (decStates 1 580432713404370793780323724697276581931121)).2 =
    (decStates 1 580554363072351034870302190393068116400466) := by
  decide +kernel

theorem c920 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 920).take (925 - 920)) (3 + 920) S920
    (decStates 1 580554363072351034870302190393068116400466)).2 =
    (decStates 1 580674764574405117817956888639577041604523) := by
  decide +kernel

theorem c925 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 925).take (930 - 925)) (3 + 925) S925
    (decStates 1 580674764574405117817956888639577041604523)).2 =
    (decStates 1 580792532437671219012327494535383776437408) := by
  decide +kernel

theorem c930 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 930).take (935 - 930)) (3 + 930) S930
    (decStates 1 580792532437671219012327494535383776437408)).2 =
    (decStates 1 580908143363494112722353260633598219103785) := by
  decide +kernel

theorem c935 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 935).take (940 - 935)) (3 + 935) S935
    (decStates 1 580908143363494112722353260633598219103785)).2 =
    (decStates 1 581020346341942084954348169875044378670490) := by
  decide +kernel

theorem c940 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 940).take (945 - 940)) (3 + 940) S940
    (decStates 1 581020346341942084954348169875044378670490)).2 =
    (decStates 1 581129598113506172801711694005213492004700) := by
  decide +kernel

theorem c945 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 945).take (950 - 945)) (3 + 945) S945
    (decStates 1 581129598113506172801711694005213492004700)).2 =
    (decStates 1 581237460890388876704534315234399314889596) := by
  decide +kernel

theorem c950 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 950).take (955 - 950)) (3 + 950) S950
    (decStates 1 581237460890388876704534315234399314889596)).2 =
    (decStates 1 581343881680815038176532455630589477579490) := by
  decide +kernel

theorem c955 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 955).take (960 - 955)) (3 + 955) S955
    (decStates 1 581343881680815038176532455630589477579490)).2 =
    (decStates 1 581449290261383644919948185505713191342291) := by
  decide +kernel

theorem c960 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 960).take (965 - 960)) (3 + 960) S960
    (decStates 1 581449290261383644919948185505713191342291)).2 =
    (decStates 1 581553536247655708548297232011066720218084) := by
  decide +kernel

theorem c965 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 965).take (970 - 965)) (3 + 965) S965
    (decStates 1 581553536247655708548297232011066720218084)).2 =
    (decStates 1 581655489825940574701143381324958110992703) := by
  decide +kernel

theorem c970 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 970).take (975 - 970)) (3 + 970) S970
    (decStates 1 581655489825940574701143381324958110992703)).2 =
    (decStates 1 581755604064104043698291529274382788310420) := by
  decide +kernel

theorem c975 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 975).take (980 - 975)) (3 + 975) S975
    (decStates 1 581755604064104043698291529274382788310420)).2 =
    (decStates 1 581854233728894538958017454249971846865467) := by
  decide +kernel

theorem c980 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 980).take (985 - 980)) (3 + 980) S980
    (decStates 1 581854233728894538958017454249971846865467)).2 =
    (decStates 1 581950668930781381811193362850373535191666) := by
  decide +kernel

theorem c985 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 985).take (990 - 985)) (3 + 985) S985
    (decStates 1 581950668930781381811193362850373535191666)).2 =
    (decStates 1 582044071371760974022628254561144629263397) := by
  decide +kernel

theorem c990 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 990).take (995 - 990)) (3 + 990) S990
    (decStates 1 582044071371760974022628254561144629263397)).2 =
    (decStates 1 582136284902799206138992297354893177726430) := by
  decide +kernel

theorem c995 : (dpRun .rank4 3 tabRank4 qsAll schedNs ((qsAll.drop 995).take (1000 - 995)) (3 + 995) S995
    (decStates 1 582136284902799206138992297354893177726430)).2 =
    (decStates 1 582228274151207427598738736178620545642574) := by
  decide +kernel

/-- The run from stage `503` equals the run from stage `1003`. -/
theorem seg : dpRun .rank4 3 tabRank4 qsAll schedNs (qsAll.drop 500) (3 + 500) S500
    (decStates 1 563669990912383406817901885137843886731519) =
    dpRun .rank4 3 tabRank4 qsAll schedNs (qsAll.drop 1000) (3 + 1000) S1000
    (decStates 1 582228274151207427598738736178620545642574) := by
  rw [run_chain _ _ _ 500 505 (by norm_num) (by norm_num) _ _ _ _ sS500 c500]
  rw [run_chain _ _ _ 505 510 (by norm_num) (by norm_num) _ _ _ _ sS505 c505]
  rw [run_chain _ _ _ 510 515 (by norm_num) (by norm_num) _ _ _ _ sS510 c510]
  rw [run_chain _ _ _ 515 520 (by norm_num) (by norm_num) _ _ _ _ sS515 c515]
  rw [run_chain _ _ _ 520 525 (by norm_num) (by norm_num) _ _ _ _ sS520 c520]
  rw [run_chain _ _ _ 525 530 (by norm_num) (by norm_num) _ _ _ _ sS525 c525]
  rw [run_chain _ _ _ 530 535 (by norm_num) (by norm_num) _ _ _ _ sS530 c530]
  rw [run_chain _ _ _ 535 540 (by norm_num) (by norm_num) _ _ _ _ sS535 c535]
  rw [run_chain _ _ _ 540 545 (by norm_num) (by norm_num) _ _ _ _ sS540 c540]
  rw [run_chain _ _ _ 545 550 (by norm_num) (by norm_num) _ _ _ _ sS545 c545]
  rw [run_chain _ _ _ 550 555 (by norm_num) (by norm_num) _ _ _ _ sS550 c550]
  rw [run_chain _ _ _ 555 560 (by norm_num) (by norm_num) _ _ _ _ sS555 c555]
  rw [run_chain _ _ _ 560 565 (by norm_num) (by norm_num) _ _ _ _ sS560 c560]
  rw [run_chain _ _ _ 565 570 (by norm_num) (by norm_num) _ _ _ _ sS565 c565]
  rw [run_chain _ _ _ 570 575 (by norm_num) (by norm_num) _ _ _ _ sS570 c570]
  rw [run_chain _ _ _ 575 580 (by norm_num) (by norm_num) _ _ _ _ sS575 c575]
  rw [run_chain _ _ _ 580 585 (by norm_num) (by norm_num) _ _ _ _ sS580 c580]
  rw [run_chain _ _ _ 585 590 (by norm_num) (by norm_num) _ _ _ _ sS585 c585]
  rw [run_chain _ _ _ 590 595 (by norm_num) (by norm_num) _ _ _ _ sS590 c590]
  rw [run_chain _ _ _ 595 600 (by norm_num) (by norm_num) _ _ _ _ sS595 c595]
  rw [run_chain _ _ _ 600 605 (by norm_num) (by norm_num) _ _ _ _ sS600 c600]
  rw [run_chain _ _ _ 605 610 (by norm_num) (by norm_num) _ _ _ _ sS605 c605]
  rw [run_chain _ _ _ 610 615 (by norm_num) (by norm_num) _ _ _ _ sS610 c610]
  rw [run_chain _ _ _ 615 620 (by norm_num) (by norm_num) _ _ _ _ sS615 c615]
  rw [run_chain _ _ _ 620 625 (by norm_num) (by norm_num) _ _ _ _ sS620 c620]
  rw [run_chain _ _ _ 625 630 (by norm_num) (by norm_num) _ _ _ _ sS625 c625]
  rw [run_chain _ _ _ 630 635 (by norm_num) (by norm_num) _ _ _ _ sS630 c630]
  rw [run_chain _ _ _ 635 640 (by norm_num) (by norm_num) _ _ _ _ sS635 c635]
  rw [run_chain _ _ _ 640 645 (by norm_num) (by norm_num) _ _ _ _ sS640 c640]
  rw [run_chain _ _ _ 645 650 (by norm_num) (by norm_num) _ _ _ _ sS645 c645]
  rw [run_chain _ _ _ 650 655 (by norm_num) (by norm_num) _ _ _ _ sS650 c650]
  rw [run_chain _ _ _ 655 660 (by norm_num) (by norm_num) _ _ _ _ sS655 c655]
  rw [run_chain _ _ _ 660 665 (by norm_num) (by norm_num) _ _ _ _ sS660 c660]
  rw [run_chain _ _ _ 665 670 (by norm_num) (by norm_num) _ _ _ _ sS665 c665]
  rw [run_chain _ _ _ 670 675 (by norm_num) (by norm_num) _ _ _ _ sS670 c670]
  rw [run_chain _ _ _ 675 680 (by norm_num) (by norm_num) _ _ _ _ sS675 c675]
  rw [run_chain _ _ _ 680 685 (by norm_num) (by norm_num) _ _ _ _ sS680 c680]
  rw [run_chain _ _ _ 685 690 (by norm_num) (by norm_num) _ _ _ _ sS685 c685]
  rw [run_chain _ _ _ 690 695 (by norm_num) (by norm_num) _ _ _ _ sS690 c690]
  rw [run_chain _ _ _ 695 700 (by norm_num) (by norm_num) _ _ _ _ sS695 c695]
  rw [run_chain _ _ _ 700 705 (by norm_num) (by norm_num) _ _ _ _ sS700 c700]
  rw [run_chain _ _ _ 705 710 (by norm_num) (by norm_num) _ _ _ _ sS705 c705]
  rw [run_chain _ _ _ 710 715 (by norm_num) (by norm_num) _ _ _ _ sS710 c710]
  rw [run_chain _ _ _ 715 720 (by norm_num) (by norm_num) _ _ _ _ sS715 c715]
  rw [run_chain _ _ _ 720 725 (by norm_num) (by norm_num) _ _ _ _ sS720 c720]
  rw [run_chain _ _ _ 725 730 (by norm_num) (by norm_num) _ _ _ _ sS725 c725]
  rw [run_chain _ _ _ 730 735 (by norm_num) (by norm_num) _ _ _ _ sS730 c730]
  rw [run_chain _ _ _ 735 740 (by norm_num) (by norm_num) _ _ _ _ sS735 c735]
  rw [run_chain _ _ _ 740 745 (by norm_num) (by norm_num) _ _ _ _ sS740 c740]
  rw [run_chain _ _ _ 745 750 (by norm_num) (by norm_num) _ _ _ _ sS745 c745]
  rw [run_chain _ _ _ 750 755 (by norm_num) (by norm_num) _ _ _ _ sS750 c750]
  rw [run_chain _ _ _ 755 760 (by norm_num) (by norm_num) _ _ _ _ sS755 c755]
  rw [run_chain _ _ _ 760 765 (by norm_num) (by norm_num) _ _ _ _ sS760 c760]
  rw [run_chain _ _ _ 765 770 (by norm_num) (by norm_num) _ _ _ _ sS765 c765]
  rw [run_chain _ _ _ 770 775 (by norm_num) (by norm_num) _ _ _ _ sS770 c770]
  rw [run_chain _ _ _ 775 780 (by norm_num) (by norm_num) _ _ _ _ sS775 c775]
  rw [run_chain _ _ _ 780 785 (by norm_num) (by norm_num) _ _ _ _ sS780 c780]
  rw [run_chain _ _ _ 785 790 (by norm_num) (by norm_num) _ _ _ _ sS785 c785]
  rw [run_chain _ _ _ 790 795 (by norm_num) (by norm_num) _ _ _ _ sS790 c790]
  rw [run_chain _ _ _ 795 800 (by norm_num) (by norm_num) _ _ _ _ sS795 c795]
  rw [run_chain _ _ _ 800 805 (by norm_num) (by norm_num) _ _ _ _ sS800 c800]
  rw [run_chain _ _ _ 805 810 (by norm_num) (by norm_num) _ _ _ _ sS805 c805]
  rw [run_chain _ _ _ 810 815 (by norm_num) (by norm_num) _ _ _ _ sS810 c810]
  rw [run_chain _ _ _ 815 820 (by norm_num) (by norm_num) _ _ _ _ sS815 c815]
  rw [run_chain _ _ _ 820 825 (by norm_num) (by norm_num) _ _ _ _ sS820 c820]
  rw [run_chain _ _ _ 825 830 (by norm_num) (by norm_num) _ _ _ _ sS825 c825]
  rw [run_chain _ _ _ 830 835 (by norm_num) (by norm_num) _ _ _ _ sS830 c830]
  rw [run_chain _ _ _ 835 840 (by norm_num) (by norm_num) _ _ _ _ sS835 c835]
  rw [run_chain _ _ _ 840 845 (by norm_num) (by norm_num) _ _ _ _ sS840 c840]
  rw [run_chain _ _ _ 845 850 (by norm_num) (by norm_num) _ _ _ _ sS845 c845]
  rw [run_chain _ _ _ 850 855 (by norm_num) (by norm_num) _ _ _ _ sS850 c850]
  rw [run_chain _ _ _ 855 860 (by norm_num) (by norm_num) _ _ _ _ sS855 c855]
  rw [run_chain _ _ _ 860 865 (by norm_num) (by norm_num) _ _ _ _ sS860 c860]
  rw [run_chain _ _ _ 865 870 (by norm_num) (by norm_num) _ _ _ _ sS865 c865]
  rw [run_chain _ _ _ 870 875 (by norm_num) (by norm_num) _ _ _ _ sS870 c870]
  rw [run_chain _ _ _ 875 880 (by norm_num) (by norm_num) _ _ _ _ sS875 c875]
  rw [run_chain _ _ _ 880 885 (by norm_num) (by norm_num) _ _ _ _ sS880 c880]
  rw [run_chain _ _ _ 885 890 (by norm_num) (by norm_num) _ _ _ _ sS885 c885]
  rw [run_chain _ _ _ 890 895 (by norm_num) (by norm_num) _ _ _ _ sS890 c890]
  rw [run_chain _ _ _ 895 900 (by norm_num) (by norm_num) _ _ _ _ sS895 c895]
  rw [run_chain _ _ _ 900 905 (by norm_num) (by norm_num) _ _ _ _ sS900 c900]
  rw [run_chain _ _ _ 905 910 (by norm_num) (by norm_num) _ _ _ _ sS905 c905]
  rw [run_chain _ _ _ 910 915 (by norm_num) (by norm_num) _ _ _ _ sS910 c910]
  rw [run_chain _ _ _ 915 920 (by norm_num) (by norm_num) _ _ _ _ sS915 c915]
  rw [run_chain _ _ _ 920 925 (by norm_num) (by norm_num) _ _ _ _ sS920 c920]
  rw [run_chain _ _ _ 925 930 (by norm_num) (by norm_num) _ _ _ _ sS925 c925]
  rw [run_chain _ _ _ 930 935 (by norm_num) (by norm_num) _ _ _ _ sS930 c930]
  rw [run_chain _ _ _ 935 940 (by norm_num) (by norm_num) _ _ _ _ sS935 c935]
  rw [run_chain _ _ _ 940 945 (by norm_num) (by norm_num) _ _ _ _ sS940 c940]
  rw [run_chain _ _ _ 945 950 (by norm_num) (by norm_num) _ _ _ _ sS945 c945]
  rw [run_chain _ _ _ 950 955 (by norm_num) (by norm_num) _ _ _ _ sS950 c950]
  rw [run_chain _ _ _ 955 960 (by norm_num) (by norm_num) _ _ _ _ sS955 c955]
  rw [run_chain _ _ _ 960 965 (by norm_num) (by norm_num) _ _ _ _ sS960 c960]
  rw [run_chain _ _ _ 965 970 (by norm_num) (by norm_num) _ _ _ _ sS965 c965]
  rw [run_chain _ _ _ 970 975 (by norm_num) (by norm_num) _ _ _ _ sS970 c970]
  rw [run_chain _ _ _ 975 980 (by norm_num) (by norm_num) _ _ _ _ sS975 c975]
  rw [run_chain _ _ _ 980 985 (by norm_num) (by norm_num) _ _ _ _ sS980 c980]
  rw [run_chain _ _ _ 985 990 (by norm_num) (by norm_num) _ _ _ _ sS985 c985]
  rw [run_chain _ _ _ 990 995 (by norm_num) (by norm_num) _ _ _ _ sS990 c990]
  rw [run_chain _ _ _ 995 1000 (by norm_num) (by norm_num) _ _ _ _ sS995 c995]

end Rank41

end Run

end ListProg

end NDCS
