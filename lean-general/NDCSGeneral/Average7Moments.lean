import NDCSGeneral.Average7Prefix
import NDCSGeneral.BinaryMoments
namespace NDCSGeneral
namespace Average7Prefix
open SquarefreeGrid NDCS.GridCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem mom2_run0 : momentRun 2 chunk0 (10^40) = 1805789610357051605295647351551362896819705 := by decide +kernel
theorem mom2_run1 : momentRun 2 chunk1 1805789610357051605295647351551362896819705 = 2961947661740610834333331688157195918504853 := by decide +kernel
theorem mom2_run2 : momentRun 2 chunk2 2961947661740610834333331688157195918504853 = 4111392710269474686222766392063992706553962 := by decide +kernel
theorem mom2_run3 : momentRun 2 chunk3 4111392710269474686222766392063992706553962 = 5130837657790640397158935321025870545325838 := by decide +kernel
theorem mom2_run4 : momentRun 2 chunk4 5130837657790640397158935321025870545325838 = 6056171263300903120578559350894503521391976 := by decide +kernel
theorem mom2_run5 : momentRun 2 chunk5 6056171263300903120578559350894503521391976 = 6909331162838369642128807557905245165450354 := by decide +kernel
theorem mom2_run6 : momentRun 2 chunk6 6909331162838369642128807557905245165450354 = 7705512631739299560597662659457084185054159 := by decide +kernel
theorem mom2_run7 : momentRun 2 chunk7 7705512631739299560597662659457084185054159 = 8455223114738774459791633004497050857282267 := by decide +kernel
theorem mom2_run8 : momentRun 2 chunk8 8455223114738774459791633004497050857282267 = 9164060171740519603237033930652621006337815 := by decide +kernel
theorem mom2_run9 : momentRun 2 chunk9 9164060171740519603237033930652621006337815 = 9838395258307550352992918113141439340093864 := by decide +kernel
theorem mom2_run10 : momentRun 2 chunk10 9838395258307550352992918113141439340093864 = 10484209604770552697800940815962347505077384 := by decide +kernel
theorem mom2_run11 : momentRun 2 chunk11 10484209604770552697800940815962347505077384 = 11102723189553129648895678540419736690419106 := by decide +kernel
theorem mom2_run12 : momentRun 2 chunk12 11102723189553129648895678540419736690419106 = 11697609415457545865521536679479378725926191 := by decide +kernel
theorem mom2_run13 : momentRun 2 chunk13 11697609415457545865521536679479378725926191 = 12270539917587265482809254265235216885290841 := by decide +kernel
theorem mom2_run14 : momentRun 2 chunk14 12270539917587265482809254265235216885290841 = 12825561491314963983564175555472404298016630 := by decide +kernel
theorem mom2_run15 : momentRun 2 chunk15 12825561491314963983564175555472404298016630 = 13363021839466925320757688162739381761520060 := by decide +kernel
theorem mom2_run16 : momentRun 2 chunk16 13363021839466925320757688162739381761520060 = 13884186452631631848357260951517847384421203 := by decide +kernel
theorem mom2_run17 : momentRun 2 chunk17 13884186452631631848357260951517847384421203 = 14390861104424190397987380279540133637544389 := by decide +kernel
theorem mom2_run18 : momentRun 2 chunk18 14390861104424190397987380279540133637544389 = 14884122368596851969330220737353999619101960 := by decide +kernel
theorem mom2_run19 : momentRun 2 chunk19 14884122368596851969330220737353999619101960 = 15358253606345639268596070344122846102402539 := by decide +kernel
theorem mom2_run_all : momentRun 2 stages (10^40) = 15358253606345639268596070344122846102402539 := by
  unfold stages
  simp only [List.append_assoc]
  rw [momentRun_append, mom2_run0]
  rw [momentRun_append, mom2_run1]
  rw [momentRun_append, mom2_run2]
  rw [momentRun_append, mom2_run3]
  rw [momentRun_append, mom2_run4]
  rw [momentRun_append, mom2_run5]
  rw [momentRun_append, mom2_run6]
  rw [momentRun_append, mom2_run7]
  rw [momentRun_append, mom2_run8]
  rw [momentRun_append, mom2_run9]
  rw [momentRun_append, mom2_run10]
  rw [momentRun_append, mom2_run11]
  rw [momentRun_append, mom2_run12]
  rw [momentRun_append, mom2_run13]
  rw [momentRun_append, mom2_run14]
  rw [momentRun_append, mom2_run15]
  rw [momentRun_append, mom2_run16]
  rw [momentRun_append, mom2_run17]
  rw [momentRun_append, mom2_run18]
  exact mom2_run19
theorem mom2_bound : momentProduct 2 stages ≤ 1600 := by
  have h := momentRun_sound 2 stages (10^40) (fun s hs => by have := denominators s hs; omega)
  rw [mom2_run_all] at h
  norm_num at h
  linarith
theorem mom3_run0 : momentRun 3 chunk0 (10^40) = 765241714767633518704574104267257630376368189 := by decide +kernel
theorem mom3_run1 : momentRun 3 chunk1 765241714767633518704574104267257630376368189 = 2424059604418244096422446995224151414648459756 := by decide +kernel
theorem mom3_run2 : momentRun 3 chunk2 2424059604418244096422446995224151414648459756 = 5206448056168593153108379512425032794378522362 := by decide +kernel
theorem mom3_run3 : momentRun 3 chunk3 5206448056168593153108379512425032794378522362 = 8727160432100579424251654195147407160520465332 := by decide +kernel
theorem mom3_run4 : momentRun 3 chunk4 8727160432100579424251654195147407160520465332 = 12847581769807001269127617317697215884456713802 := by decide +kernel
theorem mom3_run5 : momentRun 3 chunk5 12847581769807001269127617317697215884456713802 = 17471464638301261702581869617644194149433405449 := by decide +kernel
theorem mom3_run6 : momentRun 3 chunk6 17471464638301261702581869617644194149433405449 = 22532878179230265484921256124829148109856912939 := by decide +kernel
theorem mom3_run7 : momentRun 3 chunk7 22532878179230265484921256124829148109856912939 = 27982182725642013771536063910817567871067289442 := by decide +kernel
theorem mom3_run8 : momentRun 3 chunk8 27982182725642013771536063910817567871067289442 = 33763235724740734682831714023918816804464376408 := by decide +kernel
theorem mom3_run9 : momentRun 3 chunk9 33763235724740734682831714023918816804464376408 = 39845737857967648863237261850658868074602070794 := by decide +kernel
theorem mom3_run10 : momentRun 3 chunk10 39845737857967648863237261850658868074602070794 = 46216559321129960952861068836635684168541416364 := by decide +kernel
theorem mom3_run11 : momentRun 3 chunk11 46216559321129960952861068836635684168541416364 = 52829232471305144472235808694899440036405073524 := by decide +kernel
theorem mom3_run12 : momentRun 3 chunk12 52829232471305144472235808694899440036405073524 = 59670271289530871505456440530715074921850218465 := by decide +kernel
theorem mom3_run13 : momentRun 3 chunk13 59670271289530871505456440530715074921850218465 = 66712486828960300314555767771227916573609827843 := by decide +kernel
theorem mom3_run14 : momentRun 3 chunk14 66712486828960300314555767771227916573609827843 = 73965893458457462066110637797692519926104536027 := by decide +kernel
theorem mom3_run15 : momentRun 3 chunk15 73965893458457462066110637797692519926104536027 = 81400354889730120006214273414185529041053829833 := by decide +kernel
theorem mom3_run16 : momentRun 3 chunk16 81400354889730120006214273414185529041053829833 = 89000500003307378662162929485889324700799256638 := by decide +kernel
theorem mom3_run17 : momentRun 3 chunk17 89000500003307378662162929485889324700799256638 = 96763249528203821220831397718849411659968354246 := by decide +kernel
theorem mom3_run18 : momentRun 3 chunk18 96763249528203821220831397718849411659968354246 = 104678886013652259770094912204655294783872395857 := by decide +kernel
theorem mom3_run19 : momentRun 3 chunk19 104678886013652259770094912204655294783872395857 = 112624569089572018813812747886815328321420478890 := by decide +kernel
theorem mom3_run_all : momentRun 3 stages (10^40) = 112624569089572018813812747886815328321420478890 := by
  unfold stages
  simp only [List.append_assoc]
  rw [momentRun_append, mom3_run0]
  rw [momentRun_append, mom3_run1]
  rw [momentRun_append, mom3_run2]
  rw [momentRun_append, mom3_run3]
  rw [momentRun_append, mom3_run4]
  rw [momentRun_append, mom3_run5]
  rw [momentRun_append, mom3_run6]
  rw [momentRun_append, mom3_run7]
  rw [momentRun_append, mom3_run8]
  rw [momentRun_append, mom3_run9]
  rw [momentRun_append, mom3_run10]
  rw [momentRun_append, mom3_run11]
  rw [momentRun_append, mom3_run12]
  rw [momentRun_append, mom3_run13]
  rw [momentRun_append, mom3_run14]
  rw [momentRun_append, mom3_run15]
  rw [momentRun_append, mom3_run16]
  rw [momentRun_append, mom3_run17]
  rw [momentRun_append, mom3_run18]
  exact mom3_run19
theorem mom3_bound : momentProduct 3 stages ≤ 12000000 := by
  have h := momentRun_sound 3 stages (10^40) (fun s hs => by have := denominators s hs; omega)
  rw [mom3_run_all] at h
  norm_num at h
  linarith
/-- The full prefix (for any truncation size M) has normalized cost < 0.793.
    The omitted state bound uses the proved third moment 12 million. -/
theorem full_prefix_bound (M : ℕ) (hM : 48 ≤ M) :
    exactRun rows M stages delta0 / 8 < (793:ℝ)/1000 := by
  have hs : ∀ j, 0 < j → delta0 j = 0 := by
    intro j hj
    simp [NDCS.GridCert.delta0, ne_of_gt hj]
  have hn : ∀ j, 0 ≤ delta0 j := by
    intro j
    unfold NDCS.GridCert.delta0
    split_ifs <;> norm_num
  have hm : moment 3 (0+stages.length) (lawAfter stages delta0) ≤ 12000000 := by
    rw [zero_add,actual_moment_product]
    exact mom3_bound
  have h := exactRun_truncation rows 48 M hM 12000000 stages 0 delta0 denominators hn hs hm
  have hlen : stages.length = 4997 := by decide +kernel
  rw [hlen] at h
  have hrow : rowLinearMass rows = 14 := by decide
  rw [hrow] at h
  have hpre := prefix_bound
  norm_num at h hpre ⊢
  linarith

end Average7Prefix
end NDCSGeneral
