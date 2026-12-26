/- Verified scalar row 5 for the centre-7 schedules.
   Reuses the stage chunks and all mass checkpoints of average7. -/
import NDCSGeneral.Average7Moments
namespace NDCSGeneral
namespace Centre7Row5
open NDCS CertStep GridCert SquarefreeGrid Average7Prefix
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row : List Row := [⟨1,5,0⟩]
theorem rowRun0 : run row chunk0 st0.1 0 = (st1.1,45099443052494805387870227482760835785164) := by decide +kernel
theorem rowRun1 : run row chunk1 st1.1 45099443052494805387870227482760835785164 = (st2.1,45810360244923218059744135165613563035132) := by decide +kernel
theorem rowRun2 : run row chunk2 st2.1 45810360244923218059744135165613563035132 = (st3.1,45996742592771045999347118674816176469774) := by decide +kernel
theorem rowRun3 : run row chunk3 st3.1 45996742592771045999347118674816176469774 = (st4.1,46102673211938989848200285132202386297540) := by decide +kernel
theorem rowRun4 : run row chunk4 st4.1 46102673211938989848200285132202386297540 = (st5.1,46168952484388145734674920592834846205774) := by decide +kernel
theorem rowRun5 : run row chunk5 st5.1 46168952484388145734674920592834846205774 = (st6.1,46211439405982103532182806506788512574650) := by decide +kernel
theorem rowRun6 : run row chunk6 st6.1 46211439405982103532182806506788512574650 = (st7.1,46246862144287336128161272516748087921679) := by decide +kernel
theorem rowRun7 : run row chunk7 st7.1 46246862144287336128161272516748087921679 = (st8.1,46274958890748989232004634554822290489602) := by decide +kernel
theorem rowRun8 : run row chunk8 st8.1 46274958890748989232004634554822290489602 = (st9.1,46295457779873036216143013962453102291540) := by decide +kernel
theorem rowRun9 : run row chunk9 st9.1 46295457779873036216143013962453102291540 = (st10.1,46310292312368444819811827754387969064961) := by decide +kernel
theorem rowRun10 : run row chunk10 st10.1 46310292312368444819811827754387969064961 = (st11.1,46323742263433226135287056401444973889299) := by decide +kernel
theorem rowRun11 : run row chunk11 st11.1 46323742263433226135287056401444973889299 = (st12.1,46335852511319315173945857107106660390949) := by decide +kernel
theorem rowRun12 : run row chunk12 st12.1 46335852511319315173945857107106660390949 = (st13.1,46346639108512264247846773492461772203501) := by decide +kernel
theorem rowRun13 : run row chunk13 st13.1 46346639108512264247846773492461772203501 = (st14.1,46356066599515861032317697114989606464931) := by decide +kernel
theorem rowRun14 : run row chunk14 st14.1 46356066599515861032317697114989606464931 = (st15.1,46364228202055090275592562893948158132782) := by decide +kernel
theorem rowRun15 : run row chunk15 st15.1 46364228202055090275592562893948158132782 = (st16.1,46371072069470750068903839247041743597207) := by decide +kernel
theorem rowRun16 : run row chunk16 st16.1 46371072069470750068903839247041743597207 = (st17.1,46376600806271645340298664939619756488953) := by decide +kernel
theorem rowRun17 : run row chunk17 st17.1 46376600806271645340298664939619756488953 = (st18.1,46381221206074161769408735979496926619775) := by decide +kernel
theorem rowRun18 : run row chunk18 st18.1 46381221206074161769408735979496926619775 = (st19.1,46385611431451559421134482720742337683471) := by decide +kernel
theorem rowRun19 : run row chunk19 st19.1 46385611431451559421134482720742337683471 = (st20.1,46389715176996212418572904428635649052500) := by decide +kernel
theorem rowRun_all : run row stages st0.1 0 = (st20.1,46389715176996212418572904428635649052500) := by
  unfold stages
  simp only [List.append_assoc]
  rw [run_append,rowRun0]
  rw [run_append,rowRun1]
  rw [run_append,rowRun2]
  rw [run_append,rowRun3]
  rw [run_append,rowRun4]
  rw [run_append,rowRun5]
  rw [run_append,rowRun6]
  rw [run_append,rowRun7]
  rw [run_append,rowRun8]
  rw [run_append,rowRun9]
  rw [run_append,rowRun10]
  rw [run_append,rowRun11]
  rw [run_append,rowRun12]
  rw [run_append,rowRun13]
  rw [run_append,rowRun14]
  rw [run_append,rowRun15]
  rw [run_append,rowRun16]
  rw [run_append,rowRun17]
  rw [run_append,rowRun18]
  exact rowRun19
theorem rowPrefix (M : ℕ) (hM : 48≤M) :
    exactRun row M stages delta0 < (463899:ℝ)/100000 := by
  have hs : ∀ j, 0<j → delta0 j=0 := by intro j hj; simp [NDCS.GridCert.delta0,ne_of_gt hj]
  have hn : ∀ j, 0≤delta0 j := by
    intro j
    unfold NDCS.GridCert.delta0
    split_ifs <;> norm_num
  have hm : moment 3 (0+stages.length) (lawAfter stages delta0) ≤ 12000000 := by
    rw [zero_add,actual_moment_product]
    exact mom3_bound
  have h := exactRun_truncation row 48 M hM 12000000 stages 0 delta0 denominators hn hs hm
  have hlen : stages.length=4997 := by decide +kernel
  rw [hlen] at h
  have hrow : rowLinearMass row=5 := by decide
  rw [hrow] at h
  have hpre := initial_sound row (10^40) 48 (by decide) stages denominators
  change ((10^40:ℕ):ℝ)*exactRun row 48 stages delta0 ≤ ((run row stages st0.1 0).2:ℝ) at hpre
  rw [rowRun_all] at hpre
  norm_num at h hpre ⊢
  linarith
end Centre7Row5
end NDCSGeneral
