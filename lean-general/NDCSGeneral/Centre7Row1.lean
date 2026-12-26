/- Verified scalar row 1 for the centre-7 schedules.
   Reuses the stage chunks and all mass checkpoints of average7. -/
import NDCSGeneral.Average7Moments
namespace NDCSGeneral
namespace Centre7Row1
open NDCS CertStep GridCert SquarefreeGrid Average7Prefix
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row : List Row := [⟨1,1,0⟩]
theorem rowRun0 : run row chunk0 st0.1 0 = (st1.1,218224954275843168365436162545432699624) := by decide +kernel
theorem rowRun1 : run row chunk1 st1.1 218224954275843168365436162545432699624 = (st2.1,225314208686952342931619752199067501942) := by decide +kernel
theorem rowRun2 : run row chunk2 st2.1 225314208686952342931619752199067501942 = (st3.1,227334616141875901760631039315638344577) := by decide +kernel
theorem rowRun3 : run row chunk3 st3.1 227334616141875901760631039315638344577 = (st4.1,228591207433457175500090250269113395811) := by decide +kernel
theorem rowRun4 : run row chunk4 st4.1 228591207433457175500090250269113395811 = (st5.1,229274434199696023789408724268985573264) := by decide +kernel
theorem rowRun5 : run row chunk5 st5.1 229274434199696023789408724268985573264 = (st6.1,229839779245947705603273433858117320672) := by decide +kernel
theorem rowRun6 : run row chunk6 st6.1 229839779245947705603273433858117320672 = (st7.1,230258897849644497949000216064745785477) := by decide +kernel
theorem rowRun7 : run row chunk7 st7.1 230258897849644497949000216064745785477 = (st8.1,230525337409540194701830911911000018400) := by decide +kernel
theorem rowRun8 : run row chunk8 st8.1 230525337409540194701830911911000018400 = (st9.1,230745898047434957253700168394477493237) := by decide +kernel
theorem rowRun9 : run row chunk9 st9.1 230745898047434957253700168394477493237 = (st10.1,230944966615323989077461107189700118857) := by decide +kernel
theorem rowRun10 : run row chunk10 st10.1 230944966615323989077461107189700118857 = (st11.1,231120718559808358830647820657985325440) := by decide +kernel
theorem rowRun11 : run row chunk11 st11.1 231120718559808358830647820657985325440 = (st12.1,231269362842689258475691549788891791785) := by decide +kernel
theorem rowRun12 : run row chunk12 st12.1 231269362842689258475691549788891791785 = (st13.1,231389783566961414103895621180576657013) := by decide +kernel
theorem rowRun13 : run row chunk13 st13.1 231389783566961414103895621180576657013 = (st14.1,231480110102687044764850628362907386499) := by decide +kernel
theorem rowRun14 : run row chunk14 st14.1 231480110102687044764850628362907386499 = (st15.1,231553218241770006668394536616210303193) := by decide +kernel
theorem rowRun15 : run row chunk15 st15.1 231553218241770006668394536616210303193 = (st16.1,231622849202348668161294894329175010343) := by decide +kernel
theorem rowRun16 : run row chunk16 st16.1 231622849202348668161294894329175010343 = (st17.1,231688699364844122054844744787589072411) := by decide +kernel
theorem rowRun17 : run row chunk17 st17.1 231688699364844122054844744787589072411 = (st18.1,231750677598338722398667060086721020043) := by decide +kernel
theorem rowRun18 : run row chunk18 st18.1 231750677598338722398667060086721020043 = (st19.1,231808579776213133204536156499448758078) := by decide +kernel
theorem rowRun19 : run row chunk19 st19.1 231808579776213133204536156499448758078 = (st20.1,231861344831312776143652521361259733639) := by decide +kernel
theorem rowRun_all : run row stages st0.1 0 = (st20.1,231861344831312776143652521361259733639) := by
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
    exactRun row M stages delta0 < (2320:ℝ)/100000 := by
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
  have hrow : rowLinearMass row=1 := by decide
  rw [hrow] at h
  have hpre := initial_sound row (10^40) 48 (by decide) stages denominators
  change ((10^40:ℕ):ℝ)*exactRun row 48 stages delta0 ≤ ((run row stages st0.1 0).2:ℝ) at hpre
  rw [rowRun_all] at hpre
  norm_num at h hpre ⊢
  linarith
end Centre7Row1
end NDCSGeneral
