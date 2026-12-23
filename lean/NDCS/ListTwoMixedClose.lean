import NDCS.ListTwoMixedActual
import NDCS.ListTwoPhaseRun5
import NDCS.ListTwoPhaseRun7

namespace NDCS.ListInst
open Finset Assembly InstOne
set_option maxHeartbeats 1500000
set_option maxRecDepth 50000

theorem phaseCert5 : PhaseCert 5 := by
  intro d hd
  have h := Phase5.bound d hd
  change phaseEx 4 3 d 24 GridRun.stagePrimes 3 GridCert.delta0≤_
  generalize (phaseEx 4 3 d 24 GridRun.stagePrimes 3 GridCert.delta0)=X at h ⊢
  norm_num at h ⊢
  linarith

theorem phaseCert7 : PhaseCert 7 := by
  intro d hd
  have h := Phase7.bound d hd
  change phaseEx 6 4 d 24 GridRun.stagePrimes 3 GridCert.delta0≤_
  generalize (phaseEx 6 4 d 24 GridRun.stagePrimes 3 GridCert.delta0)=X at h ⊢
  norm_num at h ⊢
  linarith

theorem case_5big {D : Finset ℕ} {a b : ℕ→ℤ} {v : ℤ} {p : ℕ}
    (ctx : SliceCtx D a b v) (hp : 17≤p) (h : TwoCase D b v p 5) : False :=
  case_two_mixed_small_second ctx (Or.inl rfl) hp h phaseCert5

theorem case_7big {D : Finset ℕ} {a b : ℕ→ℤ} {v : ℤ} {p r : ℕ}
    (ctx : SliceCtx D a b v) (hp : (p=7∧17≤r)∨(r=7∧17≤p)) (h : TwoCase D b v p r) : False := by
  rcases hp with ⟨hp,hr⟩|⟨hr,hp⟩
  · exact case_two_mixed_small_first ctx (Or.inr hp) hr h (hp.symm ▸ phaseCert7)
  · exact case_two_mixed_small_second ctx (Or.inr hr) hp h (hr.symm ▸ phaseCert7)

end NDCS.ListInst

