import NDCS.ListStarActual

namespace NDCS.ListInst
open Finset GridCase GridBridge CaseInst Slice
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem list_allX_le_hybrid (q e P t R : ℕ→ℕ) (keep : ℕ→Bool) (w : Finset ℕ→ℕ) (k : ℕ)
    (hq : ∀ i,2≤q i) (hp : ∀ i,1≤P i) (ht : ∀ i,t i≤P i) (hR : ∀ i,e i+1≤2^R i) :
    hybridStageCost q e P t R (fun _=>true) w k≤hybridStageCost q e P t R keep w k := by
  unfold hybridStageCost
  have he : Ex (hybLaw q e R (aq q (deltaS P t)) (fun _=>true)) (hybB e R (fun _=>true))
      (hybVal (fun _=>true)) k (fun v=>phi (P k) (t k) (listPoly w (range k) v)) (fun _=>1)=
      Ex (lawX (fun i=>tailU (aq q (deltaS P t) i) (q i) (e i))) (fun i=>e i+1)
        (fun _ b=>1+(b:ℝ)) k (fun v=>phi (P k) (t k) (listPoly w (range k) v)) (fun _=>1) := by
    apply Ex_congr_below
    · intro i hi; funext b; simp [hybLaw]
    · intro i hi; simp [hybB]
    · intro i hi; funext b; simp [hybVal]
  rw [he]
  exact stage_majorize_hybrid q e R (aq q (deltaS P t)) keep (fun v=>phi (P k) (t k) (listPoly w (range k) v)) k hq
    (fun i=>(aq_bound q P t i (hq i) (hp i) (ht i)).1)
    (fun i=>(aq_bound q P t i (hq i) (hp i) (ht i)).2) hR
    (fun i v hv=>listPoly_chord _ _ _ _ (den_pos _ _ (hp k) (ht k)) i v (fun j=>(hv j).1) _)

end NDCS.ListInst

