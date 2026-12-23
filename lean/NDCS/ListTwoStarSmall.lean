import NDCS.ListCentreSmall
import NDCS.ListTwoStar

namespace NDCS.ListInst
open Finset Assembly InstOne
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem case_11big {D : Finset ℕ} {a b : ℕ→ℤ} {v : ℤ} {p r : ℕ}
    (ctx : SliceCtx D a b v)
    (hp : ((p=11∨p=13)∧17≤r)∨((r=11∨r=13)∧17≤p)) (h : TwoCase D b v p r) : False := by
  rcases hp with ⟨hp,hr⟩|⟨hr,hp⟩
  · exact two_star_generic ctx h (small_centre_is_bound p hp) (large_centre_is_bound r hr)
  · exact two_star_generic ctx h (large_centre_is_bound p hp) (small_centre_is_bound r hr)

end NDCS.ListInst

