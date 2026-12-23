/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Actual routed 7n contradiction.
-/
import NDCS.InstOne7n

namespace NDCS
namespace Inst35

open Finset Assembly InstOne

theorem case_7n {D : Finset ℕ} {a b : ℕ→ℤ} {w u : ℤ}
    (hS : Slice35 D a b w u) (_ : C35b D b) (h : Centre35 D b w u 7) : False := by
  classical
  obtain ⟨I,c,hI,hND,hcov,hx⟩ := family35b hS
  have hc := family35b_copy hS hI hx 7
  obtain ⟨A,hAr,hA,hcore⟩ := choose_digits I proj35 c 7 3 (by decide) (by omega)
  letI : Nonempty {x // x ∈ A} := ⟨⟨(Finset.card_pos.mp (by rw [hAr]; decide)).choose,
    (Finset.card_pos.mp (by rw [hAr]; decide)).choose_spec⟩⟩
  exact one_uncapped7n I proj35 c tag35b A hAr hA hcov
    (fun l hl => (family35b_shape hS (hI hl) (hx l hl)).1)
    (fun l hl => family35b_small_exp hS (hI hl) (hx l hl))
    (fun l hl => family35b_prime_ge hS (hI hl) (hx l hl))
    hcore (family35b_tag_inj hS hI hx) 0 (range 4) (by simp)
    (family35b_centre hS hI hx 7 h)
    (fun l hl _=>family35b_tag_range hS (hI hl) (hx l hl))

end Inst35
end NDCS

