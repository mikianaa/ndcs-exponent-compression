/- Exact binomial convolution for a repeated ordinary stage. -/
import NDCSGeneral.BlockDominance

namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid

noncomputable def binLaw (n : ℕ) (a : ℝ) (j : ℕ) : ℝ :=
  (n.choose j:ℝ)*a^j*(1-a)^(n-j)

theorem binLaw_nonneg (n : ℕ) (a : ℝ) (ha : 0≤a) (ha1 : a≤1) (j : ℕ) :
    0≤binLaw n a j := by unfold binLaw; positivity

theorem binLaw_zero (n : ℕ) (a : ℝ) (j : ℕ) (hj : n<j) :
    binLaw n a j=0 := by simp [binLaw,Nat.choose_eq_zero_of_lt hj]

theorem binLaw_succ (n : ℕ) (a : ℝ) (j : ℕ) :
    binLaw (n+1) a j=conv (binPt a) (binLaw n a) j := by
  rw [conv_bin]
  cases j with
  | zero => simp [binLaw,pow_succ,prevR]; ring
  | succ j =>
    simp only [prevR,binLaw,Nat.choose_succ_succ',Nat.cast_add]
    by_cases hj : j<n
    · rw [show n+1-(j+1)=n-j by omega,show n-j=(n-(j+1))+1 by omega]
      rw [pow_succ (1-a),pow_succ a]
      ring
    · by_cases he : n=j
      · subst j
        simp [Nat.choose_succ_self,pow_succ]
        ring
      · have hlt : n<j := by omega
        simp [Nat.choose_eq_zero_of_lt hlt,Nat.choose_eq_zero_of_lt (by omega : n<j+1)]

theorem conv_comm_bin_left (a : ℝ) (u v : ℕ → ℝ) (j : ℕ) :
    conv (conv (binPt a) u) v j = conv u (conv (binPt a) v) j := by
  unfold conv
  -- rewrite only the inner binary convolutions
  change (∑ k∈range (j+1),conv (binPt a) u k*v (j-k)) =
    ∑ k∈range (j+1),u k*conv (binPt a) v (j-k)
  simp_rw [conv_bin]
  simp_rw [add_mul,mul_add]
  rw [sum_add_distrib,sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro k hk
    ring
  · cases j with
    | zero => simp [prevR]
    | succ j =>
      conv_lhs => rw [sum_range_succ']
      conv_rhs => rw [sum_range_succ]
      simp only [prevR,mul_zero,zero_mul,add_zero,Nat.sub_self]
      apply sum_congr rfl
      intro k hk
      have h := mem_range.mp hk
      rw [show j+1-(k+1)=j-k by omega]
      have hj : j+1-k=(j-k)+1 := by omega
      rw [hj]
      simp [prevR]
      ring

theorem conv_binLaw_zero (a : ℝ) (v : ℕ → ℝ) (j : ℕ) : conv (binLaw 0 a) v j=v j := by
  unfold conv
  rw [sum_range_succ']
  simp only [binLaw,Nat.choose_zero_right,Nat.cast_one,pow_zero,Nat.zero_sub,mul_one,Nat.sub_zero]
  simp [Nat.choose_zero_succ]

theorem lawAfter_replicate_eq (t d n : ℕ) (v : ℕ → ℝ) :
    lawAfter (List.replicate n (t,d)) v = conv (binLaw n (2/(d:ℝ))) v := by
  induction n generalizing v with
  | zero => funext j; exact (conv_binLaw_zero _ _ _).symm
  | succ n ih =>
    rw [List.replicate_succ,lawAfter,ih]
    funext j
    have hr : binLaw (n+1) (2/(d:ℝ))=conv (binPt (2/(d:ℝ))) (binLaw n (2/(d:ℝ))) := by
      funext i; exact binLaw_succ _ _ _
    rw [hr,conv_comm_bin_left]

end NDCSGeneral
