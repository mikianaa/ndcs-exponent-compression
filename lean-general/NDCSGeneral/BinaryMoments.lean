/- Exact Bernoulli power moments and independently rounded moment certificates. -/
import NDCSGeneral.SquarefreeGrid

namespace NDCSGeneral
namespace SquarefreeGrid
open NDCS CertStep GridCert Finset

/-- Weighted moment of a law supported on indices 0 through n. -/
noncomputable def moment (r n : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (n+1), v j * (2:ℝ)^(r*j)

theorem conv_bin_nonneg (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) (j : ℕ) :
    0 ≤ conv (binPt a) v j := by
  unfold conv
  exact sum_nonneg (fun i _ => mul_nonneg (binPt_nonneg a ha hb i) (hv _))

theorem conv_bin_support (a : ℝ) (v : ℕ → ℝ) (n : ℕ)
    (hv : ∀ j, n < j → v j = 0) (j : ℕ) (hj : n+1 < j) :
    conv (binPt a) v j = 0 := by
  rw [conv_bin, hv j (by omega)]
  cases j with
  | zero => omega
  | succ j =>
    simp [prevR, hv j (by omega)]

/-- A Bernoulli step multiplies the r-th moment by
    1 + (2^r-1)a, with no truncation. -/
theorem moment_conv_bin (r n : ℕ) (a : ℝ) (v : ℕ → ℝ)
    (hv : v (n+1) = 0) :
    moment r (n+1) (conv (binPt a) v) =
      (1+((2:ℝ)^r-1)*a) * moment r n v := by
  unfold moment
  simp only [conv_bin, add_mul]
  rw [sum_add_distrib]
  have h1 : (∑ j ∈ range (n+1+1), (1-a)*v j * (2:ℝ)^(r*j)) =
      (1-a) * ∑ j ∈ range (n+1), v j * (2:ℝ)^(r*j) := by
    rw [sum_range_succ, hv, mul_zero, zero_mul, add_zero, mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have h2 : (∑ j ∈ range (n+1+1), a*prevR v j * (2:ℝ)^(r*j)) =
      a*(2:ℝ)^r * ∑ j ∈ range (n+1), v j * (2:ℝ)^(r*j) := by
    rw [sum_range_succ', mul_sum]
    simp only [prevR, mul_zero, zero_mul, add_zero]
    apply sum_congr rfl
    intro j _
    rw [show r*(j+1) = r*j+r by ring, pow_add]
    ring
  rw [h1,h2]
  ring

/-- Product of the exact Bernoulli moment multipliers. -/
noncomputable def momentProduct (r : ℕ) (ss : List Stage) : ℝ :=
  (ss.map fun s => 1+((2:ℝ)^r-1)*(2/(s.2:ℝ))).prod

/-- Apply the exact binary convolutions for the given stages. -/
noncomputable def lawAfter : List Stage → (ℕ → ℝ) → (ℕ → ℝ)
  | [], v => v
  | (_,d)::ss, v => lawAfter ss (conv (binPt ((2:ℝ)/d)) v)

theorem lawAfter_moment (r : ℕ) :
    ∀ (ss : List Stage) (v : ℕ → ℝ) (n : ℕ),
      (∀ j, n < j → v j = 0) →
      moment r (n+ss.length) (lawAfter ss v) = momentProduct r ss * moment r n v
  | [], v, n, _ => by simp [lawAfter, momentProduct]
  | (t,d)::ss, v, n, hv => by
    have hs : ∀ j, n+1 < j → conv (binPt ((2:ℝ)/d)) v j = 0 :=
      fun j hj => conv_bin_support _ _ _ hv j hj
    simp only [List.length_cons, lawAfter, momentProduct, List.map_cons, List.prod_cons]
    rw [show n+(ss.length+1) = n+1+ss.length by omega]
    rw [lawAfter_moment r ss _ _ hs, moment_conv_bin r n _ v (hv _ (by omega))]
    change momentProduct r ss * ((1+((2:ℝ)^r-1)*(2/(d:ℝ))) * moment r n v) =
      (1+((2:ℝ)^r-1)*(2/(d:ℝ))) * momentProduct r ss * moment r n v
    ring

/-- Initial point mass has exact moment one. -/
theorem delta_moment (r : ℕ) : moment r 0 delta0 = 1 := by
  simp [moment,delta0]

theorem actual_moment_product (r : ℕ) (ss : List Stage) :
    moment r ss.length (lawAfter ss delta0) = momentProduct r ss := by
  have h := lawAfter_moment r ss delta0 0 (by intro j hj; simp [delta0,ne_of_gt hj])
  simpa [delta_moment] using h

/-- Ceil the scaled moment after each multiplication; all calculations are
    natural numbers and independently reproducible. -/
def momentRun (r : ℕ) : List Stage → ℕ → ℕ
  | [], u => u
  | (_,d)::ss,u => force (cdiv (u*(d+2*(2^r-1))) d) fun u' => momentRun r ss u'

theorem momentProduct_nonneg (r : ℕ) (ss : List Stage) : 0 ≤ momentProduct r ss := by
  induction ss with
  | nil => simp [momentProduct]
  | cons s ss ih =>
    change 0 ≤ (1+((2:ℝ)^r-1)*(2/(s.2:ℝ))) * momentProduct r ss
    have h : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
    exact mul_nonneg (add_nonneg zero_le_one
      (mul_nonneg (sub_nonneg.mpr h) (by positivity))) ih

theorem momentRun_sound (r : ℕ) :
    ∀ (ss : List Stage) (u : ℕ), (∀ s ∈ ss, 0 < s.2) →
      (u:ℝ)*momentProduct r ss ≤ momentRun r ss u
  | [],u,_ => by simp [momentProduct,momentRun]
  | (t,d)::ss,u,hs => by
    have hd : 0 < d := hs (t,d) List.mem_cons_self
    have hss : ∀ s ∈ ss, 0 < s.2 := fun s h => hs s (List.mem_cons_of_mem _ h)
    have hpow : 1 ≤ 2^r := Nat.one_le_two_pow
    have hstep : (u:ℝ)*(1+((2:ℝ)^r-1)*(2/(d:ℝ))) ≤
        (cdiv (u*(d+2*(2^r-1))) d : ℕ) := by
      refine le_trans ?_ (le_cdiv _ _ hd)
      push_cast [Nat.cast_sub hpow]
      field_simp
      ring_nf
      rfl
    rw [momentRun, force_eq]
    change (u:ℝ)*((1+((2:ℝ)^r-1)*(2/(d:ℝ)))*momentProduct r ss) ≤
      (momentRun r ss (cdiv (u*(d+2*(2^r-1))) d) : ℝ)
    have h := mul_le_mul_of_nonneg_right hstep (momentProduct_nonneg r ss)
    have hi := momentRun_sound r ss (cdiv (u*(d+2*(2^r-1))) d) hss
    exact (by simpa only [mul_assoc] using h.trans hi)

theorem momentRun_append (r : ℕ) :
    ∀ (xs ys : List Stage) (u : ℕ),
      momentRun r (xs++ys) u = momentRun r ys (momentRun r xs u)
  | [],_,_ => rfl
  | (t,d)::xs,ys,u => by simp only [List.cons_append,momentRun,force_eq,momentRun_append r xs ys]

/-- Power moment cannot decrease under a valid binary step. -/
theorem moment_le_step (r n d : ℕ) (hd : 2 ≤ d) (v : ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hs : v (n+1) = 0) :
    moment r n v ≤ moment r (n+1) (conv (binPt ((2:ℝ)/d)) v) := by
  rw [moment_conv_bin r n _ v hs]
  have hpow : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  have hf : (1:ℝ) ≤ 1+((2:ℝ)^r-1)*(2/(d:ℝ)) :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hpow) (by positivity))
  have hm : 0 ≤ moment r n v := sum_nonneg (fun j _ => mul_nonneg (hv j) (by positivity))
  nlinarith

/-- Truncating the nonnegative moment at any finite index cannot exceed
    the full moment when the law vanishes above n. -/
theorem moment_trunc_le (r M n : ℕ) (v : ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hs : ∀ j, n < j → v j = 0) :
    ∑ j ∈ range M, v j * (2:ℝ)^(r*j) ≤ moment r n v := by
  unfold moment
  by_cases h : M ≤ n+1
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => mul_nonneg (hv i) (by positivity))
  · have h' : range M = range (n+1) ∪ Ico (n+1) M := by
      ext j
      simp only [mem_range,mem_union,mem_Ico]
      omega
    rw [h',sum_union]
    · have hz : ∑ j ∈ Ico (n+1) M, v j * (2:ℝ)^(r*j) = 0 := by
        apply sum_eq_zero
        intro j hj
        rw [hs j (by have := (mem_Ico.mp hj).1; omega),zero_mul]
      rw [hz,add_zero]
    · exact disjoint_left.mpr (fun j hj hj' => by have := mem_range.mp hj; have := (mem_Ico.mp hj').1; omega)

/-- The contribution of one row from omitted states j ≥ L. -/
theorem omitted_row_le (L M n t d : ℕ) (hd : 2 ≤ d) (ρ : Row) (v : ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hs : ∀ j, n < j → v j = 0) :
    ∑ j ∈ Ico L M, v j * rowPhi t d ρ.r ρ.h j ≤
      (ρ.h:ℝ) * moment 3 n v / (4:ℝ)^L := by
  have hden : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h4 : (0:ℝ) < 4^L := by positivity
  have hp (j : ℕ) (hj : L ≤ j) : (2:ℝ)^j ≤ (2:ℝ)^(3*j)/(4:ℝ)^L := by
    apply (le_div_iff₀ h4).2
    rw [show (4:ℝ)^L = (2:ℝ)^(2*L) by rw [pow_mul]; norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hrow (j : ℕ) : rowPhi t d ρ.r ρ.h j ≤ ρ.h*(2:ℝ)^j := by
    unfold rowPhi NDCS.pos
    apply (div_le_iff₀ hden).2
    have hnon : (0:ℝ) ≤ ρ.h*2^j := by positivity
    have hm := mul_le_mul_of_nonneg_left hd' hnon
    apply max_le <;> nlinarith
  calc ∑ j ∈ Ico L M, v j * rowPhi t d ρ.r ρ.h j
      ≤ ∑ j ∈ Ico L M, v j * ((ρ.h:ℝ)*(2:ℝ)^(3*j)/(4:ℝ)^L) := by
          apply sum_le_sum
          intro j hj
          apply mul_le_mul_of_nonneg_left _ (hv j)
          refine (hrow j).trans ?_
          have := mul_le_mul_of_nonneg_left (hp j (mem_Ico.mp hj).1) (Nat.cast_nonneg ρ.h)
          convert this using 1 <;> ring
    _ = (ρ.h:ℝ) * (∑ j ∈ Ico L M, v j * (2:ℝ)^(3*j)) / (4:ℝ)^L := by
          rw [mul_sum,sum_div]
          apply sum_congr rfl
          intro j _
          ring
    _ ≤ (ρ.h:ℝ) * moment 3 n v / (4:ℝ)^L := by
          apply div_le_div_of_nonneg_right _ h4.le
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
            (fun j _ _ => mul_nonneg (hv j) (by positivity))).trans (moment_trunc_le 3 M n v hv hs)

/-- Sum of row weight times row multiplier. This is the prefactor
    in the omitted-state bound. -/
def rowLinearMass (rows : List Row) : ℕ := (rows.map fun ρ => ρ.w * ρ.h).sum

theorem rows_omitted_le (L M n t d : ℕ) (hd : 2 ≤ d) (v : ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hs : ∀ j, n < j → v j = 0) :
    ∀ rows : List Row, rowsExactOn rows t d (Ico L M) v ≤
      (rowLinearMass rows : ℝ) * moment 3 n v / (4:ℝ)^L
  | [] => by simp [rowsExactOn,rowLinearMass]
  | ρ::rs => by
    have h := mul_le_mul_of_nonneg_left (omitted_row_le L M n t d hd ρ v hv hs) (Nat.cast_nonneg ρ.w)
    have ih := rows_omitted_le L M n t d hd v hv hs rs
    change (ρ.w:ℝ)*(∑ j ∈ Ico L M, v j * rowPhi t d ρ.r ρ.h j) + rowsExactOn rs t d (Ico L M) v ≤
      ((ρ.w * ρ.h + rowLinearMass rs : ℕ):ℝ)*moment 3 n v/(4:ℝ)^L
    push_cast
    calc _ ≤ (ρ.w:ℝ)*((ρ.h:ℝ)*moment 3 n v/(4:ℝ)^L) +
          (rowLinearMass rs:ℝ)*moment 3 n v/(4:ℝ)^L := add_le_add h ih
      _ = _ := by ring

theorem momentProduct_ge_one (r : ℕ) (ss : List Stage) : 1 ≤ momentProduct r ss := by
  induction ss with
  | nil => simp [momentProduct]
  | cons s ss ih =>
    change 1 ≤ (1+((2:ℝ)^r-1)*(2/(s.2:ℝ))) * momentProduct r ss
    have h : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr h) (by positivity))) ih

/-- The final moment bounds every intermediate moment, so a single
    rounded product at the end of the prefix controls every omitted term. -/
theorem current_moment_le_final (r n : ℕ) (ss : List Stage) (v : ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hs : ∀ j, n < j → v j = 0) :
    moment r n v ≤ moment r (n+ss.length) (lawAfter ss v) := by
  rw [lawAfter_moment r ss v n hs]
  have h := momentProduct_ge_one r ss
  have hm : 0 ≤ moment r n v := sum_nonneg (fun j _ => mul_nonneg (hv j) (by positivity))
  nlinarith

/-- A uniform third-moment bound B at the end pays for every truncated
    index in the prefix. No estimated probabilities are assumed exact. -/
theorem exactRun_truncation (rows : List Row) (L M : ℕ) (hLM : L ≤ M) (B : ℝ) :
    ∀ (ss : List Stage) (n : ℕ) (v : ℕ → ℝ),
      (∀ s ∈ ss, 2 ≤ s.2) → (∀ j, 0 ≤ v j) →
      (∀ j, n < j → v j = 0) →
      moment 3 (n+ss.length) (lawAfter ss v) ≤ B →
      exactRun rows M ss v ≤ exactRun rows L ss v +
        (ss.length:ℝ)*(rowLinearMass rows:ℝ)*B/(4:ℝ)^L
  | [], _, _, _, _, _, _ => by simp [exactRun]
  | (t,d)::ss,n,v,hds,hv,hs,hB => by
    have hd : 2 ≤ d := hds (t,d) List.mem_cons_self
    have hss : ∀ s ∈ ss, 2 ≤ s.2 := fun s h => hds s (List.mem_cons_of_mem _ h)
    have hpos : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have ha : (0:ℝ) ≤ 2/d := by positivity
    have ha1 : (2:ℝ)/d ≤ 1 := (div_le_one hpos).2 (by exact_mod_cast hd)
    let v' := conv (binPt ((2:ℝ)/d)) v
    have hv' : ∀ j, 0 ≤ v' j := conv_bin_nonneg _ ha ha1 _ hv
    have hs' : ∀ j, n+1 < j → v' j = 0 := fun j hj => conv_bin_support _ _ _ hs j hj
    have hB' : moment 3 (n+1+ss.length) (lawAfter ss v') ≤ B := by
      simpa only [List.length_cons,lawAfter,show n+(ss.length+1)=n+1+ss.length by omega,v'] using hB
    have ih := exactRun_truncation rows L M hLM B ss (n+1) v' hss hv' hs' hB'
    have hcur := (current_moment_le_final 3 n ((t,d)::ss) v hv hs).trans hB
    have hrow := rows_omitted_le L M n t d hd v hv hs rows
    have hrowB := hrow.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcur (Nat.cast_nonneg _)) (by positivity : (0:ℝ) ≤ 4^L))
    have hdisj : Disjoint (range L) (Ico L M) := disjoint_left.mpr
      (fun j hj hj' => by have := mem_range.mp hj; have := (mem_Ico.mp hj').1; omega)
    have hset : range L ∪ Ico L M = range M := by
      ext j
      simp only [mem_range,mem_union,mem_Ico]
      omega
    have hunion := rowsExactOn_union rows t d (range L) (Ico L M) hdisj v
    rw [hset] at hunion
    simp only [exactRun,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [hunion]
    change _ + _ + exactRun rows M ss v' ≤ _ + exactRun rows L ss v' + _
    rw [show ((ss.length:ℝ)+1)*(rowLinearMass rows:ℝ)*B/(4:ℝ)^L =
      (ss.length:ℝ)*(rowLinearMass rows:ℝ)*B/(4:ℝ)^L +
        (rowLinearMass rows:ℝ)*B/(4:ℝ)^L by ring]
    linarith

/-- Appending stages evaluates the second block at the exact final law
    of the first. -/
theorem exactRun_append (rows : List Row) (L : ℕ) :
    ∀ (xs ys : List Stage) (v : ℕ → ℝ),
      exactRun rows L (xs++ys) v =
        exactRun rows L xs v + exactRun rows L ys (lawAfter xs v)
  | [],_,_ => by simp [exactRun,lawAfter]
  | (t,d)::xs,ys,v => by
    simp only [List.cons_append,exactRun,lawAfter]
    rw [exactRun_append rows L xs ys]
    ring

theorem lawAfter_nonneg : ∀ (ss : List Stage) (v : ℕ → ℝ),
    (∀ s ∈ ss, 2 ≤ s.2) → (∀ j, 0 ≤ v j) →
    ∀ j, 0 ≤ lawAfter ss v j
  | [],v,_,hv => hv
  | (t,d)::ss,v,hs,hv => by
    have hd : 2 ≤ d := hs (t,d) List.mem_cons_self
    have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have ha : (0:ℝ) ≤ 2/d := by positivity
    have ha1 : (2:ℝ)/d ≤ 1 := (div_le_one hd').2 (by exact_mod_cast hd)
    exact lawAfter_nonneg ss _ (fun s h => hs s (List.mem_cons_of_mem _ h))
      (conv_bin_nonneg _ ha ha1 v hv)

theorem lawAfter_support : ∀ (ss : List Stage) (v : ℕ → ℝ) (n : ℕ),
    (∀ j, n < j → v j = 0) →
    ∀ j, n+ss.length < j → lawAfter ss v j = 0
  | [],v,n,hv => by simpa [lawAfter] using hv
  | (t,d)::ss,v,n,hv => by
    intro j hj
    have h := lawAfter_support ss (conv (binPt ((2:ℝ)/d)) v) (n+1)
      (fun k hk => conv_bin_support _ _ _ hv k hk) j
    apply h
    simp only [List.length_cons] at hj
    omega

end SquarefreeGrid
end NDCSGeneral
