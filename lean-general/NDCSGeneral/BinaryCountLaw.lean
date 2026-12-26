/- Identify the independent Bernoulli expectation in the alignment
   theorem with the exact binary convolution used by the numerical grid. -/
import NDCSGeneral.SquarefreeAlignment
import NDCSGeneral.BinaryMoments

namespace NDCSGeneral
open NDCS CertStep GridCert Finset SquarefreeGrid

noncomputable def successCount (K : ℕ) (v : ℕ → ℝ) : ℕ :=
  ((range K).filter (fun i => 1 ≤ v i)).card

theorem successCount_update (K : ℕ) (v : ℕ → ℝ) (x : ℝ) :
    successCount K (Function.update v K x) = successCount K v := by
  classical
  unfold successCount
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  by_cases hi : i < K
  · simp [hi,Function.update_of_ne (by omega : i ≠ K)]
  · simp [hi]

theorem successCount_succ (K : ℕ) (v : ℕ → ℝ) :
    successCount (K+1) v = successCount K v + if 1 ≤ v K then 1 else 0 := by
  classical
  unfold successCount
  rw [range_add_one]
  by_cases h : 1 ≤ v K
  · rw [filter_insert,if_pos h,card_insert_of_notMem (by simp),if_pos h]
  · rw [filter_insert,if_neg h,if_neg h,add_zero]

theorem successCount_succ_update (K : ℕ) (v : ℕ → ℝ) (x : ℝ) :
    successCount (K+1) (Function.update v K x) =
      successCount K v + if 1 ≤ x then 1 else 0 := by
  rw [successCount_succ, successCount_update, Function.update_self]

/-- The exact distribution of the number of successes among K exposed
    coordinates. It starts at the point mass zero and convolves binary laws. -/
noncomputable def countLaw (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => delta0
  | K+1 => conv (binPt (a K)) (countLaw a K)

theorem countLaw_support (a : ℕ → ℝ) : ∀ K j, K < j → countLaw a K j = 0
  | 0,j,h => by simp [countLaw,delta0,ne_of_gt h]
  | K+1,j,h => conv_bin_support _ _ _ (countLaw_support a K) j h

theorem countLaw_nonneg (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    ∀ K j, 0 ≤ countLaw a K j
  | 0,j => by unfold countLaw delta0; split_ifs <;> norm_num
  | K+1,j => conv_bin_nonneg _ (ha K).1 (ha K).2 _ (countLaw_nonneg a ha K) j

/-- The expected function of the success count is exactly the corresponding
    finite sum against the convolution law. -/
theorem binaryEx_count (a : ℕ → ℝ) :
    ∀ (K : ℕ) (f : ℕ → ℝ) (v₀ : ℕ → ℝ),
      Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) K
        (fun v => f (successCount K v)) v₀ =
      ∑ j ∈ range (K+1), countLaw a K j * f j
  | 0,f,v₀ => by simp [Ex,successCount,countLaw,delta0]
  | K+1,f,v₀ => by
    rw [Ex_succ]
    have he : (fun v' : ℕ → ℝ => ∑ b ∈ range 2, binPt (a K) b *
        f (successCount (K+1) (Function.update v' K (b:ℝ)))) =
      fun v' => (1-a K)* f (successCount K v') + a K*f (successCount K v'+1) := by
      funext v
      simp only [sum_range_succ',sum_range_zero,zero_add,binPt,successCount_succ_update]
      norm_num
      ring
    rw [he]
    -- express the linear combination via a two-component finite mixture
    have hf (v : ℕ → ℝ) : (1-a K)*f (successCount K v) + a K*f (successCount K v+1) =
        ∑ b ∈ range 2, binPt (a K) b * (if b=0 then f (successCount K v) else f (successCount K v+1)) := by
      simp only [sum_range_succ',sum_range_zero,zero_add,binPt]
      norm_num
      ring
    simp_rw [hf]
    rw [Ex_sum]
    conv_lhs =>
      simp only [sum_range_succ',sum_range_zero,zero_add,binPt,if_pos rfl]
      norm_num
    change a K * Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) K
        (fun v => f (successCount K v+1)) v₀ +
      (1-a K) * Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) K
        (fun v => f (successCount K v)) v₀ = _
    rw [binaryEx_count a K f v₀, binaryEx_count a K (fun j => f (j+1)) v₀]
    simp only [countLaw,conv_bin,add_mul,sum_add_distrib]
    have h1 : (∑ j ∈ range (K+1+1), (1-a K)*countLaw a K j*f j) =
        (1-a K)*∑ j ∈ range (K+1),countLaw a K j*f j := by
      rw [sum_range_succ, countLaw_support a K (K+1) (by omega),mul_zero,zero_mul,add_zero,mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    have h2 : (∑ j ∈ range (K+1+1),a K*prevR (countLaw a K) j*f j) =
        a K*∑ j ∈ range (K+1),countLaw a K j*f (j+1) := by
      rw [sum_range_succ',mul_sum]
      simp only [prevR,mul_zero,zero_mul,add_zero]
      apply sum_congr rfl
      intro j _
      ring
    rw [h1,h2]
    ring

/-- The numerical law obtained by a list of explicit (threshold,denominator)
    stages agrees with the exposed-coordinate count law. -/
theorem lawAfter_append : ∀ (xs ys : List Stage) (v : ℕ → ℝ),
    lawAfter (xs++ys) v = lawAfter ys (lawAfter xs v)
  | [],_,_ => rfl
  | (t,d)::xs,ys,v => by
    simp only [List.cons_append,lawAfter]
    exact lawAfter_append xs ys _

theorem countLaw_eq_stages (ss : List Stage) :
    ∀ K, K ≤ ss.length →
      countLaw (fun i => (2:ℝ)/(ss.getD i (0,2)).2) K = lawAfter (ss.take K) delta0
  | 0,_ => rfl
  | K+1,hK => by
    have hk : K < ss.length := by omega
    have htake : ss.take (K+1) = ss.take K ++ [ss.getD K (0,2)] := by
      rw [List.take_succ_eq_append_getElem hk]
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
    rw [countLaw,htake,lawAfter_append,countLaw_eq_stages ss K (by omega)]
    rfl

/-- Only the first K Bernoulli probabilities affect the count law. -/
theorem countLaw_congr_prefix (a b : ℕ → ℝ) :
    ∀ K, (∀ i < K, a i = b i) → countLaw a K = countLaw b K
  | 0,_ => rfl
  | K+1,h => by
    simp only [countLaw,h K (by omega),countLaw_congr_prefix a b K (fun i hi => h i (by omega))]

/-- Write the exact grid cost as a sum over the actual stages and the
    exact prefix laws at those stages. -/
theorem exactRun_sum_prefix (rows : List Row) (L : ℕ) :
    ∀ (ss : List Stage) (v : ℕ → ℝ),
      exactRun rows L ss v = ∑ k ∈ range ss.length,
        rowsExactOn rows (ss.getD k (0,2)).1 (ss.getD k (0,2)).2 (range L)
          (lawAfter (ss.take k) v)
  | [],v => by simp [exactRun]
  | (t,d)::ss,v => by
    rw [exactRun,exactRun_sum_prefix rows L ss]
    simp only [List.length_cons,sum_range_succ',List.getD_cons_succ,List.getD_cons_zero,
      List.take_succ_cons,List.take_zero,lawAfter]
    ring

/-- Extending retained rows beyond the support does not change their exact
    sum. This lets each actual stage use its own success-count bound. -/
theorem rowsExact_extend (rows : List Row) (t d k L : ℕ) (hk : k+1 ≤ L)
    (v : ℕ → ℝ) (hv : ∀ j, k < j → v j = 0) :
    rowsExactOn rows t d (range (k+1)) v = rowsExactOn rows t d (range L) v := by
  unfold rowsExactOn
  congr 1
  apply List.map_congr_left
  intro r hr
  congr 1
  apply sum_subset (range_mono hk)
  intro j hj hj'
  have h : k < j := by simp only [mem_range] at hj'; omega
  rw [hv j h,zero_mul]

end NDCSGeneral
