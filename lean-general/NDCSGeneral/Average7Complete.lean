/- Certified numerical average7 inequality. This is the exact binary grid
   cost for the manuscript's coupled comparison, not a proof of all structural
   hypotheses of its application to an arbitrary weak-local cover. -/
import NDCSGeneral.Average7Moments
import NDCSGeneral.Average7Tail

namespace NDCSGeneral
open NDCS CertStep GridCert Finset SquarefreeGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The sum of the weighted squared row multipliers. -/
def rowSquareMass (rows : List Row) : ℕ := (rows.map fun ρ => ρ.w * ρ.h^2).sum

theorem rowPhi_half_le_square (q r h j : ℕ) (hq : 0 < q) :
    rowPhi q q r h j ≤ (h:ℝ)^2 * (2:ℝ)^(2*j)/(q:ℝ)^2 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hh := half_threshold_square (q:ℝ) ((h:ℝ)*2^j) hq'
  have hrow : rowPhi q q r h j ≤ (2/(q:ℝ))*hinge ((q:ℝ)/2) ((h:ℝ)*2^j) := by
    unfold rowPhi NDCS.pos hinge
    apply (div_le_iff₀ hq').2
    have h2 : max (2*(h:ℝ)*2^j-q-2*r) 0 ≤
        2*max ((h:ℝ)*2^j-q/2) 0 := by
      apply max_le
      · have := le_max_left ((h:ℝ)*2^j-q/2) 0
        nlinarith
      · have := le_max_right ((h:ℝ)*2^j-q/2) 0
        linarith
    convert h2 using 1
    field_simp
  refine hrow.trans ?_
  convert hh using 1
  rw [mul_pow, ← pow_mul, mul_comm j 2]

theorem rows_half_cost (M n q : ℕ) (hq : 2 ≤ q) (v : ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hs : ∀ j, n < j → v j = 0) :
    ∀ rows : List Row, rowsExactOn rows q q (range M) v ≤
      (rowSquareMass rows:ℝ)*moment 2 n v/((q:ℝ)-1)^2
  | [] => by simp [rowsExactOn,rowSquareMass]
  | ρ::rs => by
    have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
    have hterm : ∑ j ∈ range M, v j * rowPhi q q ρ.r ρ.h j ≤
        (ρ.h:ℝ)^2*moment 2 n v/(q:ℝ)^2 := by
      calc ∑ j ∈ range M, v j * rowPhi q q ρ.r ρ.h j
          ≤ ∑ j ∈ range M, v j * ((ρ.h:ℝ)^2*(2:ℝ)^(2*j)/(q:ℝ)^2) :=
            sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
              (rowPhi_half_le_square q ρ.r ρ.h j (by omega)) (hv j))
        _ = (ρ.h:ℝ)^2*(∑ j ∈ range M, v j*(2:ℝ)^(2*j))/(q:ℝ)^2 := by
              rw [mul_sum,sum_div]
              apply sum_congr rfl
              intro j _
              ring
        _ ≤ _ := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (moment_trunc_le 2 M n v hv hs) (by positivity)) (by positivity)
    have hm : 0 ≤ moment 2 n v := sum_nonneg (fun j _ => mul_nonneg (hv j) (by positivity))
    have hterm' := hterm.trans (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hm)
      (sq_pos_of_pos (by linarith : (0:ℝ) < (q:ℝ)-1))
      (pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ (q:ℝ)-1) (by linarith : (q:ℝ)-1 ≤ q) 2))
    have h := mul_le_mul_of_nonneg_left hterm' (Nat.cast_nonneg ρ.w)
    have ih := rows_half_cost M n q hq v hv hs rs
    change (ρ.w:ℝ)*(∑ j ∈ range M, v j * rowPhi q q ρ.r ρ.h j) + rowsExactOn rs q q (range M) v ≤
      ((ρ.w*ρ.h^2+rowSquareMass rs:ℕ):ℝ)*moment 2 n v/((q:ℝ)-1)^2
    push_cast
    calc _ ≤ (ρ.w:ℝ)*((ρ.h:ℝ)^2*moment 2 n v/((q:ℝ)-1)^2) +
          (rowSquareMass rs:ℝ)*moment 2 n v/((q:ℝ)-1)^2 := add_le_add h ih
      _ = _ := by ring

/-- Scalar continuation factor for an ordered list of ordinary primes. -/
noncomputable def Ltail : List ℕ → ℝ
  | [] => 0
  | q::qs => 1/((q:ℝ)-1)^2 + (1+6/(q:ℝ))*Ltail qs

/-- Bound the exact finite (possibly truncated) continuation using its
    initial second moment and the scalar continuation factor. -/
theorem exact_tail_le (rows : List Row) (M : ℕ) :
    ∀ (qs : List ℕ) (n : ℕ) (v : ℕ → ℝ),
      (∀ q ∈ qs, 2 ≤ q) → (∀ j, 0 ≤ v j) →
      (∀ j, n < j → v j = 0) →
      exactRun rows M (qs.map fun q => (q,q)) v ≤
        (rowSquareMass rows:ℝ)*moment 2 n v*Ltail qs
  | [], _, _, _, _, _ => by simp [exactRun,Ltail]
  | q::qs, n,v,hq,hv,hs => by
    have hq0 := hq q List.mem_cons_self
    have hqR : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have ha : (0:ℝ) ≤ 2/q := by positivity
    have ha1 : (2:ℝ)/q ≤ 1 := (div_le_one hqR).2 (by exact_mod_cast hq0)
    let v' := conv (binPt ((2:ℝ)/q)) v
    have hv' : ∀ j, 0 ≤ v' j := conv_bin_nonneg _ ha ha1 v hv
    have hs' : ∀ j, n+1 < j → v' j = 0 := fun j hj => conv_bin_support _ _ _ hs j hj
    have ih := exact_tail_le rows M qs (n+1) v' (fun p hp => hq p (List.mem_cons_of_mem _ hp)) hv' hs'
    have hmoment : moment 2 (n+1) v' = (1+6/(q:ℝ))*moment 2 n v := by
      unfold v'
      rw [moment_conv_bin 2 n _ v (hs _ (by omega))]
      ring
    rw [hmoment] at ih
    have hc := rows_half_cost M n q hq0 v hv hs rows
    simp only [List.map_cons,exactRun,Ltail]
    change _ + exactRun rows M (qs.map fun q => (q,q)) v' ≤ _
    calc _ ≤ (rowSquareMass rows:ℝ)*moment 2 n v/((q:ℝ)-1)^2 +
          (rowSquareMass rows:ℝ)*((1+6/(q:ℝ))*moment 2 n v)*Ltail qs := add_le_add hc ih
      _ = _ := by ring

theorem Pgrowth_ge_one (lo hi : ℕ) : 1 ≤ Pgrowth lo hi := by
  unfold Pgrowth
  calc (1:ℝ) = ∏ _p ∈ primesBetween lo hi, (1:ℝ) := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one)
      (fun _ _ => le_add_of_nonneg_right (by positivity))

theorem Pgrowth_last (lo q : ℕ) (hlo : lo < q) (hp : q.Prime) :
    1+6/(q:ℝ) ≤ Pgrowth lo q := by
  unfold Pgrowth
  have hq : q ∈ primesBetween lo q := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,le_rfl⟩,hp⟩
  rw [← prod_erase_mul _ _ hq]
  have h : (1:ℝ) ≤ ∏ p ∈ (primesBetween lo q).erase q, (1+6/(p:ℝ)) := by
    calc (1:ℝ) = ∏ _p ∈ (primesBetween lo q).erase q, (1:ℝ) := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one)
        (fun _ _ => le_add_of_nonneg_right (by positivity))
  have hq' : 0 ≤ 1+6/(q:ℝ) := by positivity
  nlinarith

theorem Ptail_last (lo q : ℕ) (hlo : lo < q) (hp : q.Prime) :
    1/((q:ℝ)-1)^2 ≤ Ptail lo q := by
  unfold Ptail
  have hq : q ∈ primesBetween lo q := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,le_rfl⟩,hp⟩
  refine (div_le_div_of_nonneg_right (Pgrowth_ge_one lo (q-1)) (by positivity)).trans ?_
  exact single_le_sum (f := fun i : ℕ => Pgrowth lo (i-1)/((i:ℝ)-1)^2)
    (fun i _ => div_nonneg (Pgrowth_nonneg _ _) (by positivity)) hq

theorem Ltail_nonneg : ∀ qs : List ℕ, 0 ≤ Ltail qs
  | [] => by simp [Ltail]
  | q::qs => by
    rw [Ltail]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (Ltail_nonneg qs))

/-- A sorted list of actual primes above lo, even if some are omitted,
    has scalar tail dominated by the interval prime sum. -/
theorem Ltail_le_Ptail :
    ∀ (qs : List ℕ) (lo hi : ℕ), lo ≤ hi → qs.Pairwise (· < ·) →
      (∀ q ∈ qs, q ∈ primesBetween lo hi) → Ltail qs ≤ Ptail lo hi
  | [],lo,hi,_,_,_ => Ptail_nonneg lo hi
  | q::qs,lo,hi,_,hs,hmem => by
    have hq := mem_filter.mp (hmem q List.mem_cons_self)
    obtain ⟨hl,hhi⟩ := mem_Ioc.mp hq.1
    obtain ⟨hqs,hs'⟩ := List.pairwise_cons.mp hs
    have hr : ∀ p ∈ qs, p ∈ primesBetween q hi := by
      intro p hp
      have h := mem_filter.mp (hmem p (List.mem_cons_of_mem _ hp))
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqs p hp,(mem_Ioc.mp h.1).2⟩,h.2⟩
    have ih := Ltail_le_Ptail qs q hi hhi hs' hr
    have hpos := Ltail_nonneg qs
    simp only [Ltail]
    rw [Ptail_split lo q hi hl.le hhi]
    exact add_le_add (Ptail_last lo q hl hq.2)
      (mul_le_mul (Pgrowth_last lo q hl hq.2) ih hpos (Pgrowth_nonneg _ _))

/-- Complete average7 numerical certificate: all ordinary prefix stages,
    all omitted indices, and any finite sorted continuation of primes.
    This proves the scalar grid charge is < 0.983 (< 1). The structural
    reduction from arbitrary covers to this grid is a separate obligation. -/
theorem average7_numerical (M hi : ℕ) (hM : 48 ≤ M) (hhi : 48611 ≤ hi)
    (qs : List ℕ) (hs : qs.Pairwise (· < ·))
    (hmem : ∀ q ∈ qs, q ∈ primesBetween 48611 hi) :
    exactRun Average7Prefix.rows M
      (Average7Prefix.stages ++ qs.map fun q => (q,q)) delta0 / 8 < (983:ℝ)/1000 := by
  let v := lawAfter Average7Prefix.stages delta0
  have hnon : ∀ j, 0 ≤ delta0 j := by intro j; unfold delta0; split_ifs <;> norm_num
  have hzero : ∀ j, 0 < j → delta0 j = 0 := by intro j hj; simp [delta0,ne_of_gt hj]
  have hv : ∀ j, 0 ≤ v j := lawAfter_nonneg _ _ Average7Prefix.denominators hnon
  have hv0 : ∀ j, Average7Prefix.stages.length < j → v j = 0 := by
    intro j hj
    exact lawAfter_support _ _ 0 hzero j (by simpa using hj)
  have hq : ∀ q ∈ qs, 2 ≤ q := fun q h => ((mem_filter.mp (hmem q h)).2).two_le
  have hm : moment 2 Average7Prefix.stages.length v ≤ 1600 := by
    unfold v
    rw [actual_moment_product]
    exact Average7Prefix.mom2_bound
  have hn : 0 ≤ moment 2 Average7Prefix.stages.length v :=
    sum_nonneg (fun j _ => mul_nonneg (hv j) (by positivity))
  have htail := exact_tail_le Average7Prefix.rows M qs Average7Prefix.stages.length v hq hv hv0
  have hL := Ltail_le_Ptail qs 48611 hi hhi hs hmem
  have hpn := Ptail_nonneg 48611 hi
  have hrow : rowSquareMass Average7Prefix.rows = 40 := by decide
  rw [hrow] at htail
  have htail' : exactRun Average7Prefix.rows M (qs.map fun q => (q,q)) v / 8 ≤
      8000 * Ptail 48611 hi := by
    change exactRun Average7Prefix.rows M (qs.map fun q => (q,q)) v ≤
      (40:ℝ)*moment 2 Average7Prefix.stages.length v*Ltail qs at htail
    have h := htail.trans (mul_le_mul_of_nonneg_left hL (mul_nonneg (by norm_num : (0:ℝ) ≤ 40) hn))
    have hh := mul_le_mul_of_nonneg_right hm hpn
    linarith
  have htail'' := htail'.trans_lt (average7_tail_any hi)
  have hpre := Average7Prefix.full_prefix_bound M hM
  rw [exactRun_append Average7Prefix.rows M Average7Prefix.stages (qs.map fun q => (q,q)) delta0]
  change (_ + exactRun Average7Prefix.rows M (qs.map fun q => (q,q)) v) / 8 < _
  linarith

end NDCSGeneral
