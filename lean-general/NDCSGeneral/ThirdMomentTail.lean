/- Third-moment continuation, reusing verified prime estimates. -/
import NDCSGeneral.FineTail
import NDCSGeneral.Average7Complete
namespace NDCSGeneral
open NDCS Finset Real CertStep GridCert SquarefreeGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 500000

theorem growth_block_upper3 (S : Finset ℕ) (lo N : ℕ) (hlo : 0 < lo)
    (hS : ∀ p ∈ S, lo < p) (hN : S.card ≤ N) :
    (∏ p ∈ S, (1+14/(p:ℝ))) ≤ Real.exp (14*(N:ℝ)/lo) := by
  have hl : (0:ℝ) < lo := by exact_mod_cast hlo
  calc
    ∏ p ∈ S, (1+14/(p:ℝ)) ≤ ∏ p ∈ S, Real.exp (14/(p:ℝ)) := by
      apply prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        simpa [add_comm] using Real.add_one_le_exp (14/(p:ℝ))
    _ = Real.exp (∑ p ∈ S, 14/(p:ℝ)) := by rw [Real.exp_sum]
    _ ≤ Real.exp (14*(N:ℝ)/lo) := by
      apply Real.exp_le_exp.mpr
      calc ∑ p ∈ S, 14/(p:ℝ) ≤ ∑ _p ∈ S, 14/(lo:ℝ) := by
            apply sum_le_sum
            intro p hp
            exact div_le_div_of_nonneg_left (by norm_num) hl (by exact_mod_cast (hS p hp).le)
        _ = (S.card:ℝ) * (14/(lo:ℝ)) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ 14*(N:ℝ)/lo := by
            have hc : (S.card:ℝ) ≤ N := by exact_mod_cast hN
            calc (S.card:ℝ)*(14/(lo:ℝ)) ≤ N*(14/(lo:ℝ)) :=
                  mul_le_mul_of_nonneg_right hc (by positivity)
              _ = _ := by ring

/-- Cost of a whole block from initial third moment M with coefficient h2.
    At each stage, even the full-block product upper-bounds earlier growth. -/
theorem block_cost_third (S : Finset ℕ) (lo N : ℕ) (hlo : 0 < lo)
    (hS : ∀ p ∈ S, lo < p) (hN : S.card ≤ N)
    (M h2 F : ℝ) (hM : 0 ≤ M) (hh : 0 ≤ h2)
    (hF : Real.exp (14*(N:ℝ)/lo) ≤ F) :
    (∑ q ∈ S, h2*M*(∏ p ∈ S.filter (· < q), (1+14/(p:ℝ))) / ((q:ℝ)-1)^3) ≤
      h2*M*F*N/(lo:ℝ)^3 := by
  have hl : (0:ℝ) < lo := by exact_mod_cast hlo
  have hF0 : 0 ≤ F := (Real.exp_pos _).le.trans hF
  calc ∑ q ∈ S, h2*M*(∏ p ∈ S.filter (· < q), (1+14/(p:ℝ))) / ((q:ℝ)-1)^3
      ≤ ∑ _q ∈ S, h2*M*F/(lo:ℝ)^3 := by
        apply sum_le_sum
        intro q hq
        have hsub : (S.filter (· < q)).card ≤ N :=
          (card_le_card (filter_subset _ _)).trans hN
        have hg := (growth_block_upper3 (S.filter (· < q)) lo N hlo
          (fun p hp => hS p (mem_filter.mp hp).1) hsub).trans hF
        have hq' : (lo:ℝ) ≤ (q:ℝ)-1 := by
          have hn : lo+1 ≤ q := hS q hq
          have hn' : ((lo+1:ℕ):ℝ) ≤ q := by exact_mod_cast hn
          push_cast at hn'
          linarith
        have hg0 : 0 ≤ ∏ p ∈ S.filter (· < q), (1+14/(p:ℝ)) :=
          prod_nonneg (fun _ _ => by positivity)
        refine (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hh hM) hg0) (by positivity)
          (pow_le_pow_left₀ hl.le hq' 3)).trans ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg (mul_nonneg hh hM)) (by positivity)
    _ = (S.card:ℝ)*(h2*M*F/(lo:ℝ)^3) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ h2*M*F*N/(lo:ℝ)^3 := by
        have hc : (S.card:ℝ) ≤ N := by exact_mod_cast hN
        calc (S.card:ℝ)*(h2*M*F/(lo:ℝ)^3) ≤ N*(h2*M*F/(lo:ℝ)^3) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = _ := by ring

/-- Certified rational upper bounds used for the six blocks and the
    geometric continuation. The constants intentionally round upwards. -/
noncomputable def Pgrowth3 (lo hi : ℕ) : ℝ :=
  ∏ p ∈ primesBetween lo hi, (1+14/(p:ℝ))

noncomputable def Ptail3 (lo hi : ℕ) : ℝ :=
  ∑ q ∈ primesBetween lo hi, Pgrowth3 lo (q-1) / ((q:ℝ)-1)^3

theorem Pgrowth3_nonneg (lo hi : ℕ) : 0 ≤ Pgrowth3 lo hi :=
  prod_nonneg (fun p _ => by positivity)

theorem prime_den_cube_nonneg (q : ℕ) (hq : q.Prime) : 0≤((q:ℝ)-1)^3 := by
  have h : (2:ℝ)≤q := by exact_mod_cast hq.two_le
  exact pow_nonneg (by linarith) _

theorem Ptail3_nonneg (lo hi : ℕ) : 0 ≤ Ptail3 lo hi :=
  sum_nonneg (fun q hq => div_nonneg (Pgrowth3_nonneg _ _) (prime_den_cube_nonneg q (mem_filter.mp hq).2))

theorem Pgrowth3_split (lo mid hi : ℕ) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) :
    Pgrowth3 lo hi = Pgrowth3 lo mid * Pgrowth3 mid hi := by
  unfold Pgrowth3
  rw [primesBetween_split lo mid hi h₁ h₂,prod_union (primesBetween_disjoint _ _ _)]

theorem Ptail3_split (lo mid hi : ℕ) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) :
    Ptail3 lo hi = Ptail3 lo mid + Pgrowth3 lo mid * Ptail3 mid hi := by
  unfold Ptail3
  rw [primesBetween_split lo mid hi h₁ h₂,sum_union (primesBetween_disjoint _ _ _),mul_sum]
  congr 1
  apply sum_congr rfl
  intro q hq
  have h := (mem_Ioc.mp (mem_filter.mp hq).1).1
  rw [Pgrowth3_split lo mid (q-1) h₁ (by omega)]
  ring

theorem Ptail3_mono (lo : ℕ) {hi hi' : ℕ} (h : hi ≤ hi') :
    Ptail3 lo hi ≤ Ptail3 lo hi' := by
  unfold Ptail3
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hh := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hh.1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans h⟩,hh.2⟩
  · intro q hq _
    have h : (2:ℝ)≤q := by exact_mod_cast (mem_filter.mp hq).2.two_le
    exact div_nonneg (Pgrowth3_nonneg _ _) (pow_nonneg (by linarith) _)

/-- The cardinality and exponential bounds jointly control a block. -/
theorem Pblock3 (lo hi N : ℕ) (hlo : 0 < lo) (hc : (primesBetween lo hi).card ≤ N)
    (F : ℝ) (hF : Real.exp (14*(N:ℝ)/lo) ≤ F) :
    Pgrowth3 lo hi ≤ F ∧ Ptail3 lo hi ≤ F*N/(lo:ℝ)^3 := by
  have hS : ∀ p ∈ primesBetween lo hi, lo < p := fun p hp =>
    (mem_Ioc.mp (mem_filter.mp hp).1).1
  refine ⟨(growth_block_upper3 _ lo N hlo hS hc).trans hF, ?_⟩
  have h := block_cost_third (primesBetween lo hi) lo N hlo hS hc 1 1 F
    (by norm_num) (by norm_num) hF
  unfold Ptail3
  calc ∑ q ∈ primesBetween lo hi, Pgrowth3 lo (q-1) / ((q:ℝ)-1)^3 =
      ∑ q ∈ primesBetween lo hi, 1*1*(∏ p ∈ (primesBetween lo hi).filter (· < q), (1+14/(p:ℝ))) / ((q:ℝ)-1)^3 := by
        apply sum_congr rfl
        intro q hq
        have hqh := (mem_Ioc.mp (mem_filter.mp hq).1).2
        have heq : primesBetween lo (q-1) = (primesBetween lo hi).filter (· < q) := by
          ext p
          simp only [primesBetween,mem_filter,mem_Ioc]
          constructor
          · rintro ⟨⟨hl,hh⟩,hp⟩
            refine ⟨⟨⟨hl,by omega⟩,hp⟩,by have := hS q hq; omega⟩
          · rintro ⟨⟨⟨hl,hh⟩,hp⟩,hqp⟩
            exact ⟨⟨hl,by omega⟩,hp⟩
        simp only [Pgrowth3,heq,one_mul]
    _ ≤ F*N/(lo:ℝ)^3 := by simpa only [one_mul] using h

/-- Apply the geometric block estimate beyond 2^31. -/
theorem Ptail3_join_le (lo mid hi : ℕ) (hl : lo ≤ mid) (hh : mid ≤ hi)
    (A F B : ℝ) (hA : Ptail3 lo mid ≤ A) (hF : Pgrowth3 lo mid ≤ F)
    (hB : Ptail3 mid hi ≤ B) :
    Ptail3 lo hi ≤ A+F*B := by
  rw [Ptail3_split lo mid hi hl hh]
  exact add_le_add hA (mul_le_mul hF hB (Ptail3_nonneg _ _) ((Pgrowth3_nonneg _ _).trans hF))


def rowCubeMass (rows : List Row) : ℕ := (rows.map fun ρ => ρ.w * ρ.h^3).sum

theorem rowPhi_half_le_cube (q r h j : ℕ) (hq : 0<q) :
    rowPhi q q r h j ≤ (32/27:ℝ)*(h:ℝ)^3*(2:ℝ)^(3*j)/(q:ℝ)^3 := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have h1 := pos_div_le_cube (q:ℝ) ((h:ℝ)*2^j) hq' (by positivity)
  have h2 : rowPhi q q r h j ≤ pos (2*((h:ℝ)*2^j)-q)/q := by
    unfold rowPhi NDCS.pos
    apply div_le_div_of_nonneg_right _ hq'.le
    apply max_le_max _ le_rfl
    linarith [show (0:ℝ)≤r by positivity]
  refine h2.trans ?_
  convert h1 using 1
  rw [mul_pow,← pow_mul,mul_comm j 3]
  ring

theorem rows_half_cost3 (M n q : ℕ) (hq : 2 ≤ q) (v : ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hs : ∀ j, n < j → v j = 0) :
    ∀ rows : List Row, rowsExactOn rows q q (range M) v ≤
      (32/27:ℝ)*(rowCubeMass rows:ℝ)*moment 3 n v/((q:ℝ)-1)^3
  | [] => by simp [rowsExactOn,rowCubeMass]
  | ρ::rs => by
    have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
    have hterm : ∑ j ∈ range M, v j * rowPhi q q ρ.r ρ.h j ≤
        (32/27:ℝ)*(ρ.h:ℝ)^3*moment 3 n v/(q:ℝ)^3 := by
      calc ∑ j ∈ range M, v j * rowPhi q q ρ.r ρ.h j
          ≤ ∑ j ∈ range M, v j * ((32/27:ℝ)*(ρ.h:ℝ)^3*(2:ℝ)^(3*j)/(q:ℝ)^3) :=
            sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
              (rowPhi_half_le_cube q ρ.r ρ.h j (by omega)) (hv j))
        _ = (32/27:ℝ)*(ρ.h:ℝ)^3*(∑ j ∈ range M, v j*(2:ℝ)^(3*j))/(q:ℝ)^3 := by
              rw [mul_sum,sum_div]
              apply sum_congr rfl
              intro j _
              ring
        _ ≤ _ := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (moment_trunc_le 3 M n v hv hs) (by positivity)) (by positivity)
    have hm : 0 ≤ moment 3 n v := sum_nonneg (fun j _ => mul_nonneg (hv j) (by positivity))
    have hterm' := hterm.trans (div_le_div_of_nonneg_left (mul_nonneg (by positivity) hm)
      (pow_pos (by linarith : (0:ℝ)<(q:ℝ)-1) 3)
      (pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ (q:ℝ)-1) (by linarith : (q:ℝ)-1 ≤ q) 3))
    have h := mul_le_mul_of_nonneg_left hterm' (Nat.cast_nonneg ρ.w)
    have ih := rows_half_cost3 M n q hq v hv hs rs
    change (ρ.w:ℝ)*(∑ j ∈ range M, v j * rowPhi q q ρ.r ρ.h j) + rowsExactOn rs q q (range M) v ≤
      (32/27:ℝ)*((ρ.w*ρ.h^3+rowCubeMass rs:ℕ):ℝ)*moment 3 n v/((q:ℝ)-1)^3
    push_cast
    calc _ ≤ (ρ.w:ℝ)*((32/27:ℝ)*(ρ.h:ℝ)^3*moment 3 n v/((q:ℝ)-1)^3) +
          (32/27:ℝ)*(rowCubeMass rs:ℝ)*moment 3 n v/((q:ℝ)-1)^3 := add_le_add h ih
      _ = _ := by ring

/-- Scalar continuation factor for an ordered list of ordinary primes. -/
noncomputable def Ltail3 : List ℕ → ℝ
  | [] => 0
  | q::qs => 1/((q:ℝ)-1)^3 + (1+14/(q:ℝ))*Ltail3 qs

/-- Bound the exact finite (possibly truncated) continuation using its
    initial third moment and the scalar continuation factor. -/
theorem exact_tail_le3 (rows : List Row) (M : ℕ) :
    ∀ (qs : List ℕ) (n : ℕ) (v : ℕ → ℝ),
      (∀ q ∈ qs, 2 ≤ q) → (∀ j, 0 ≤ v j) →
      (∀ j, n < j → v j = 0) →
      exactRun rows M (qs.map fun q => (q,q)) v ≤
        (32/27:ℝ)*(rowCubeMass rows:ℝ)*moment 3 n v*Ltail3 qs
  | [], _, _, _, _, _ => by simp [exactRun,Ltail3]
  | q::qs, n,v,hq,hv,hs => by
    have hq0 := hq q List.mem_cons_self
    have hqR : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have ha : (0:ℝ) ≤ 2/q := by positivity
    have ha1 : (2:ℝ)/q ≤ 1 := (div_le_one hqR).2 (by exact_mod_cast hq0)
    let v' := conv (binPt ((2:ℝ)/q)) v
    have hv' : ∀ j, 0 ≤ v' j := conv_bin_nonneg _ ha ha1 v hv
    have hs' : ∀ j, n+1 < j → v' j = 0 := fun j hj => conv_bin_support _ _ _ hs j hj
    have ih := exact_tail_le3 rows M qs (n+1) v' (fun p hp => hq p (List.mem_cons_of_mem _ hp)) hv' hs'
    have hmoment : moment 3 (n+1) v' = (1+14/(q:ℝ))*moment 3 n v := by
      unfold v'
      rw [moment_conv_bin 3 n _ v (hs _ (by omega))]
      ring
    rw [hmoment] at ih
    have hc := rows_half_cost3 M n q hq0 v hv hs rows
    simp only [List.map_cons,exactRun,Ltail3]
    change _ + exactRun rows M (qs.map fun q => (q,q)) v' ≤ _
    calc _ ≤ (32/27:ℝ)*(rowCubeMass rows:ℝ)*moment 3 n v/((q:ℝ)-1)^3 +
          (32/27:ℝ)*(rowCubeMass rows:ℝ)*((1+14/(q:ℝ))*moment 3 n v)*Ltail3 qs := add_le_add hc ih
      _ = _ := by ring

theorem Pgrowth3_ge_one (lo hi : ℕ) : 1 ≤ Pgrowth3 lo hi := by
  unfold Pgrowth3
  calc (1:ℝ) = ∏ _p ∈ primesBetween lo hi, (1:ℝ) := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one)
      (fun _ _ => le_add_of_nonneg_right (by positivity))

theorem Pgrowth3_last (lo q : ℕ) (hlo : lo < q) (hp : q.Prime) :
    1+14/(q:ℝ) ≤ Pgrowth3 lo q := by
  unfold Pgrowth3
  have hq : q ∈ primesBetween lo q := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,le_rfl⟩,hp⟩
  rw [← prod_erase_mul _ _ hq]
  have h : (1:ℝ) ≤ ∏ p ∈ (primesBetween lo q).erase q, (1+14/(p:ℝ)) := by
    calc (1:ℝ) = ∏ _p ∈ (primesBetween lo q).erase q, (1:ℝ) := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one)
        (fun _ _ => le_add_of_nonneg_right (by positivity))
  have hq' : 0 ≤ 1+14/(q:ℝ) := by positivity
  nlinarith

theorem Ptail3_last (lo q : ℕ) (hlo : lo < q) (hp : q.Prime) :
    1/((q:ℝ)-1)^3 ≤ Ptail3 lo q := by
  unfold Ptail3
  have hq : q ∈ primesBetween lo q := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,le_rfl⟩,hp⟩
  have hqr : (2:ℝ)≤q := by exact_mod_cast hp.two_le
  refine (div_le_div_of_nonneg_right (Pgrowth3_ge_one lo (q-1)) (pow_nonneg (by linarith : 0≤(q:ℝ)-1) _)).trans ?_
  exact single_le_sum (f := fun i : ℕ => Pgrowth3 lo (i-1)/((i:ℝ)-1)^3)
    (fun i hi => div_nonneg (Pgrowth3_nonneg _ _) (prime_den_cube_nonneg i (mem_filter.mp hi).2)) hq

theorem Ltail3_nonneg : ∀ qs : List ℕ, (∀ q∈qs,2≤q) → 0 ≤ Ltail3 qs
  | [],_ => by simp [Ltail3]
  | q::qs,h => by
    rw [Ltail3]
    have hq : (2:ℝ)≤q := by exact_mod_cast h q List.mem_cons_self
    exact add_nonneg (div_nonneg (by norm_num : (0:ℝ)≤1) (pow_nonneg (by linarith) _))
      (mul_nonneg (by positivity) (Ltail3_nonneg qs (fun p hp => h p (List.mem_cons_of_mem _ hp))))

/-- A sorted list of actual primes above lo, even if some are omitted,
    has scalar tail dominated by the interval prime sum. -/
theorem Ltail3_le_Ptail3 :
    ∀ (qs : List ℕ) (lo hi : ℕ), lo ≤ hi → qs.Pairwise (· < ·) →
      (∀ q ∈ qs, q ∈ primesBetween lo hi) → Ltail3 qs ≤ Ptail3 lo hi
  | [],lo,hi,_,_,_ => Ptail3_nonneg lo hi
  | q::qs,lo,hi,_,hs,hmem => by
    have hq := mem_filter.mp (hmem q List.mem_cons_self)
    obtain ⟨hl,hhi⟩ := mem_Ioc.mp hq.1
    obtain ⟨hqs,hs'⟩ := List.pairwise_cons.mp hs
    have hr : ∀ p ∈ qs, p ∈ primesBetween q hi := by
      intro p hp
      have h := mem_filter.mp (hmem p (List.mem_cons_of_mem _ hp))
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqs p hp,(mem_Ioc.mp h.1).2⟩,h.2⟩
    have ih := Ltail3_le_Ptail3 qs q hi hhi hs' hr
    have hpos := Ltail3_nonneg qs (fun p hp => (mem_filter.mp (hr p hp)).2.two_le)
    simp only [Ltail3]
    rw [Ptail3_split lo q hi hl.le hhi]
    exact add_le_add (Ptail3_last lo q hl hq.2)
      (mul_le_mul (Pgrowth3_last lo q hl hq.2) ih hpos (Pgrowth3_nonneg _ _))


end NDCSGeneral
