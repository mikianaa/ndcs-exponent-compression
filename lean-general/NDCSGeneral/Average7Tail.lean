/- A certified coarser continuation for average7. The manuscript uses a
   third-moment/finite-prefix continuation; this alternative uses a
   second moment and verified dyadic prime counts. -/
import NDCSGeneral.SecondMomentTail
import NDCSGeneral.TailBlockCounts

namespace NDCSGeneral
open NDCS Finset Real

noncomputable def Pgrowth (lo hi : ℕ) : ℝ :=
  ∏ p ∈ primesBetween lo hi, (1+6/(p:ℝ))

noncomputable def Ptail (lo hi : ℕ) : ℝ :=
  ∑ q ∈ primesBetween lo hi, Pgrowth lo (q-1) / ((q:ℝ)-1)^2

theorem Pgrowth_nonneg (lo hi : ℕ) : 0 ≤ Pgrowth lo hi :=
  prod_nonneg (fun p _ => by positivity)

theorem Ptail_nonneg (lo hi : ℕ) : 0 ≤ Ptail lo hi :=
  sum_nonneg (fun q _ => div_nonneg (Pgrowth_nonneg _ _) (by positivity))

theorem primesBetween_split (lo mid hi : ℕ) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) :
    primesBetween lo hi = primesBetween lo mid ∪ primesBetween mid hi := by
  ext p
  simp only [primesBetween, mem_filter,mem_Ioc,mem_union]
  constructor
  · rintro ⟨⟨hl,hh⟩,hp⟩
    by_cases h : p ≤ mid
    · exact Or.inl ⟨⟨hl,h⟩,hp⟩
    · exact Or.inr ⟨⟨by omega,hh⟩,hp⟩
  · rintro (⟨⟨hl,hm⟩,hp⟩ | ⟨⟨hm,hh⟩,hp⟩)
    · exact ⟨⟨hl,by omega⟩,hp⟩
    · exact ⟨⟨by omega,hh⟩,hp⟩

theorem primesBetween_disjoint (lo mid hi : ℕ) :
    Disjoint (primesBetween lo mid) (primesBetween mid hi) := by
  apply disjoint_left.mpr
  intro p h₁ h₂
  have a := (mem_Ioc.mp (mem_filter.mp h₁).1).2
  have b := (mem_Ioc.mp (mem_filter.mp h₂).1).1
  omega

theorem Pgrowth_split (lo mid hi : ℕ) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) :
    Pgrowth lo hi = Pgrowth lo mid * Pgrowth mid hi := by
  unfold Pgrowth
  rw [primesBetween_split lo mid hi h₁ h₂,prod_union (primesBetween_disjoint _ _ _)]

theorem Ptail_split (lo mid hi : ℕ) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) :
    Ptail lo hi = Ptail lo mid + Pgrowth lo mid * Ptail mid hi := by
  unfold Ptail
  rw [primesBetween_split lo mid hi h₁ h₂,sum_union (primesBetween_disjoint _ _ _),mul_sum]
  congr 1
  apply sum_congr rfl
  intro q hq
  have h := (mem_Ioc.mp (mem_filter.mp hq).1).1
  rw [Pgrowth_split lo mid (q-1) h₁ (by omega)]
  ring

theorem Ptail_mono (lo : ℕ) {hi hi' : ℕ} (h : hi ≤ hi') :
    Ptail lo hi ≤ Ptail lo hi' := by
  unfold Ptail
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hh := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hh.1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans h⟩,hh.2⟩
  · intro q _ _
    exact div_nonneg (Pgrowth_nonneg _ _) (by positivity)

/-- The cardinality and exponential bounds jointly control a block. -/
theorem Pblock (lo hi N : ℕ) (hlo : 0 < lo) (hc : (primesBetween lo hi).card ≤ N)
    (F : ℝ) (hF : Real.exp (6*(N:ℝ)/lo) ≤ F) :
    Pgrowth lo hi ≤ F ∧ Ptail lo hi ≤ F*N/(lo:ℝ)^2 := by
  have hS : ∀ p ∈ primesBetween lo hi, lo < p := fun p hp =>
    (mem_Ioc.mp (mem_filter.mp hp).1).1
  refine ⟨(growth_block_upper _ lo N hlo hS hc).trans hF, ?_⟩
  have h := block_cost_second (primesBetween lo hi) lo N hlo hS hc 1 1 F
    (by norm_num) (by norm_num) hF
  unfold Ptail
  calc ∑ q ∈ primesBetween lo hi, Pgrowth lo (q-1) / ((q:ℝ)-1)^2 =
      ∑ q ∈ primesBetween lo hi, 1*1*(∏ p ∈ (primesBetween lo hi).filter (· < q), (1+6/(p:ℝ))) / ((q:ℝ)-1)^2 := by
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
        simp only [Pgrowth,heq,one_mul]
    _ ≤ F*N/(lo:ℝ)^2 := by simpa only [one_mul] using h

/-- Apply the geometric block estimate beyond 2^21. -/
theorem Ptail_after_21 (m : ℕ) :
    Ptail (2^21) (2^m) ≤
      (2:ℝ)^22/21*(91/50)/(4:ℝ)^21/(1-9/10) := by
  obtain ⟨_,_,_,_,_,_,h21,h22⟩ := average7_exp_bounds
  have hr : exp (2*6/((21:ℕ)+1):ℝ)/2 < 1 := by
    norm_num at h22 ⊢
    linarith
  have h := tail2_le_blocks 6 (by norm_num) 21 m (by decide)
  have h' := sum_blockTerm2_le 6 (by norm_num) 21 m (by decide) hr
  have hsum := h.trans h'
  have heq : Ptail (2^21) (2^m) =
      ∑ q ∈ (Ioc (2^21) (2^m)).filter Nat.Prime, growth 6 21 q / ((q:ℝ)-1)^2 := by
    unfold Ptail primesBetween
    apply sum_congr rfl
    intro q hq
    have hq0 : 2^21 < q := (mem_Ioc.mp (mem_filter.mp hq).1).1
    have he : (Ioc (2^21) (q-1)).filter Nat.Prime = (Ioo (2^21) q).filter Nat.Prime := by
      ext p
      simp only [mem_filter,mem_Ioc,mem_Ioo]
      have hpq : 0 < q := by omega
      constructor
      · rintro ⟨⟨h1,h2⟩,h3⟩
        exact ⟨⟨h1,by omega⟩,h3⟩
      · rintro ⟨⟨h1,h2⟩,h3⟩
        exact ⟨⟨h1,by omega⟩,h3⟩
    rw [Pgrowth,primesBetween,growth,he]
  rw [heq]
  have hterm : blockTerm2 6 21 21 ≤ (2:ℝ)^22/21*(91/50)/(4:ℝ)^21 := by
    unfold blockTerm2 expo
    rw [Icc_self,sum_singleton]
    norm_num at h21 ⊢
    linarith
  have hden : (0:ℝ) < 1-exp (2*6/((21:ℕ)+1):ℝ)/2 := by linarith
  have hden' : (1:ℝ)-9/10 ≤ 1-exp (2*6/((21:ℕ)+1):ℝ)/2 := by
    norm_num at h22 ⊢
    linarith
  have hn : (0:ℝ) ≤ (2:ℝ)^22/21*(91/50)/(4:ℝ)^21 := by positivity
  refine hsum.trans ?_
  refine (div_le_div_of_nonneg_right hterm hden.le).trans ?_
  exact div_le_div_of_nonneg_left hn (by norm_num) hden'

/-- Compose independent block upper bounds with the exact growth split. -/
theorem Ptail_join_le (lo mid hi : ℕ) (hl : lo ≤ mid) (hh : mid ≤ hi)
    (A F B : ℝ) (hA : Ptail lo mid ≤ A) (hF : Pgrowth lo mid ≤ F)
    (hB : Ptail mid hi ≤ B) :
    Ptail lo hi ≤ A+F*B := by
  rw [Ptail_split lo mid hi hl hh]
  exact add_le_add hA (mul_le_mul hF hB (Ptail_nonneg _ _) ((Pgrowth_nonneg _ _).trans hF))

/-- Sum of the coarser second-moment tail through any dyadic cutoff,
    using the weighted second moment 5 and prefix moment bound 1600. -/
theorem average7_tail_lt (m : ℕ) (hm : 21 ≤ m) :
    8000 * Ptail 48611 (2^m) < (19:ℝ)/100 := by
  obtain ⟨e0,e1,e2,e3,e4,e5,_,_⟩ := average7_exp_bounds
  have b0 := Pblock 48611 65536 1550 (by decide) partialBlock_card (5/4) (by norm_num at e0 ⊢; exact e0)
  have b1 := Pblock 65536 131072 5800 (by decide) block16_card (7/4) (by norm_num at e1 ⊢; exact e1)
  have b2 := Pblock 131072 262144 10800 (by decide) block17_card (17/10) (by norm_num at e2 ⊢; exact e2)
  have b3 := Pblock 262144 524288 20400 (by decide) block18_card (33/20) (by norm_num at e3 ⊢; exact e3)
  have b4 := Pblock 524288 1048576 39000 (by decide) block19_card (8/5) (by norm_num at e4 ⊢; exact e4)
  have b5 := Pblock 1048576 2097152 74000 (by decide) block20_card (31/20) (by norm_num at e5 ⊢; exact e5)
  have hhi : 2097152 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm
  have last := Ptail_after_21 m
  have h5 := Ptail_join_le 1048576 2097152 (2^m) (by decide) hhi _ _ _ b5.2 b5.1 last
  have h4 := Ptail_join_le 524288 1048576 (2^m) (by decide) (by omega) _ _ _ b4.2 b4.1 h5
  have h3 := Ptail_join_le 262144 524288 (2^m) (by decide) (by omega) _ _ _ b3.2 b3.1 h4
  have h2 := Ptail_join_le 131072 262144 (2^m) (by decide) (by omega) _ _ _ b2.2 b2.1 h3
  have h1 := Ptail_join_le 65536 131072 (2^m) (by decide) (by omega) _ _ _ b1.2 b1.1 h2
  have h0 := Ptail_join_le 48611 65536 (2^m) (by decide) (by omega) _ _ _ b0.2 b0.1 h1
  norm_num at h0 ⊢
  linarith

theorem average7_tail_any (hi : ℕ) :
    8000 * Ptail 48611 hi < (19:ℝ)/100 := by
  have h0 : hi < 2^hi := Nat.lt_pow_self (by decide)
  have hh : hi ≤ 2^(max 21 hi) := h0.le.trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_max_right _ _))
  exact (mul_le_mul_of_nonneg_left (Ptail_mono 48611 hh) (by norm_num)).trans_lt
    (average7_tail_lt _ (le_max_left _ _))

end NDCSGeneral
