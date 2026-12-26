/- Inserting additional ordinary Bernoulli stages only increases the
   complete scalar charge. This justifies retaining fictitious ordinary
   coordinates in a numerical upper bound without using them in CRT. -/
import NDCSGeneral.Centre7Numerical

namespace NDCSGeneral
open NDCS Finset GridCert CertStep SquarefreeGrid

noncomputable def pointRowCost (rows : List Row) (t d j : ℕ) : ℝ :=
  (rows.map fun ρ => (ρ.w:ℝ)*rowPhi t d ρ.r ρ.h j).sum

noncomputable def costFrom (rows : List Row) : List Stage → ℕ → ℝ
  | [],_ => 0
  | (t,d)::ss,j => pointRowCost rows t d j+
      (1-2/(d:ℝ))*costFrom rows ss j+(2/(d:ℝ))*costFrom rows ss (j+1)

theorem pointRowCost_nonneg (rows : List Row) (t d j : ℕ) :
    0≤pointRowCost rows t d j := by
  induction rows with
  | nil => simp [pointRowCost]
  | cons ρ rs ih =>
    change 0≤(ρ.w:ℝ)*rowPhi t d ρ.r ρ.h j+pointRowCost rs t d j
    unfold rowPhi NDCS.pos
    positivity

theorem pointRowCost_mono (rows : List Row) (t d : ℕ) {j k : ℕ} (hjk : j≤k) :
    pointRowCost rows t d j≤pointRowCost rows t d k := by
  induction rows with
  | nil => simp [pointRowCost]
  | cons ρ rs ih =>
    change (ρ.w:ℝ)*rowPhi t d ρ.r ρ.h j+pointRowCost rs t d j≤
      (ρ.w:ℝ)*rowPhi t d ρ.r ρ.h k+pointRowCost rs t d k
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ih
    unfold rowPhi NDCS.pos
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply max_le_max _ le_rfl
    have hpow : (2:ℝ)^j≤2^k := pow_le_pow_right₀ (by norm_num) hjk
    nlinarith [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg ρ.h)]

theorem costFrom_nonneg (rows : List Row) :
    ∀ ss : List Stage, (∀ s∈ss, 2≤s.2) → ∀ j, 0≤costFrom rows ss j
  | [],_,_ => by simp [costFrom]
  | (t,d)::ss,hd,j => by
    have h2 := hd (t,d) List.mem_cons_self
    have hdR : (2:ℝ)≤d := by exact_mod_cast h2
    have hq : (0:ℝ)<d := by linarith
    have ha : (2:ℝ)/d≤1 := (div_le_one hq).mpr hdR
    have hs : ∀ s∈ss, 2≤s.2 := fun s hs => hd s (List.mem_cons_of_mem _ hs)
    simp only [costFrom]
    exact add_nonneg (add_nonneg (pointRowCost_nonneg rows t d j)
      (mul_nonneg (by linarith) (costFrom_nonneg rows ss hs j)))
      (mul_nonneg (by positivity) (costFrom_nonneg rows ss hs (j+1)))

theorem costFrom_mono (rows : List Row) :
    ∀ ss : List Stage, (∀ s∈ss, 2≤s.2) → ∀ j k, j≤k → costFrom rows ss j≤costFrom rows ss k
  | [],_,_,_,_ => by simp [costFrom]
  | (t,d)::ss,hd,j,k,hjk => by
    have h2 := hd (t,d) List.mem_cons_self
    have hdR : (2:ℝ)≤d := by exact_mod_cast h2
    have hq : (0:ℝ)<d := by linarith
    have ha : (2:ℝ)/d≤1 := (div_le_one hq).mpr hdR
    have hs : ∀ s∈ss, 2≤s.2 := fun s hs => hd s (List.mem_cons_of_mem _ hs)
    simp only [costFrom]
    exact add_le_add (add_le_add (pointRowCost_mono rows t d hjk)
      (mul_le_mul_of_nonneg_left (costFrom_mono rows ss hs j k hjk) (by linarith)))
      (mul_le_mul_of_nonneg_left (costFrom_mono rows ss hs (j+1) (k+1) (by omega)) (by positivity))

theorem costFrom_insert_head (rows : List Row) (s : Stage) (ss : List Stage)
    (hd : ∀ p∈s::ss, 2≤p.2) (j : ℕ) :
    costFrom rows ss j≤costFrom rows (s::ss) j := by
  obtain ⟨t,d⟩ := s
  have h2 := hd (t,d) List.mem_cons_self
  have hs : ∀ s∈ss, 2≤s.2 := fun s hs => hd s (List.mem_cons_of_mem _ hs)
  have hh := costFrom_mono rows ss hs j (j+1) (by omega)
  have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0≤(2:ℝ)/d)
  have hn := pointRowCost_nonneg rows t d j
  simp only [costFrom]
  linarith

theorem costFrom_sublist (rows : List Row) {xs ys : List Stage} (h : xs.Sublist ys)
    (hd : ∀ s∈ys, 2≤s.2) : ∀ j, costFrom rows xs j≤costFrom rows ys j := by
  induction h with
  | slnil => intro j; rfl
  | @cons l₁ l₂ s h ih =>
    intro j
    have hs : ∀ p∈l₂, 2≤p.2 := fun p hp => hd p (List.mem_cons_of_mem _ hp)
    exact (ih hs j).trans (costFrom_insert_head rows s _ hd j)
  | @cons_cons l₁ l₂ s h ih =>
    intro j
    obtain ⟨t,d⟩ := s
    have hs : ∀ p∈l₂, 2≤p.2 := fun p hp => hd p (List.mem_cons_of_mem _ hp)
    have h2 := hd (t,d) List.mem_cons_self
    have hdR : (2:ℝ)≤d := by exact_mod_cast h2
    have ha : (2:ℝ)/d≤1 := (div_le_one (by linarith : (0:ℝ)<d)).mpr hdR
    simp only [costFrom]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih hs j) (by linarith)))
      (mul_le_mul_of_nonneg_left (ih hs (j+1)) (by positivity))

theorem rowsExactOn_point (rows : List Row) (t d M : ℕ) (v : ℕ → ℝ) :
    rowsExactOn rows t d (range M) v = ∑ j∈range M, v j*pointRowCost rows t d j := by
  induction rows with
  | nil => simp [rowsExactOn,pointRowCost]
  | cons ρ rs ih =>
    change (ρ.w:ℝ)*(∑ j∈range M, v j*rowPhi t d ρ.r ρ.h j)+
      rowsExactOn rs t d (range M) v = _
    rw [ih,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    change _ = v j*((ρ.w:ℝ)*rowPhi t d ρ.r ρ.h j+pointRowCost rs t d j)
    ring

theorem exactRun_costFrom (rows : List Row) (M : ℕ) :
    ∀ (ss : List Stage) (n : ℕ) (v : ℕ → ℝ),
      n+ss.length<M → (∀ j, n<j → v j=0) →
      exactRun rows M ss v = ∑ j∈range (n+1), v j*costFrom rows ss j
  | [],_,_,_,_ => by simp [exactRun,costFrom]
  | (t,d)::ss,n,v,hM,hv => by
    have hv' : ∀ j, n+1<j → conv (binPt ((2:ℝ)/d)) v j=0 :=
      fun j hj => conv_bin_support _ _ _ hv j hj
    have hn : n+1+ss.length<M := by simp only [List.length_cons] at hM; omega
    have ih := exactRun_costFrom rows M ss (n+1) _ hn hv'
    simp only [exactRun,costFrom]
    rw [ih,rowsExactOn_point]
    have he : ∑ j∈range M, v j*pointRowCost rows t d j =
        ∑ j∈range (n+1), v j*pointRowCost rows t d j := by
      symm
      apply sum_subset (range_mono (by omega : n+1≤M))
      intro j hj hn
      have hn' : n<j := by simp only [mem_range] at hn; omega
      rw [hv j hn',zero_mul]
    rw [he]
    have hconv : ∑ j∈range (n+1+1), conv (binPt ((2:ℝ)/d)) v j*costFrom rows ss j =
        ∑ j∈range (n+1), v j*((1-2/(d:ℝ))*costFrom rows ss j+(2/(d:ℝ))*costFrom rows ss (j+1)) := by
      simp only [conv_bin,add_mul]
      rw [sum_add_distrib]
      simp only [mul_add,sum_add_distrib]
      have h1 : ∑ j∈range (n+1+1), (1-2/(d:ℝ))*v j*costFrom rows ss j =
          ∑ j∈range (n+1), v j*((1-2/(d:ℝ))*costFrom rows ss j) := by
        rw [sum_range_succ,hv (n+1) (by omega)]
        simp only [mul_zero,zero_mul,add_zero]
        apply sum_congr rfl
        intro j _
        ring
      have h2 : ∑ j∈range (n+1+1), (2/(d:ℝ))*prevR v j*costFrom rows ss j =
          ∑ j∈range (n+1), v j*((2/(d:ℝ))*costFrom rows ss (j+1)) := by
        rw [sum_range_succ']
        simp only [prevR,mul_zero,zero_mul,add_zero]
        apply sum_congr rfl
        intro j _
        ring
      rw [h1,h2]
    rw [hconv,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring

theorem exactRun_full_costFrom (rows : List Row) (ss : List Stage) :
    exactRun rows (ss.length+1) ss delta0=costFrom rows ss 0 := by
  rw [exactRun_costFrom rows _ ss 0 delta0 (by omega) (by intro j hj; simp [delta0,ne_of_gt hj])]
  simp [delta0]

theorem exactRun_full_sublist (rows : List Row) {xs ys : List Stage} (h : xs.Sublist ys)
    (hd : ∀ s∈ys, 2≤s.2) :
    exactRun rows (xs.length+1) xs delta0≤exactRun rows (ys.length+1) ys delta0 := by
  rw [exactRun_full_costFrom,exactRun_full_costFrom]
  exact costFrom_sublist rows h hd 0

end NDCSGeneral
