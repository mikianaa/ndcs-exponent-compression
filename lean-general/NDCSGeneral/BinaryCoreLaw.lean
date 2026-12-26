/- Separate an initial distinguished Bernoulli coordinate from the
   ordinary success count, preserving independence and the exact law. -/
import NDCSGeneral.BinaryCountLaw

namespace NDCSGeneral
open NDCS CertStep GridCert Finset

def prepend (c : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => c
  | i+1 => v i

def shiftVec (v : ℕ → ℝ) : ℕ → ℝ := fun i => v (i+1)

theorem prepend_shift (v : ℕ → ℝ) (c : ℝ) :
    prepend c (shiftVec v) = Function.update v 0 c := by
  funext i
  cases i with
  | zero => simp [prepend,Function.update_self]
  | succ i => simp [prepend,shiftVec,Function.update_of_ne (Nat.succ_ne_zero _)]

theorem shift_update (v : ℕ → ℝ) (K : ℕ) (b : ℝ) :
    shiftVec (Function.update v (K+1) b) =
      Function.update (shiftVec v) K b := by
  funext i
  by_cases h : i=K
  · subst i
    simp [shiftVec,Function.update_self]
  · have h' : i+1 ≠ K+1 := by omega
    simp [shiftVec,Function.update_of_ne h,Function.update_of_ne h']

/-- Factor the first Bernoulli coordinate from the independent expectation.
    The remaining coordinates keep their relative order. -/
theorem binaryEx_shift (a : ℕ → ℝ) :
    ∀ (K : ℕ) (f : (ℕ → ℝ) → ℝ) (v : ℕ → ℝ),
    Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+1) f v =
      ∑ c ∈ range 2, binPt (a 0) c *
        Ex (fun i b => binPt (a (i+1)) b) (fun _ => 2) (fun _ b => (b:ℝ)) K
          (fun w => f (prepend c w)) (shiftVec v)
  | 0,f,v => by
    simp only [Ex,prepend_shift]
  | K+1,f,v => by
    rw [Ex]
    simp_rw [binaryEx_shift a K f]
    simp only [shift_update,Ex,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro b _
    ring

/-- Exact mixture after separating the core coordinate. -/
theorem binaryEx_core_count (a : ℕ → ℝ) (K : ℕ) (g : Bool → ℕ → ℝ) (v : ℕ → ℝ) :
    Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) (K+1)
      (fun w => g (decide (1 ≤ w 0)) (successCount K (shiftVec w))) v =
      (1-a 0) * (∑ j ∈ range (K+1), countLaw (fun i => a (i+1)) K j * g false j) +
      a 0 * (∑ j ∈ range (K+1), countLaw (fun i => a (i+1)) K j * g true j) := by
  rw [binaryEx_shift]
  have hfun (c : ℕ) : (fun w : ℕ → ℝ => g (decide (1 ≤ prepend (c:ℝ) w 0))
      (successCount K (shiftVec (prepend (c:ℝ) w)))) =
      fun w => g (decide (1 ≤ (c:ℝ))) (successCount K w) := by
    funext w
    rfl
  simp_rw [hfun,binaryEx_count]
  conv_lhs =>
    simp only [sum_range_succ',sum_range_zero,zero_add,binPt]
    norm_num
  conv_rhs => rw [sum_range_succ',sum_range_succ']
  ring

/-- Expectations preserve inequalities on binary vectors, provided all
    the initial and replacement coordinates are binary. -/
def BinaryVec (v : ℕ → ℝ) : Prop := ∀ i, v i = 0 ∨ v i = 1

theorem binaryVec_update {v : ℕ → ℝ} (hv : BinaryVec v) (i : ℕ) (b : ℕ) (hb : b < 2) :
    BinaryVec (Function.update v i (b:ℝ)) := by
  intro j
  by_cases h : j=i
  · subst j
    rw [Function.update_self]
    have : b=0 ∨ b=1 := by omega
    rcases this with rfl | rfl <;> simp
  · rw [Function.update_of_ne h]
    exact hv j

theorem binaryEx_mono (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1)
    (f g : (ℕ → ℝ) → ℝ) (hfg : ∀ v, BinaryVec v → f v ≤ g v) :
    ∀ K v, BinaryVec v →
      Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) K f v ≤
      Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) K g v
  | 0,v,hv => hfg v hv
  | K+1,v,hv => by
    simp only [Ex]
    apply sum_le_sum
    intro b hb
    exact mul_le_mul_of_nonneg_left
      (binaryEx_mono a ha f g hfg K _ (binaryVec_update hv K b (mem_range.mp hb)))
      (binPt_nonneg _ (ha K).1 (ha K).2 b)

/-- Linearity for two functions: no probabilistic assumption is needed. -/
theorem binaryEx_add (a : ℕ → ℝ) (f g : (ℕ → ℝ) → ℝ) :
    ∀ K v, Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) K (fun w => f w+g w) v =
      Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) K f v +
      Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) K g v
  | 0,v => rfl
  | K+1,v => by simp only [Ex,binaryEx_add a f g K,mul_add,sum_add_distrib]

/-- For a binary vector, the alignment factor is one exactly when
    every required coordinate has its success bit set. -/
theorem alignInd_binary {ι : Type*} (need : ι → ℕ → Bool) (l : ι)
    (v : ℕ → ℝ) (hv : BinaryVec v) :
    ∀ K, alignInd (binaryDepth need) l K v =
      if ∀ i < K, need l i = true → v i = 1 then 1 else 0
  | 0 => by simp [alignInd]
  | K+1 => by
    rw [alignInd,alignInd_binary need l v hv K]
    have h : (∀ i < K+1, need l i = true → v i = 1) ↔
        (∀ i < K, need l i = true → v i = 1) ∧ (need l K = true → v K = 1) := by
      constructor
      · intro h
        exact ⟨fun i hi => h i (by omega),h K (by omega)⟩
      · rintro ⟨h1,h2⟩ i hi
        by_cases h : i=K
        · subst i; exact h2
        · exact h1 i (by omega)
    simp only [h]
    have hb : ((binaryDepth need l K:ℕ):ℝ) ≤ v K ↔ (need l K = true → v K = 1) := by
      rcases hv K with hv' | hv' <;> cases hn : need l K <;> simp [binaryDepth,hn,hv']
    simp only [hb]
    split_ifs <;> simp_all

theorem binaryEx_smul (a : ℕ → ℝ) (g : (ℕ → ℝ) → ℝ) (c : ℝ) :
    ∀ K v, Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) K (fun w => c*g w) v =
      c*Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) K g v
  | 0,v => rfl
  | K+1,v => by
    simp only [Ex,binaryEx_smul a g c K,mul_sum]
    apply sum_congr rfl
    intro b _
    ring

theorem pos_double (x t : ℝ) : pos (2*x-t) = 2*pos (x-t/2) := by
  unfold pos
  rcases le_total (x-t/2) 0 with h | h
  · rw [max_eq_right (by linarith : 2*x-t ≤ 0),max_eq_right h,mul_zero]
  · rw [max_eq_left (by linarith : 0 ≤ 2*x-t),max_eq_left h]
    ring

end NDCSGeneral
