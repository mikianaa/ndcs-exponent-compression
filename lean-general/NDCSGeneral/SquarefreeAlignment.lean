/- Squarefree specialization of the pinned upstream multi-coordinate
   alignment theorem. No disjointness hypothesis is needed. -/
import NDCS.AlignChain
import NDCS.CertStep
import NDCSGeneral.BinaryAlignment

namespace NDCSGeneral
open NDCS Finset CertStep

/-- Tail of a Bernoulli random variable. -/
def binaryTail (a : ℕ → ℝ) (i b : ℕ) : ℝ :=
  if b=0 then 1 else if b=1 then a i else 0

/-- At each coordinate the cylinder either fixes a single digit (depth 1)
    or has no constraint (depth 0). -/
def binaryDepth {ι : Type*} (need : ι → ℕ → Bool) (l : ι) (i : ℕ) : ℕ :=
  if need l i then 1 else 0

theorem binaryTail_anti (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (i : ℕ) :
    Antitone (binaryTail a i) := by
  intro b c h
  unfold binaryTail
  split_ifs <;> first | omega | linarith [(ha i).1,(ha i).2]

theorem binaryTail_nonneg (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (i b : ℕ) :
    0 ≤ binaryTail a i b := by
  unfold binaryTail
  split_ifs <;> linarith [(ha i).1]

/-- The tail-difference law actually is the Bernoulli point-mass law. -/
theorem binaryTail_law (a : ℕ → ℝ) (i b : ℕ) :
    lawX (binaryTail a) i b = binPt (a i) b := by
  unfold lawX binaryTail binPt
  by_cases hb : b=0
  · subst b; simp
  · by_cases hb1 : b=1
    · subst b; simp
    · have hn : b+1 ≠ 0 := by omega
      have hn' : b+1 ≠ 1 := by omega
      simp [hb,hb1,hn,hn']

/-- For a required digit with ≤1 choice use the atom bound; for an
    unrestricted coordinate use only total probability one. -/
theorem binary_digit_mass {Y : Type*} [Fintype Y] [DecidableEq Y]
    (μ : Y → ℝ) (a : ℝ) (hμ0 : ∀ y, 0 ≤ μ y)
    (hμ1 : ∑ y, μ y = 1) (hμa : ∀ y, μ y ≤ a)
    (A : Finset Y) (need : Bool) (hneed : need = true → A.card ≤ 1) (ha : 0 ≤ a) :
    ∑ y ∈ A, μ y ≤ (if need then a else 1) := by
  cases need with
  | false =>
    simp only [Bool.false_eq_true,if_false]
    rw [← hμ1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hμ0 y)
  | true =>
    simp only [if_true]
    calc ∑ y ∈ A, μ y ≤ ∑ _y ∈ A, a := sum_le_sum (fun y _ => hμa y)
      _ = (A.card:ℝ)*a := by rw [sum_const,nsmul_eq_mul]
      _ ≤ 1*a := mul_le_mul_of_nonneg_right (by exact_mod_cast hneed rfl) ha
      _ = a := one_mul a

section chain
variable {Ω₀ : Type} [Fintype Ω₀] {Y : ℕ → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)]
variable {ι : Type*}

/-- All preceding coordinates can be aligned to independent Bernoulli
    indicators using the verified upstream alignment_chain and rep_eq_Ex. -/
theorem squarefree_alignment_chain
    (m : (k : ℕ) → Space Ω₀ Y k → ℝ)
    (κ : (k : ℕ) → Space Ω₀ Y k → Y k → ℝ)
    (a : ℕ → ℝ) (s : Finset ι) (core : ι → Ω₀ → ℝ)
    (A : ι → (i : ℕ) → Finset (Y i)) (need : ι → ℕ → Bool)
    (c : ℝ) (hm0 : ∀ x, 0 ≤ m 0 x)
    (hm : ∀ k x y, m (k+1) (x,y) = m k x * κ k x y)
    (hκ0 : ∀ k x y, 0 ≤ κ k x y) (hκ1 : ∀ k x, ∑ y, κ k x y = 1)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hκa : ∀ k x y, κ k x y ≤ a k)
    (hcore : ∀ l x, 0 ≤ core l x)
    (hA : ∀ l ∈ s, ∀ i, need l i = true → (A l i).card ≤ 1)
    (K : ℕ) {τ : Type} (T : Finset τ) (ν : τ → ℝ) (W : τ → ι → ℝ)
    (hν : ∀ j ∈ T, 0 ≤ ν j) (hW : ∀ j ∈ T, ∀ l ∈ s, 0 ≤ W j l)
    (v₀ : ℕ → ℝ) :
    ∑ x, m K x * ∑ j ∈ T, ν j * pos (∑ l ∈ s, W j l * cyl (core l) (A l) K x - c)
      ≤ ∑ x, m 0 x * ∑ j ∈ T, ν j *
        Ex (fun i b => binPt (a i) b) (fun _ => 2) (fun _ b => (b:ℝ)) K
          (fun v => pos (∑ l ∈ s, W j l * alignInd (binaryDepth need) l K v * core l x - c)) v₀ := by
  have hmass : ∀ l ∈ s, ∀ i x, ∑ y ∈ A l i, κ i x y ≤ binaryTail a i (binaryDepth need l i) := by
    intro l hl i x
    have h := binary_digit_mass (κ i x) (a i) (hκ0 i x) (hκ1 i x) (hκa i x)
      (A l i) (need l i) (hA l hl i) (ha i).1
    cases hn : need l i <;> simpa [binaryTail,binaryDepth,hn] using h
  have h := alignment_chain m κ (binaryTail a) (fun _ => 2) s core A (binaryDepth need) c
    hm0 hm hκ0 hκ1 (binaryTail_anti a ha) (binaryTail_nonneg a ha)
    (by intro i; simp [binaryTail]) (by intro i; simp [binaryTail]) hcore hmass K T ν W hν hW
  have hrep := rep_eq_Ex (m 0) (binaryTail a) (fun _ => 2) s core (binaryDepth need) c m rfl v₀ K T ν W
  have heq : lawX (binaryTail a) = fun i b => binPt (a i) b := by
    funext i b
    exact binaryTail_law a i b
  rw [heq] at hrep
  exact h.trans_eq hrep

end chain
end NDCSGeneral
