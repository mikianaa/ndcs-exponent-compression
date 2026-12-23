import NDCS.ListCentreCoupling

namespace NDCS.GridCase
open Finset
set_option maxHeartbeats 3000000

def omitLaw (π : ℕ→ℕ→ℝ) (c i b : ℕ) : ℝ := if i=c then 1 else π i b
def omitB (B : ℕ→ℕ) (c i : ℕ) : ℕ := if i=c then 1 else B i
def fixVal (val : ℕ→ℕ→ℝ) (c : ℕ) (x : ℝ) (i b : ℕ) : ℝ := if i=c then x else val i b

theorem Ex_congr_below (π π' : ℕ→ℕ→ℝ) (B B' : ℕ→ℕ) (val val' : ℕ→ℕ→ℝ) (k : ℕ)
    (hπ : ∀ i<k,π i=π' i) (hB : ∀ i<k,B i=B' i) (hv : ∀ i<k,val i=val' i)
    (f : (ℕ→ℝ)→ℝ) (v : ℕ→ℝ) :
    Ex π B val k f v=Ex π' B' val' k f v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [Ex]
    rw [hπ k (by omega),hB k (by omega),hv k (by omega)]
    apply sum_congr rfl
    intro b _
    rw [ih (fun i hi=>hπ i (by omega)) (fun i hi=>hB i (by omega)) (fun i hi=>hv i (by omega))]

/-- Integrate one selected coordinate last, keeping all others independent. -/
theorem Ex_split_coord (π : ℕ→ℕ→ℝ) (B : ℕ→ℕ) (val : ℕ→ℕ→ℝ) (c k : ℕ)
    (hc : c<k) (f : (ℕ→ℝ)→ℝ) (v : ℕ→ℝ) :
    Ex π B val k f v =
      ∑ b∈range (B c),π c b*Ex (omitLaw π c) (omitB B c) (fixVal val c (val c b)) k f v := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    by_cases hck : c=k
    · subst c
      simp only [Ex,omitLaw,omitB,fixVal,if_true,range_one,sum_singleton,one_mul]
      apply sum_congr rfl
      intro b _
      congr 1
      apply Ex_congr_below π (omitLaw π k) B (omitB B k) val (fixVal val k (val k b)) k
      · intro i hi; funext b; simp [omitLaw,show i≠k by omega]
      · intro i hi; simp [omitB,show i≠k by omega]
      · intro i hi; funext b; simp [fixVal,show i≠k by omega]
    · have hc' : c<k := by omega
      simp only [Ex,omitLaw,omitB,fixVal,if_neg (Ne.symm hck)]
      simp_rw [ih hc',mul_sum]
      rw [sum_comm (s:=range (B k))]
      apply sum_congr rfl
      intro z hz
      apply sum_congr rfl
      intro b hb
      ring

theorem Ex_fix_congr (π : ℕ→ℕ→ℝ) (B : ℕ→ℕ) (val : ℕ→ℕ→ℝ) (c k : ℕ) (x : ℝ)
    (hc : c<k) (f : (ℕ→ℝ)→ℝ) (v : ℕ→ℝ) :
    Ex (omitLaw π c) (omitB B c) (fixVal val c x) k f v =
      Ex (omitLaw π c) (omitB B c) (fixVal val c 1) k (fun v=>f (Function.update v c x)) v := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    by_cases he : c=k
    · subst c
      simp only [Ex,omitLaw,omitB,fixVal,if_true,range_one,sum_singleton,one_mul]
      have h1 := Ex_update (omitLaw π k) (omitB B k) (fixVal val k x) f k x k le_rfl v
      rw [h1]
      have h2 := Ex_update (omitLaw π k) (omitB B k) (fixVal val k 1) (fun v=>f (Function.update v k x)) k 1 k le_rfl v
      rw [h2]
      simp only [Function.update_idem]
      exact Ex_congr_below _ _ _ _ _ _ k (by intros; rfl) (by intros; rfl)
        (fun i hi=>by funext b; simp [fixVal,show i≠k by omega]) _ _
    · have hc' : c<k := by omega
      simp only [Ex,omitLaw,omitB,fixVal,if_neg (Ne.symm he)]
      apply sum_congr rfl
      intro b _
      rw [ih hc']

end NDCS.GridCase

