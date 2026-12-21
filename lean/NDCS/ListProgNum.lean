/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Section 6.1: a kernel-evaluable table of the list counts `number`

The dynamic program of Section 6 (`no_singleton` in `verification/experiments/verify_general.py`)
evaluates the list count

  `number(rule, ac, ab, xc, xb, j) = 2^(j+ac+ab) + 3 ∑_{u ≤ ac} ∑_{v ≤ ab} C(ab,v) ∑_{i ≤ j} C(j,i) R(u+xc, v+xb, 1+u+v+i)`

(`NDCS.numberNat` of `NDCS/ListCount.lean`) for `ac ≤ 1`, `ab ≤ 3`, the three current roles and all
`j < L` (`L = 45`). Evaluating `numberNat` directly in the kernel is hopeless (`Nat.choose j i` by its
recursive definition is exponential). This file computes the inner binomial sums by the binomial
transform `V_{j+1}(m) = V_j(m) + V_j(m+1)`, `V_0 = F`, which gives `V_j(m) = ∑_{i ≤ j} C(j,i) F(m+i)`
(`vrow_getD`, by Pascal's rule `NDCS.sum_choose_succ`), and proves:

* `numTab_spec`: the entries of the table `numTab kind L` (indexed by `idx ac ab r`, `r = 0, 1, 2`
  for an ordinary prime, a centre, a leaf at the current stage) are exactly the values `numberNat`.

All lists are rebuilt strictly (`forceList`), so the kernel computes each row once. The table is used
by `NDCS/ListProg.lean`.
-/
import NDCS.ListCount
import NDCS.CertStep

namespace NDCS

namespace ListProg

open Finset

/-! ### Strict lists -/

theorem getD_eq_get {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Passes the list to `k` after forcing every element (kernel evaluation strategy only). -/
def forceList {β : Sort _} : List ℕ → (List ℕ → β) → β
  | [], k => k []
  | a :: as, k => CertStep.force a fun a' => forceList as fun as' => k (a' :: as')

theorem forceList_eq {β : Sort _} : ∀ (l : List ℕ) (k : List ℕ → β), forceList l k = k l
  | [], _ => rfl
  | a :: as, k => by
    simp only [forceList, CertStep.force_eq]
    rw [forceList_eq as]

/-! ### The binomial transform -/

/-- `vnext l = [l₀ + l₁, l₁ + l₂, …]`. -/
def vnext (l : List ℕ) : List ℕ := List.zipWith (· + ·) l l.tail

theorem vnext_cons₂ (a b : ℕ) (l : List ℕ) : vnext (a :: b :: l) = (a + b) :: vnext (b :: l) := rfl

theorem vnext_length (l : List ℕ) : (vnext l).length = l.length - 1 := by
  simp [vnext]

theorem vnext_getD : ∀ (l : List ℕ) (m : ℕ), m + 1 < l.length →
    (vnext l).getD m 0 = l.getD m 0 + l.getD (m + 1) 0
  | [], m, h => by simp at h
  | [a], m, h => by simp at h
  | a :: b :: l, 0, _ => by simp [vnext_cons₂]
  | a :: b :: l, m + 1, h => by
    rw [vnext_cons₂]
    simp only [List.getD_cons_succ]
    exact vnext_getD (b :: l) m (by simp at h ⊢; omega)

/-- `V_j` as a list over `m < M - j`. -/
def vrow (F : ℕ → ℕ) (M : ℕ) : ℕ → List ℕ
  | 0 => (List.range M).map F
  | j + 1 => vnext (vrow F M j)

theorem vrow_length (F : ℕ → ℕ) (M : ℕ) : ∀ j, (vrow F M j).length = M - j
  | 0 => by simp [vrow]
  | j + 1 => by rw [vrow, vnext_length, vrow_length F M j]; omega

/-- **The binomial transform.** `V_j(m) = ∑_{i ≤ j} C(j,i) F(m+i)`. -/
theorem vrow_getD (F : ℕ → ℕ) (M : ℕ) : ∀ (j m : ℕ), m + j < M →
    (vrow F M j).getD m 0 = ∑ i ∈ range (j + 1), j.choose i * F (m + i)
  | 0, m, h => by
    simp only [vrow, zero_add, range_one, sum_singleton, Nat.choose_self, one_mul, add_zero]
    rw [getD_eq_get _ _ _ (by simp; omega)]
    simp
  | j + 1, m, h => by
    rw [vrow, vnext_getD _ _ (by rw [vrow_length]; omega), vrow_getD F M j m (by omega),
      vrow_getD F M j (m + 1) (by omega), sum_choose_succ j (fun i => F (m + i))]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show m + 1 + i = m + (i + 1) by omega]

/-- The rows `V_{j₀}, …, V_{j₀+n-1}`, each built strictly. -/
def vrowsGo (l : List ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | n + 1 => l :: forceList (vnext l) fun l' => vrowsGo l' n

theorem vrowsGo_getD (F : ℕ → ℕ) (M : ℕ) : ∀ (n j₀ i : ℕ), i < n →
    (vrowsGo (vrow F M j₀) n).getD i [] = vrow F M (j₀ + i)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j₀, 0, _ => by simp [vrowsGo]
  | n + 1, j₀, i + 1, h => by
    simp only [vrowsGo, forceList_eq, List.getD_cons_succ]
    rw [show vnext (vrow F M j₀) = vrow F M (j₀ + 1) from rfl,
      vrowsGo_getD F M n (j₀ + 1) i (by omega)]
    congr 1; omega

/-- The rows `V_0, …, V_{n-1}` for the function `F` on `m < M`. -/
def vrows (F : ℕ → ℕ) (M n : ℕ) : List (List ℕ) :=
  forceList ((List.range M).map F) fun l => vrowsGo l n

theorem vrows_getD (F : ℕ → ℕ) (M n j m : ℕ) (hj : j < n) (hm : m + j < M) :
    ((vrows F M n).getD j []).getD m 0 = ∑ i ∈ range (j + 1), j.choose i * F (m + i) := by
  unfold vrows
  rw [forceList_eq, show (List.range M).map F = vrow F M 0 from rfl, vrowsGo_getD F M n 0 j hj,
    zero_add, vrow_getD F M j m hm]

/-! ### The table -/

/-- The indicator `R(c', b', ·)` as a function of the size. -/
def permF (k : RuleKind) (c b : ℕ) (m : ℕ) : ℕ := if permitsNum k c b m then 1 else 0

/-- The rows for all `c' ≤ 2`, `b' ≤ 4`, at index `c' * 5 + b'`. -/
def rowTab (k : RuleKind) (M n : ℕ) : List (List (List ℕ)) :=
  (List.range 15).map fun i => vrows (permF k (i / 5) (i % 5)) M n

theorem rowTab_getD (k : RuleKind) (M n c b : ℕ) (hc : c ≤ 2) (hb : b ≤ 4) :
    (rowTab k M n).getD (c * 5 + b) [] = vrows (permF k c b) M n := by
  unfold rowTab
  rw [getD_eq_get _ _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]
  congr 2 <;> omega

/-- List sums over `List.range` are `Finset` sums. -/
theorem list_sum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n, sum_range_succ]
    simp

/-- The current role: `r = 0` ordinary, `r = 1` centre, `r = 2` leaf. -/
def xOf (r : ℕ) : ℕ := if r = 1 then 1 else 0

def yOf (r : ℕ) : ℕ := if r = 2 then 1 else 0

/-- One entry `number(kind, ac, ab, x, y, j)` read from the rows. -/
def numEntry (RT : List (List (List ℕ))) (ac ab x y j : ℕ) : ℕ :=
  2 ^ (j + ac + ab) + 3 * ((List.range (ac + 1)).map fun u => ((List.range (ab + 1)).map fun v =>
    ab.choose v * ((RT.getD ((u + x) * 5 + (v + y)) []).getD j []).getD (1 + u + v) 0).sum).sum

theorem numEntry_eq (k : RuleKind) (L ac ab x y j : ℕ) (hac : ac ≤ 1) (hab : ab ≤ 3) (hx : x ≤ 1)
    (hy : y ≤ 1) (hj : j < L) :
    numEntry (rowTab k (L + 5) L) ac ab x y j = numberNat k ac ab x y j := by
  unfold numEntry numberNat
  rw [list_sum_range]
  congr 2
  apply sum_congr rfl
  intro u hu
  rw [mem_range] at hu
  rw [list_sum_range]
  apply sum_congr rfl
  intro v hv
  rw [mem_range] at hv
  congr 1
  rw [rowTab_getD k (L + 5) L (u + x) (v + y) (by omega) (by omega),
    vrows_getD _ _ _ _ _ hj (by omega)]
  apply sum_congr rfl
  intro i _
  unfold permF
  rw [show 1 + u + v + i = 1 + u + v + i from rfl]
  split_ifs <;> simp

/-- The index of `(ac, ab, r)` in the table. -/
def idx (ac ab r : ℕ) : ℕ := (ac * 4 + ab) * 3 + r

/-- The list `[number(kind, ac, ab, x, y, j) : j < L]`. -/
def numList (RT : List (List (List ℕ))) (L ac ab x y : ℕ) : List ℕ :=
  (List.range L).map fun j => numEntry RT ac ab x y j

/-- **The table.** Entry `idx ac ab r` is the list `[number(kind, ac, ab, x_r, y_r, j) : j < L]`. -/
def numTab (k : RuleKind) (L : ℕ) : List (List ℕ) :=
  (List.range 24).map fun i =>
    numList (rowTab k (L + 5) L) L (i / 12) ((i / 3) % 4) (xOf (i % 3)) (yOf (i % 3))

theorem numTab_getD (k : RuleKind) (L ac ab r : ℕ) (hac : ac ≤ 1) (hab : ab ≤ 3) (hr : r < 3) :
    (numTab k L).getD (idx ac ab r) [] = numList (rowTab k (L + 5) L) L ac ab (xOf r) (yOf r) := by
  unfold numTab idx
  rw [getD_eq_get _ _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]
  have h1 : ((ac * 4 + ab) * 3 + r) / 12 = ac := by omega
  have h2 : ((ac * 4 + ab) * 3 + r) / 3 % 4 = ab := by omega
  have h3 : ((ac * 4 + ab) * 3 + r) % 3 = r := by omega
  rw [h1, h2, h3]

/-- **Correctness of the table.** -/
theorem numTab_spec (k : RuleKind) (L ac ab r j : ℕ) (hac : ac ≤ 1) (hab : ab ≤ 3) (hr : r < 3)
    (hj : j < L) :
    ((numTab k L).getD (idx ac ab r) []).getD j 0 = numberNat k ac ab (xOf r) (yOf r) j := by
  rw [numTab_getD k L ac ab r hac hab hr]
  unfold numList
  rw [getD_eq_get _ _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]
  exact numEntry_eq k L ac ab (xOf r) (yOf r) j hac hab (by unfold xOf; split_ifs <;> omega)
    (by unfold yOf; split_ifs <;> omega) hj

theorem numTab_length (k : RuleKind) (L ac ab r : ℕ) (hac : ac ≤ 1) (hab : ab ≤ 3) (hr : r < 3) :
    ((numTab k L).getD (idx ac ab r) []).length = L := by
  rw [numTab_getD k L ac ab r hac hab hr]
  simp [numList]

end ListProg

end NDCS
