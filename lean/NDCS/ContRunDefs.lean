/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Section 8, running the continuation: fast programs, the segments, and the chaining lemmas

This file prepares the kernel run of the continuation of Section 8 of the paper (`kernel()` and the
third moment `m3` of `tail(s)` in `verification/experiments/verify_general.py`), carried out in the
files `NDCS/ContRunK*.lean`, `NDCS/ContRunMom.lean`, `NDCS/ContRunTail*.lean`, and assembled in
`NDCS/ContRun.lean`.

## Fast programs

The programs `krun`, `momRun`, `tailRun` of `NDCS/Continuation.lean` are the ones proved sound.
Checked by `decide +kernel` they cost about `9 ms` per stage (`krun`) and `4 ms` per prime
(`momRun` with `W = 10^42` written as a power). We write the same programs with

* the raw `Nat.add/sub/mul/div` (which the kernel evaluates with GMP),
* the forcing `Sieve.force` through `Nat.beq` instead of a `match` on a numeral,
* the recursors `List.rec` directly (no `brecOn`), and an accumulated power of two,

and prove that they are **equal** to the original ones (`krunF_eq`, `momRunF_eq`, `tailRunF_eq`).
Measured: `krunF` about `3.6 ms` per stage, `momRunF` and `tailRunF` well below `0.1 ms` per prime.

## Segments

* `seg1 i` (`i < 42`): `Sieve.sieve (lo1 i) (wd1 i) smallPrimes 1`, the primes of
  `[22308 + 65536 i, …)`, `41` segments of width `65536` and one of width `40876`, covering
  `[22308, 2750160)`. Their concatenation `l1` is the list of kernel stages `p_{2501}, …, p_{200000}`
  (proved in `NDCS/ContRunPrimes.lean`).
* `seg2 i` (`i < 30`): `29` segments of width `2^20` and one of width `395568` covering
  `[2750160, 2^25)`. Their concatenation `l2` contains every prime of `(p_J, 2^25]` (`p_J = 2750159`,
  and `2^25` is not prime), in increasing order.

## Chaining

`krun_chain`, `momRun_chain`, `tailRun_chain`: a run over `(List.range' a n).flatMap seg` is the
composition of the runs over the segments, so equations "segment `i` maps the table `F (i+1)` to
`F i`" (one declaration per segment, checked by the kernel) combine to the run over the whole list.
-/
import NDCS.Continuation
import NDCS.Sieve

namespace NDCS

namespace ContRun

open Continuation

/-! ## The fast programs -/

/-- Ceiling division with the raw kernel operations; equal to `CertStep.cdiv`. -/
def cd (n D : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add n D) 1) D

theorem cd_eq (n D : ℕ) : cd n D = CertStep.cdiv n D := rfl

/-- The top row of `kgo`, at the power `pw = 2^(j+1)`. -/
def rowTop (W P Q m1 pw fR : ℕ) : List ℕ × ℕ :=
  Sieve.force (Nat.add (cd (Nat.mul pw W) P) (cd (Nat.mul fR m1) W)) fun g =>
    Sieve.force (cd (Nat.mul fR Q) (Nat.sub Q 2)) fun d => ([g], d)

/-- A lower row of `kgo`, from the result `r` of the rows above. -/
def rowMid (W P Q qc pw fj fj1 : ℕ) (r : List ℕ × ℕ) : List ℕ × ℕ :=
  Prod.casesOn (motive := fun _ => List ℕ × ℕ) r fun gs d =>
    Sieve.force (Nat.add (Nat.add (cd (Nat.mul (Nat.sub pw P) W) P) fj)
        (cd (Nat.mul 2 (Nat.add (Nat.mul (Nat.mul 2 P) (Nat.sub fj1 fj)) d)) qc)) fun g =>
    Sieve.force (Nat.add (Nat.sub fj1 fj) (cd d Q)) fun d' => (g :: gs, d')

/-- `kgo` written with the list recursor: `goR … rest pw f0 = kgo … j (f0 :: rest)` when
`pw = 2^(j+1)`, `P = q - 1`, `Q = q²`, `qc = q · 2(q-1)`. -/
def goR (W P Q qc m1 : ℕ) (l : List ℕ) : ℕ → ℕ → List ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℕ × ℕ) (fun pw fR => rowTop W P Q m1 pw fR)
    (fun fj1 _ ih pw fj => rowMid W P Q qc pw fj fj1 (ih (Nat.mul 2 pw) fj1)) l

/-- `mass1` with the raw operations. -/
def mass1F (W q P Q : ℕ) : ℕ :=
  Nat.add W (cd (Nat.mul (Nat.mul W (Nat.mul 2 P)) (Nat.add (Nat.mul P (Nat.sub Q 2)) Q))
    (Nat.mul (Nat.mul q P) (Nat.mul P (Nat.sub Q 2))))

/-- `kstep` with the raw operations. -/
def kstepF (W q : ℕ) (f : List ℕ) : List ℕ :=
  Sieve.force (Nat.sub q 1) fun P => Sieve.force (Nat.mul q q) fun Q =>
  Sieve.force (Nat.mul q (Nat.mul 2 P)) fun qc =>
  Sieve.force (mass1F W q P Q) fun m1 =>
  List.casesOn (motive := fun _ => List ℕ) f [] fun f0 rest => (goR W P Q qc m1 rest 2 f0).1

/-- `krun` with the raw operations and the list recursor. -/
def krunF (W : ℕ) (qs : List ℕ) (f : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) f (fun q _ ih => kstepF W q ih) qs

/-- `mass3` with the raw operations. -/
def mass3F (W q : ℕ) : ℕ :=
  Nat.add W (cd (Nat.mul (Nat.mul (Nat.mul 7 W) (Nat.mul 2 (Nat.sub q 1)))
      (Nat.add (Nat.mul (Nat.sub q 1) (Nat.sub (Nat.mul q q) 8)) (Nat.mul 4 (Nat.mul q q))))
    (Nat.mul (Nat.mul q (Nat.sub q 1)) (Nat.mul (Nat.sub q 1) (Nat.sub (Nat.mul q q) 8))))

/-- `momRun` with the raw operations and the list recursor. -/
def momRunF (W : ℕ) (l : List ℕ) (m : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun m => m)
    (fun q _ ih m => Sieve.force (cd (Nat.mul m (mass3F W q)) W) ih) l m

/-- `tailRun` with the raw operations and the list recursor. -/
def tailRunF (W : ℕ) (l : List ℕ) (m s : ℕ) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ) (fun m s => (m, s))
    (fun q _ ih m s =>
      Sieve.force (Nat.add s (cd (Nat.mul 32 m) (Nat.mul 27 (Nat.pow (Nat.sub q 1) 3)))) fun s' =>
      Sieve.force (cd (Nat.mul m (mass3F W q)) W) fun m' => ih m' s') l m s

/-! ## Equality with the programs of `NDCS/Continuation.lean` -/

theorem mass1F_eq (W q : ℕ) : mass1F W q (q - 1) (q * q) = mass1 W q := rfl

theorem mass3F_eq (W q : ℕ) : mass3F W q = mass3 W q := rfl

theorem goR_eq (W q m1 : ℕ) : ∀ (rest : List ℕ) (f0 j : ℕ),
    goR W (q - 1) (q * q) (q * (2 * (q - 1))) m1 rest (2 ^ (j + 1)) f0 = kgo W q m1 j (f0 :: rest)
  | [], f0, j => by
    simp only [goR, rowTop, kgo, Sieve.force_eq, CertStep.force_eq]
    rfl
  | fj1 :: rest, f0, j => by
    have ih := goR_eq W q m1 rest fj1 (j + 1)
    have hp : Nat.mul 2 (2 ^ (j + 1)) = 2 ^ (j + 1 + 1) := by
      show 2 * 2 ^ (j + 1) = 2 ^ (j + 1 + 1); rw [pow_succ]; ring
    show rowMid W (q - 1) (q * q) (q * (2 * (q - 1))) (2 ^ (j + 1)) f0 fj1
      (goR W (q - 1) (q * q) (q * (2 * (q - 1))) m1 rest (Nat.mul 2 (2 ^ (j + 1))) fj1) = _
    rw [hp, ih]
    simp only [kgo]
    rcases kgo W q m1 (j + 1) (fj1 :: rest) with ⟨gs, d⟩
    simp only [rowMid, Sieve.force_eq, CertStep.force_eq]
    rfl

theorem kstepF_eq (W q : ℕ) (f : List ℕ) : kstepF W q f = kstep W q f := by
  unfold kstepF kstep
  simp only [Sieve.force_eq]
  rcases f with _ | ⟨f0, rest⟩
  · rfl
  · show (goR W (q - 1) (q * q) (q * (2 * (q - 1))) (mass1F W q (q - 1) (q * q)) rest 2 f0).1 = _
    have h := goR_eq W q (mass1 W q) rest f0 0
    rw [zero_add, pow_one] at h
    rw [mass1F_eq, h]

theorem krunF_eq (W : ℕ) (qs : List ℕ) (f : List ℕ) : krunF W qs f = krun W qs f := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    show kstepF W q (krunF W qs f) = kstep W q (krun W qs f)
    rw [ih, kstepF_eq]

theorem momRunF_eq (W : ℕ) : ∀ (l : List ℕ) (m : ℕ), momRunF W l m = momRun W l m
  | [], _ => rfl
  | q :: qs, m => by
    show Sieve.force (cd (Nat.mul m (mass3F W q)) W) (fun m' => momRunF W qs m') = _
    rw [Sieve.force_eq, momRunF_eq W qs]
    simp only [momRun, CertStep.force_eq]
    rfl

theorem tailRunF_eq (W : ℕ) : ∀ (l : List ℕ) (m s : ℕ), tailRunF W l m s = tailRun W l m s
  | [], _, _ => rfl
  | q :: qs, m, s => by
    show Sieve.force (Nat.add s (cd (Nat.mul 32 m) (Nat.mul 27 (Nat.pow (Nat.sub q 1) 3))))
      (fun s' => Sieve.force (cd (Nat.mul m (mass3F W q)) W) fun m' => tailRunF W qs m' s') = _
    simp only [Sieve.force_eq, tailRunF_eq W qs]
    simp only [tailRun, CertStep.force_eq]
    rfl

/-! ## Appending -/

theorem momRun_append (W : ℕ) : ∀ (a b : List ℕ) (m : ℕ),
    momRun W (a ++ b) m = momRun W b (momRun W a m)
  | [], _, _ => rfl
  | q :: qs, b, m => by
    simp only [List.cons_append, momRun, CertStep.force_eq]
    exact momRun_append W qs b _

theorem tailRun_append (W : ℕ) : ∀ (a b : List ℕ) (m s : ℕ),
    tailRun W (a ++ b) m s = tailRun W b (tailRun W a m s).1 (tailRun W a m s).2
  | [], _, _, _ => rfl
  | q :: qs, b, m, s => by
    simp only [List.cons_append, tailRun, CertStep.force_eq]
    exact tailRun_append W qs b _ _

/-! ## Chaining over segments -/

theorem flatMap_range'_succ (seg : ℕ → List ℕ) (a n : ℕ) :
    (List.range' a (n + 1)).flatMap seg = seg a ++ (List.range' (a + 1) n).flatMap seg := by
  rw [List.range'_succ]; rfl

/-- **Chaining `krun`.** If segment `i` maps `F (i+1)` to `F i` for `a ≤ i < a + n`, the run over
the concatenated segments maps `F (a + n)` to `F a`. -/
theorem krun_chain (W : ℕ) (seg : ℕ → List ℕ) (F : ℕ → List ℕ) : ∀ (n a : ℕ),
    (∀ i, a ≤ i → i < a + n → krun W (seg i) (F (i + 1)) = F i) →
    krun W ((List.range' a n).flatMap seg) (F (a + n)) = F a
  | 0, a, _ => by simp [krun]
  | n + 1, a, h => by
    rw [flatMap_range'_succ, krun_append, show a + (n + 1) = a + 1 + n by omega,
      krun_chain W seg F n (a + 1) (fun i h1 h2 => h i (by omega) (by omega))]
    exact h a le_rfl (by omega)

/-- **Chaining `momRun`.** -/
theorem momRun_chain (W : ℕ) (seg : ℕ → List ℕ) (μ : ℕ → ℕ) : ∀ (n a : ℕ),
    (∀ i, a ≤ i → i < a + n → momRun W (seg i) (μ i) = μ (i + 1)) →
    momRun W ((List.range' a n).flatMap seg) (μ a) = μ (a + n)
  | 0, a, _ => by simp [momRun]
  | n + 1, a, h => by
    rw [flatMap_range'_succ, momRun_append, h a le_rfl (by omega),
      momRun_chain W seg μ n (a + 1) (fun i h1 h2 => h i (by omega) (by omega))]
    congr 1; omega

/-- **Chaining `tailRun`.** -/
theorem tailRun_chain (W : ℕ) (seg : ℕ → List ℕ) (ms : ℕ → ℕ × ℕ) : ∀ (n a : ℕ),
    (∀ i, a ≤ i → i < a + n → tailRun W (seg i) (ms i).1 (ms i).2 = ms (i + 1)) →
    tailRun W ((List.range' a n).flatMap seg) (ms a).1 (ms a).2 = ms (a + n)
  | 0, a, _ => by simp [tailRun]
  | n + 1, a, h => by
    rw [flatMap_range'_succ, tailRun_append, h a le_rfl (by omega),
      tailRun_chain W seg ms n (a + 1) (fun i h1 h2 => h i (by omega) (by omega))]
    congr 1; omega

/-! ## The scale and the segments -/

/-- The scale `W = 10^42` of the certificate, as a literal (a power would be recomputed by the
kernel at every use). -/
def Wsc : ℕ := 1000000000000000000000000000000000000000000

theorem Wsc_eq : Wsc = 10 ^ 42 := by norm_num [Wsc]

theorem Wsc_pos : 0 < Wsc := by norm_num [Wsc]

/-- Start of the `i`-th segment of the kernel stages. -/
def lo1 (i : ℕ) : ℕ := 22308 + 65536 * i

/-- Width of the `i`-th segment of the kernel stages. -/
def wd1 (i : ℕ) : ℕ := if i < 41 then 65536 else 40876

/-- The `i`-th segment of the kernel stages: the primes of `[lo1 i, lo1 i + wd1 i)`. -/
def seg1 (i : ℕ) : List ℕ := Sieve.sieve (lo1 i) (wd1 i) Sieve.smallPrimes 1

/-- The kernel stages `p_{2501}, …, p_{200000}`: the primes of `[22308, 2750160)`. -/
def l1 : List ℕ := (List.range' 0 42).flatMap seg1

/-- Start of the `i`-th segment of the stages in `(p_J, 2^25]`. -/
def lo2 (i : ℕ) : ℕ := 2750160 + 1048576 * i

/-- Width of the `i`-th segment of the stages in `(p_J, 2^25]`. -/
def wd2 (i : ℕ) : ℕ := if i < 29 then 1048576 else 395568

/-- The `i`-th segment of the stages in `(p_J, 2^25]`. -/
def seg2 (i : ℕ) : List ℕ := Sieve.sieve (lo2 i) (wd2 i) Sieve.smallPrimes 1

/-- The primes of `[2750160, 2^25)`. -/
def l2 : List ℕ := (List.range' 0 30).flatMap seg2

theorem lo1_succ (i : ℕ) (hi : i < 41) : lo1 i + wd1 i = lo1 (i + 1) := by
  simp [lo1, wd1, hi]; ring

theorem lo2_succ (i : ℕ) (hi : i < 29) : lo2 i + wd2 i = lo2 (i + 1) := by
  simp [lo2, wd2, hi]; ring

/-- Membership in the concatenation of sieve segments that tile `[lo 0, lo n)`. -/
theorem mem_tiled {lo wd : ℕ → ℕ} {n : ℕ} (htile : ∀ i, i + 1 < n → lo i + wd i = lo (i + 1))
    (h2 : 2 ≤ lo 0) (htop : lo (n - 1) + wd (n - 1) ≤ 36000000) (hn : 0 < n) {x : ℕ} :
    x ∈ (List.range' 0 n).flatMap (fun i => Sieve.sieve (lo i) (wd i) Sieve.smallPrimes 1) ↔
      lo 0 ≤ x ∧ x < lo (n - 1) + wd (n - 1) ∧ x.Prime := by
  have hmono : ∀ i j, i ≤ j → j < n → lo i ≤ lo j := by
    intro i j hij hj
    induction j with
    | zero => have : i = 0 := by omega
              subst this; exact le_rfl
    | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · have := ih (by omega) (by omega)
        have := htile j (by omega)
        omega
      · have : i = j + 1 := by omega
        subst this; exact le_rfl
  have hend : ∀ i, i < n → lo i + wd i ≤ lo (n - 1) + wd (n - 1) := by
    intro i hi
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · have := htile i h
      have := hmono (i + 1) (n - 1) (by omega) (by omega)
      -- lo (n-1) ≤ lo (n-1) + wd (n-1)
      omega
    · have : i = n - 1 := by omega
      subst this; exact le_rfl
  simp only [List.mem_flatMap, List.mem_range']
  constructor
  · rintro ⟨i, ⟨k, hk, rfl⟩, hx⟩
    simp only [zero_add, one_mul] at hx ⊢
    have hb := Sieve.mem_sieve_bounds hx
    have hlo0 := hmono 0 k (by omega) hk
    have hhi := hend k hk
    have h1 : 2 ≤ lo k := le_trans h2 hlo0
    have h3 : lo k + 1 * wd k ≤ 36000000 := by omega
    have := (Sieve.mem_sieve_smallPrimes_iff h1 h3).mp hx
    exact ⟨by omega, by omega, this.2.2⟩
  · rintro ⟨h0, h1, hp⟩
    -- find the segment containing x
    have key : ∀ k m, n - 1 - m = k → m < n → lo m ≤ x →
        ∃ i, i < n ∧ lo i ≤ x ∧ x < lo i + wd i := by
      intro k
      induction k with
      | zero =>
        intro m hk hm hlm
        have : m = n - 1 := by omega
        subst this; exact ⟨n - 1, by omega, hlm, h1⟩
      | succ k ih =>
        intro m hk hm hlm
        by_cases hx : x < lo m + wd m
        · exact ⟨m, hm, hlm, hx⟩
        · have := htile m (by omega)
          exact ih (m + 1) (by omega) (by omega) (by omega)
    obtain ⟨i, hi, hli, hxi⟩ := key _ 0 rfl hn h0
    refine ⟨i, ⟨i, hi, by simp⟩, ?_⟩
    have h1' : 2 ≤ lo i := le_trans h2 (hmono 0 i (by omega) hi)
    have h3 : lo i + 1 * wd i ≤ 36000000 := by have := hend i hi; omega
    exact (Sieve.mem_sieve_smallPrimes_iff h1' h3).mpr ⟨hli, by omega, hp⟩

/-- Strict increase of the concatenation of segments that tile a range. -/
theorem sorted_tiled {lo wd : ℕ → ℕ} {n : ℕ} (htile : ∀ i, i + 1 < n → lo i + wd i = lo (i + 1)) :
    ((List.range' 0 n).flatMap (fun i => Sieve.sieve (lo i) (wd i) Sieve.smallPrimes 1)).Pairwise
      (· < ·) := by
  have hmono : ∀ i j, i < j → j < n → lo i + wd i ≤ lo j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_ge i j with h | h
      · have := ih h (by omega)
        have := htile j (by omega)
        omega
      · have : i = j := by omega
        subst this; rw [htile i (by omega)]
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => Sieve.sieve_sorted _ _ _ _, ?_⟩
  have hr : (List.range' 0 n).Pairwise (· < ·) := by
    simpa using List.pairwise_lt_range' (s := 0) (n := n) (step := 1)
  refine hr.imp_of_mem ?_
  intro i j hi hj hij x hx y hy
  rw [List.mem_range'] at hi hj
  have hbx := Sieve.mem_sieve_bounds hx
  have hby := Sieve.mem_sieve_bounds hy
  have := hmono i j hij (by omega)
  omega

theorem l1_sorted : l1.Pairwise (· < ·) :=
  sorted_tiled (lo := lo1) (wd := wd1) (n := 42) (fun i hi => lo1_succ i (by omega))

theorem l2_sorted : l2.Pairwise (· < ·) :=
  sorted_tiled (lo := lo2) (wd := wd2) (n := 30) (fun i hi => lo2_succ i (by omega))

/-- **The kernel stages are exactly the primes of `[22308, 2750160)`.** -/
theorem mem_l1 {x : ℕ} : x ∈ l1 ↔ 22308 ≤ x ∧ x < 2750160 ∧ x.Prime := by
  have := mem_tiled (lo := lo1) (wd := wd1) (n := 42) (fun i hi => lo1_succ i (by omega))
    (by norm_num [lo1]) (by norm_num [lo1, wd1]) (by norm_num) (x := x)
  rw [show l1 = (List.range' 0 42).flatMap
    (fun i => Sieve.sieve (lo1 i) (wd1 i) Sieve.smallPrimes 1) from rfl, this]
  norm_num [lo1, wd1]

/-- **The list `l2` is exactly the set of primes of `[2750160, 2^25)`.** -/
theorem mem_l2 {x : ℕ} : x ∈ l2 ↔ 2750160 ≤ x ∧ x < 2 ^ 25 ∧ x.Prime := by
  have := mem_tiled (lo := lo2) (wd := wd2) (n := 30) (fun i hi => lo2_succ i (by omega))
    (by norm_num [lo2]) (by norm_num [lo2, wd2]) (by norm_num) (x := x)
  rw [show l2 = (List.range' 0 30).flatMap
    (fun i => Sieve.sieve (lo2 i) (wd2 i) Sieve.smallPrimes 1) from rfl, this]
  norm_num [lo2, wd2]

end ContRun

end NDCS
