/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).

# Theorem 4, Sections 6 and 8: the continuation term of the list certificates

Every list value of `no_singleton` in `verification/experiments/verify_general.py` ends with the
continuation term `tail('ns')[0][4]` (the cost of all stages beyond `N = 2500` at the input
`4 · 2^{J'}`, `J'` the exponent sum at the stage `N`) and `EPS`. This file instantiates
`NDCS.ContRun.continuation_bound` (`h = 4`) for the schedule `ns`:

* `massesN_dom`: the masses `u` at the stage `N` (the first law of the loop `deltaS`, i.e. the
  list `f` of `no_singleton`, which is `u` of `tail('ns')`) dominate `W` times the exact law
  `fLaw qsAll schedNs 3 2498` of `J'` (`J' < 45`), by `domU_step` at each stage;
* `momentN_bound`: `W ∑_{j<45} Pr(J' = j) 8^j ≤ mN`, where `mN` is the moment loop `truncGo` of
  `NDCS/GridRun.lean` (`m3` of `tail('ns')` at `N`), by `conv_moment` and `lawPt_moment`;
  `momentN_eq` identifies it with the printed value (`decide +kernel`);
* `contTail_eq`: `contTail 4 u mN = 18054594631681247151333818441952034795137` (kernel evaluation);
  this is **below** the certificate's `tails['ns']['4'] = 18663272021265216799228253331946890106165`
  (`contTail_le_json`); the difference is the moment part, `NDCS/ContRun.lean` replacing the paper's
  `h³ m3(J) / (1000 J²)` by the sharper `Ctail`;
* `list_tail_bound`: for every truncation `T` and every strictly increasing list `l₃` of primes
  beyond `2^25`,
  `W ∑_{j<45} Pr(J' = j) · cost_{stagesN ++ stagesJ ++ l₃}(4 · 2^j) ≤ 18054594631681247151333818441952034795137`.

The mass at `J' ≥ 45` (truncation) is not covered here; in the paper it is part of `EPS`.
`list_tail_bound` is the continuation term used with the finite parts in `NDCS/ListRunValue*.lean`.
-/
import NDCS.ListRunCorrDelta
import NDCS.ContRun
import NDCS.GridRun

namespace NDCS

namespace ListProg

namespace Run

open Finset CertStep GridCert

/-! ### The masses at `N` -/

theorem deltaS_fst_dom (qs0 T : List ℕ) (hq : Good qs0) (W L : ℕ) :
    ∀ (qs : List ℕ) (k : ℕ) (s : DState), 3 ≤ k → qs0.drop (k - 3) = qs →
      ListProg.DomU W L s.1 (fLaw qs0 T 3 (k - 3)) →
      ListProg.DomU W L (deltaS T qs k s).1 (fLaw qs0 T 3 (k - 3 + qs.length))
  | [], k, s, _, _, h => by simpa [deltaS] using h
  | q :: qs, k, (f, v, e, o, p), hk, hd, h => by
    obtain ⟨hqa, hn, hd'⟩ := drop_cons_qAt hd
    simp only [deltaS, force_eq, forceZ_eq, forceList_eq]
    have hstep := domU_step qs0 T hq W L k hn f _ h
    have hq' : qAt qs0 k = q := hqa
    rw [hq'] at hstep
    rw [show k - 3 + (q :: qs).length = k + 1 - 3 + qs.length by simp; omega]
    refine deltaS_fst_dom qs0 T hq W L qs (k + 1) _ (by omega) (by rw [← hd']; congr 1; omega) ?_
    rw [show k + 1 - 3 = k - 3 + 1 by omega, fLaw, show 3 + (k - 3) = k by omega]
    simpa [PAt, dAt, tAt, hq'] using hstep

/-- The masses at the stage `N` (printed by `#eval`; `massesN_eq` checks them). -/
def massesN : List ℕ :=
  decLaw 432789542345209339152171022085665673183985788461438452687814547019473046741395273698613164933124036486308955496032791028911001449462031778205406209322927394001200849369048576419281755298870418565662480400615280198626749227881014178220724654473459708232818960638658916375006072102247069134318827037931175234855264572223824073585709431991663148222819901390834592072119820760910224393878573392650646437034246575978337917312356030613917889693632129068656105454853119271471233785068429683696634830219911734570504290253538157896729147330648299683425391986063480810922045115665703279602317055002354764018535825165422395947863744301493775346705808581272926492092902029184338292078111303719161085771515604886389859616329042417186190923651178939684153622844060674916589283832742547396034208865426651764383546990910345360114371514089016226746574264308791312799459685233426526180362688263336842203259860742305360436368218611866294484835431612222135757855711754957366924541157840280844337818225209296398064454491939835206803242311875401322750831998609575504815003008692823466065271438356492316516363975703227288869801612024649168820735532312496822788256751346539514630824761779868738588143228968491295225051249268864506662740830054546750617926740327986492248892538442776794539774742920

/-- The masses are the first law of `deltaS` after all stages (`NDCS/ListRunCorrDelta.lean`). -/
theorem massesN_eq :
    (deltaS schedNs qsAll 3 (initial (10 ^ 42) 45, initial (10 ^ 42) 45, 0, 0, 0)).1 = massesN := by
  rw [Delta.run]; rfl

theorem massesN_dom : ListProg.DomU (10 ^ 42) 45 massesN (fLaw qsAll schedNs 3 2498) := by
  have h := deltaS_fst_dom qsAll schedNs good_qsAll (10 ^ 42) 45 qsAll 3
    (initial (10 ^ 42) 45, initial (10 ^ 42) 45, 0, 0, 0) le_rfl rfl
    (by simpa [fLaw] using initial_domU (10 ^ 42) 45 (by norm_num))
  rw [qsAll_length, show 3 - 3 + 2498 = 2498 from rfl, massesN_eq] at h
  exact h

/-! ### The third moment at `N` -/

theorem fLaw_nonneg (qs0 T : List ℕ) (hq : Good qs0) (a : ℕ) (ha : 3 ≤ a) :
    ∀ n, a - 3 + n ≤ qs0.length → ∀ j, 0 ≤ fLaw qs0 T a n j
  | 0, _, j => by simp only [fLaw, delta0]; split_ifs <;> norm_num
  | n + 1, h, j => by
    obtain ⟨hd, hx, h2⟩ := stage_ok_at qs0 T hq (a + n) (by omega)
    exact GridRun.conv_nonneg _ _ (lawPt_nonneg _ _ _ h2 hd hx)
      (fLaw_nonneg qs0 T hq a ha n (by omega)) j

theorem truncGo_moment (qs0 T : List ℕ) (hq : Good qs0) (hq3 : ∀ q ∈ qs0, 3 ≤ q) (W M : ℕ)
    (hW : 0 < W) : ∀ (qs : List ℕ) (k m acc : ℕ), 3 ≤ k → qs0.drop (k - 3) = qs →
      (W : ℝ) * ∑ j ∈ range M, fLaw qs0 T 3 (k - 3) j * 8 ^ j ≤ m →
      (W : ℝ) * ∑ j ∈ range M, fLaw qs0 T 3 (k - 3 + qs.length) j * 8 ^ j ≤
        (GridRun.truncGo 0 M W [] T qs k m acc).1
  | [], k, m, acc, _, _, h => by simpa [GridRun.truncGo] using h
  | q :: qs, k, m, acc, hk, hd, h => by
    obtain ⟨hqa, hn, hd'⟩ := drop_cons_qAt hd
    have hq' : qAt qs0 k = q := hqa
    have hq3' : 3 ≤ q := hq3 q (List.mem_of_mem_drop (hd ▸ List.mem_cons_self))
    obtain ⟨hdd, hx, -⟩ := stage_ok_at qs0 T hq k hn
    have hdd0 : 0 < 2 * stageP q - stageT T k (stageP q) := by
      have : 0 < dAt qs0 T k := hdd
      unfold dAt tAt PAt at this
      rw [hq'] at this
      exact this
    have hx0 : 2 * stageP q ≤ q * (2 * stageP q - stageT T k (stageP q)) := by
      have : 2 * PAt qs0 k ≤ qAt qs0 k * dAt qs0 T k := hx
      unfold dAt tAt PAt at this
      rw [hq'] at this
      exact this
    simp only [GridRun.truncGo, List.not_mem_nil, if_false, force_eq]
    set P := stageP q
    set d := 2 * P - stageT T k P
    have hdd' : 0 < d := hdd0
    have hx' : 2 * P ≤ q * d := hx0
    have hv0 := fLaw_nonneg qs0 T hq 3 le_rfl (k - 3) (by omega)
    have hp0 := lawPt_nonneg q P d (by omega) hdd' hx'
    have hWR : (0 : ℝ) < W := by exact_mod_cast hW
    have hm' : (W : ℝ) * ∑ j ∈ range M, fLaw qs0 T 3 (k + 1 - 3) j * 8 ^ j ≤
        (cdiv (m * GridRun.mass3g W q P d) W : ℕ) := by
      rw [show k + 1 - 3 = k - 3 + 1 by omega, fLaw, show 3 + (k - 3) = k by omega]
      simp only [PAt, dAt, tAt, hq']
      refine le_trans ?_ (le_cdiv _ _ hW)
      have h0 := GridRun.conv_moment _ _ hp0 hv0 M
      have h1 := GridRun.lawPt_moment q P d W hq3' hdd' hx' hW M
      have h3 : 0 ≤ ∑ j ∈ range M, fLaw qs0 T 3 (k - 3) j * 8 ^ j :=
        sum_nonneg fun j _ => mul_nonneg (hv0 j) (by positivity)
      have h4 : 0 ≤ ∑ i ∈ range M, lawPt q P d i * 8 ^ i :=
        sum_nonneg fun j _ => mul_nonneg (hp0 j) (by positivity)
      push_cast
      have h5 : (W : ℝ) * ∑ j ∈ range M, conv (lawPt q P d) (fLaw qs0 T 3 (k - 3)) j * 8 ^ j ≤
          (W : ℝ) * ((∑ i ∈ range M, lawPt q P d i * 8 ^ i) *
            ∑ j ∈ range M, fLaw qs0 T 3 (k - 3) j * 8 ^ j) :=
        mul_le_mul_of_nonneg_left h0 hWR.le
      have h6 : (W : ℝ) * ((∑ i ∈ range M, lawPt q P d i * 8 ^ i) *
            ∑ j ∈ range M, fLaw qs0 T 3 (k - 3) j * 8 ^ j) =
          (∑ i ∈ range M, lawPt q P d i * 8 ^ i) *
            ((W : ℝ) * ∑ j ∈ range M, fLaw qs0 T 3 (k - 3) j * 8 ^ j) := by ring
      have h7 : (∑ i ∈ range M, lawPt q P d i * 8 ^ i) *
            ((W : ℝ) * ∑ j ∈ range M, fLaw qs0 T 3 (k - 3) j * 8 ^ j) ≤
          ((GridRun.mass3g W q P d : ℝ) / W) * m := mul_le_mul h1 h (by positivity) (by positivity)
      have h8 : ((GridRun.mass3g W q P d : ℝ) / W) * m = m * GridRun.mass3g W q P d / W := by ring
      rw [h6] at h5
      exact h5.trans (h7.trans h8.le)
    have := truncGo_moment qs0 T hq hq3 W M hW qs (k + 1) _ (acc + cdiv (0 * m) (d * 4 ^ M)) (by omega)
      (by rw [← hd']; congr 1; omega) hm'
    rw [show k + 1 - 3 + qs.length = k - 3 + (q :: qs).length by simp; omega] at this
    exact this

/-- The scaled third moment `m3` at the stage `N` (schedule `ns`). -/
def momentN : ℕ := 8948965965232606895784150554299609389814803100103

/-- `momentN` is the moment loop `truncGo` over all stages (kernel evaluation). -/
theorem momentN_eq : (GridRun.truncGo 0 45 (10 ^ 42) [] schedNs qsAll 3 (10 ^ 42) 0).1 = momentN := by
  decide +kernel

theorem momentN_bound :
    ((10 ^ 42 : ℕ) : ℝ) * ∑ j ∈ range 45, fLaw qsAll schedNs 3 2498 j * 8 ^ j ≤ momentN := by
  have hq3 : ∀ q ∈ qsAll, 3 ≤ q := by
    intro q hq
    rw [qsAll_eq] at hq
    exact GridRun.stagePrimes_ge q hq
  have h := truncGo_moment qsAll schedNs good_qsAll hq3 (10 ^ 42) 45 (by norm_num) qsAll 3
    (10 ^ 42) 0 le_rfl rfl (by
      rw [show 3 - 3 = 0 from rfl, fLaw, sum_eq_single 0 (fun j _ hj => by simp [delta0, hj])
        (by simp)]
      simp [delta0])
  rw [qsAll_length, show 3 - 3 + 2498 = 2498 from rfl, momentN_eq] at h
  exact h

/-! ### The tail value -/

theorem contTail_eq : ContRun.contTail 4 massesN momentN = 18054594631681247151333818441952034795137 := by
  unfold ContRun.contTail
  rw [← list_sum_range, ContRun.Ctail_eq]
  decide +kernel

/-- The certificate's `tails['ns']['4']` (`general17_certificate.json`) is larger. -/
theorem contTail_le_json : ContRun.contTail 4 massesN momentN ≤ 18663272021265216799228253331946890106165 := by
  rw [contTail_eq]; norm_num

/-- **The continuation term of the list certificates.** For every truncation `T` of the laws and
every strictly increasing list `l₃` of primes beyond `2^25` (the stages beyond `2^25`), `W` times the
expected cost of all stages beyond `N = 2500` at the input `4 · 2^{J'}` (restricted to `J' < 45`) is
at most `18054594631681247151333818441952034795137 ≤ tails['ns']['4']`. -/
theorem list_tail_bound (T : ℕ → ℕ) (l₃ : List ℕ) (h₃ : l₃.Pairwise (· < ·))
    (h₃p : ∀ q ∈ l₃, q.Prime ∧ 2 ^ 25 < q) :
    ((10 ^ 42 : ℕ) : ℝ) * ∑ j ∈ range 45, fLaw qsAll schedNs 3 2498 j *
      Continuation.cost T (ContRun.stagesN ++ (ContRun.stagesJ ++ l₃)) ((4 : ℕ) * 2 ^ j) ≤
      18054594631681247151333818441952034795137 := by
  have hd := massesN_dom
  have hlen : massesN.length = 45 := hd.1
  have hv : ∀ j < massesN.length, 0 ≤ fLaw qsAll schedNs 3 2498 j := fun j _ =>
    fLaw_nonneg qsAll schedNs good_qsAll 3 le_rfl 2498 (by rw [qsAll_length]) j
  have hvu : ∀ j < massesN.length, (ContRun.Wsc : ℝ) * fLaw qsAll schedNs 3 2498 j ≤
      massesN.getD j 0 := by
    intro j hj
    rw [ContRun.Wsc_eq]
    exact_mod_cast hd.2 j (hlen ▸ hj)
  have hM := momentN_bound
  have h := ContRun.continuation_bound T l₃ h₃ h₃p massesN (fLaw qsAll schedNs 3 2498) hv hvu
    ((momentN : ℝ) / ContRun.Wsc) (by
      rw [hlen, le_div_iff₀ (by exact_mod_cast ContRun.Wsc_pos), ContRun.Wsc_eq, mul_comm]
      exact_mod_cast hM)
    momentN (by
      rw [mul_div_cancel₀]
      exact_mod_cast ContRun.Wsc_pos.ne')
    4 (by norm_num)
  rw [hlen, contTail_eq] at h
  rw [ContRun.Wsc_eq] at h
  exact_mod_cast h

end Run

end ListProg

end NDCS
