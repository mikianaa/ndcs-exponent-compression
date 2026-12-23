/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Adding ordinary dummy stages dominates each truncated cost up to vanishing error.
-/
import NDCS.GridPad

namespace NDCS
namespace GridPad

open Finset GridRun GridCert GridBridge CertStep

theorem conv_delta0_left (u : ℕ → ℝ) : conv delta0 u = u := by
  funext j
  unfold conv
  rw [sum_eq_single 0]
  · simp [delta0]
  · intro a ha hne
    simp [delta0,hne]
  · simp

theorem vanish_zero : Vanish (fun _=>0) := by
  intro ε hε; exact ⟨0,fun _ _=>hε.le⟩

/-- For each fixed cutoff N, adding stages permits the larger certificate cutoff M,
with an explicit error tending to zero. No monotonicity of a fixed-cutoff probability is assumed. -/
theorem pad_error (rows : List CRow) (np : ℕ) (big small T : List ℕ)
    (hsub : ∀ q∈small,q∈big) (sel pad : ℕ → ℕ → Bool) (N : ℕ) :
    ∀ (qs : List ℕ) (k : ℕ) (mt mf : ℕ→ℝ),
      (∀ q∈qs,2≤q) → PadOK big sel pad qs k →
      (∀ j,0≤mt j) → (∀ j,0≤surv mt j) →
      (∀ j,0≤mf j) → (∀ j,0≤surv mf j) → Vanish (surv mf) →
      (∀ j,surv mt j≤surv mf j) →
      ∃ err : ℕ→ℝ, Vanish err ∧ ∀ M≥N,
        exactCapOn rows big T np sel (range N) qs k mt ≤
          exactCapOn rows small T np pad (range M) qs k mf + err M
  | [],_,_,_,_,_,_,_,_,_,_,_ => ⟨fun _=>0,vanish_zero,fun _ _=>by simp [exactCapOn]⟩
  | q::qs,k,mt,mf,hq,hpad,hmt,hSt,hmf,hSf,hV,hle => by
    obtain ⟨hp,hrest⟩ := hpad
    have hq0 : 2≤q := hq _ (List.mem_cons_self ..)
    have hqs : ∀ q∈qs,2≤q := fun x hx=>hq x (List.mem_cons_of_mem _ hx)
    let t := stageT T k (stageP q)
    let d := stageD T k q
    let law := lawPt q (stageP q) d
    obtain ⟨hd,hx⟩ := stage_ok T k q hq0
    have hlaw : ∀ j,0≤law j := lawPt_nonneg _ _ _ hq0 hd hx
    have hSlaw : ∀ j,0≤surv law j := surv_lawPt_nonneg _ _ _ hq0 hd hx
    have hVlaw : Vanish (surv law) := vanish_surv_lawPt _ _ _ hq0 hd hx
    have hmf' := conv_nonneg' law mf hlaw hmf
    have hSf' := surv_conv_nonneg law mf hlaw hSlaw hSf
    have hV' := vanish_surv_conv law mf hlaw hSlaw hmf hSf hVlaw hV
    by_cases hb : q∈big
    · by_cases hs : q∈small
      · obtain ⟨err,herr,he⟩ := pad_error rows np big small T hsub sel pad N qs (k+1) mt mf
          hqs hrest hmt hSt hmf hSf hV hle
        exact ⟨err,herr,fun M hM=>by simpa only [exactCapOn,if_pos hb,if_pos hs] using he M hM⟩
      · have hle' : ∀ j,surv mt j≤surv (conv law mf) j := by
          intro j
          have hdelta : ∀ j, surv delta0 j ≤ surv law j := by
            intro j
            rw [surv_delta0]
            split_ifs with h
            · rw [h,surv_zero]
            · exact hSlaw j
          have h := surv_conv_le delta0 law mt mf delta0_nonneg hmf hdelta hle j
          rwa [conv_delta0_left] at h
        obtain ⟨err,herr,he⟩ := pad_error rows np big small T hsub sel pad N qs (k+1) mt (conv law mf)
          hqs hrest hmt hSt hmf' hSf' hV' hle'
        refine ⟨err,herr,fun M hM=>?_⟩
        simp only [exactCapOn,if_pos hb,if_neg hs]
        rw [stagePay_eq]
        have hcost : 0≤∑ j∈range M,mf j*stagePay rows t d np (fun i=>pad i k) j :=
          sum_nonneg (fun j _=>mul_nonneg (hmf _) (stagePay_nonneg _ _ _ _ _ _))
        have h := he M hM
        change exactCapOn rows big T np sel (range N) qs (k+1) mt ≤
          (∑ j∈range M,mf j*stagePay rows t d np (fun i=>pad i k) j) +
          exactCapOn rows small T np pad (range M) qs (k+1) (conv law mf) + err M
        linarith only [h,hcost]
    · have hs : q∉small := fun h=>hb (hsub q h)
      have hmt' := conv_nonneg' law mt hlaw hmt
      have hSt' := surv_conv_nonneg law mt hlaw hSlaw hSt
      have hle' : ∀ j,surv (conv law mt) j≤surv (conv law mf) j :=
        surv_conv_le law law mt mf hlaw hmf (fun _=>le_rfl) hle
      obtain ⟨err,herr,he⟩ := pad_error rows np big small T hsub sel pad N qs (k+1) (conv law mt) (conv law mf)
        hqs hrest hmt' hSt' hmf' hSf' hV' hle'
      let G := stagePay rows t d np (fun i=>sel i k)
      refine ⟨fun M=>surv mf M*G N + err M,
        vanish_add _ _ (vanish_mul _ _ (stagePay_nonneg _ _ _ _ _ _) hV) herr,fun M hM=>?_⟩
      have heq : (fun i=>pad i k) = (fun i=>sel i k) := funext (fun i=>by rw [hp,if_neg hb])
      simp only [exactCapOn,if_neg hb,if_neg hs]
      rw [stagePay_eq,stagePay_eq,heq]
      have hstage := expect_le mt mf G hmf hle (stagePay_mono _ _ _ _ _) (stagePay_nonneg _ _ _ _ _)
        N (hSt N) M hM
      have hh := he M hM
      change (∑ j∈range N,mt j*G j)+exactCapOn rows big T np sel (range N) qs (k+1) (conv law mt) ≤
        (∑ j∈range M,mf j*G j)+exactCapOn rows small T np pad (range M) qs (k+1) (conv law mf) +
          (surv mf M*G N+err M)
      linarith only [hstage,hh]

theorem totalCost_pad_gen (rows : List CRow) (np : ℕ) (big small T : List ℕ)
    (hsub : ∀ q∈small,q∈big) (sel : ℕ→ℕ→Bool) (pref rest : List ℕ)
    (hq : ∀ q∈pref++rest,2≤q)
    (r : ℝ) (hr : 0<r) (U core : ℝ)
    (hbound : ∀ sel' : ℕ→ℕ→Bool,
      (∀ i, activeCount small sel' i pref 3 = activeCount big sel i pref 3) →
      ∀ M, (core+exactCapOn rows small T np sel' (range M) (pref++rest) 3 delta0)/r≤U) :
    ∀ N, (core+exactCapOn rows big T np sel (range N) (pref++rest) 3 delta0)/r≤U := by
  intro N
  let pad := paddedSel big (pref++rest) 3 sel
  have hok : PadOK big sel pad (pref++rest) 3 := paddedSel_ok _ _ _ _
  have hprefix := PadOK.prefix big sel pad pref rest 3 hok
  have hcount : ∀ i, activeCount small pad i pref 3 = activeCount big sel i pref 3 :=
    fun i => (activeCount_pad big small hsub sel pad i pref 3 hprefix).symm
  obtain ⟨err,herr,he⟩ := pad_error rows np big small T hsub sel pad N (pref++rest) 3
    delta0 delta0 hq hok delta0_nonneg surv_delta0_nonneg delta0_nonneg surv_delta0_nonneg vanish_surv_delta0 (fun _=>le_rfl)
  apply (div_le_iff₀ hr).mpr

  apply le_of_vanish _ (U*r) 1 err zero_le_one herr N
  intro M hM
  have hb := (div_le_iff₀ hr).mp (hbound pad hcount M)

  have hh := he M hM
  linarith only [hb,hh]

theorem totalCost_pad (rows : List CRow) (np : ℕ) (big small T : List ℕ)
    (hsub : ∀ q∈small,q∈big) (sel : ℕ→ℕ→Bool) (rest : List ℕ)
    (hq : ∀ q∈stagePrimes++rest,2≤q)
    (r : ℝ) (hr : 0<r) (U core : ℝ)
    (hbound : ∀ sel' : ℕ→ℕ→Bool,
      (∀ i, activeCount small sel' i stagePrimes 3 = activeCount big sel i stagePrimes 3) →
      ∀ M, (core+GridChain.totalCost rows small T np sel' M rest)/r≤U) :
    ∀ N, (core+GridChain.totalCost rows big T np sel N rest)/r≤U :=
  totalCost_pad_gen rows np big small T hsub sel stagePrimes rest hq r hr U core hbound

end GridPad
end NDCS


