import NDCS.GridCaseVector

namespace NDCS.GridCase
open Finset Slice
set_option maxHeartbeats 3000000

/-- Keep the original integer choice count at selected coordinates. -/
noncomputable def hybLaw (q e R : ℕ→ℕ) (a : ℕ→ℝ) (keep : ℕ→Bool) (i y : ℕ) : ℝ :=
  if keep i then lawX (fun i=>Slice.tailU (a i) (q i) (e i)) i y
    else piY (a i) (1/(q i:ℝ)) (R i) y
def hybB (e R : ℕ→ℕ) (keep : ℕ→Bool) (i : ℕ) : ℕ := if keep i then e i+1 else R i+1
noncomputable def hybVal (keep : ℕ→Bool) (i y : ℕ) : ℝ := if keep i then 1+(y:ℝ) else (2:ℝ)^y

theorem stage_majorize_hybrid (q e R : ℕ → ℕ) (a : ℕ → ℝ) (keep : ℕ → Bool) (Φ : (ℕ → ℝ) → ℝ) (k : ℕ) (hq : ∀ i, 2 ≤ q i)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hR : ∀ i, e i + 1 ≤ 2 ^ R i)
    (hΦ : ∀ i v, InBox (fun i => (2 : ℝ) ^ R i) v → ChordMono (fun x => Φ (Function.update v i x)) 1 ((2 : ℝ) ^ R i)) :
    Ex (lawX (fun i => Slice.tailU (a i) (q i) (e i))) (fun i => e i + 1) (fun _ b => 1 + (b : ℝ)) k
        Φ (fun _ => 1) ≤
      Ex (hybLaw q e R a keep) (hybB e R keep) (hybVal keep)
        k Φ (fun _ => 1) := by
  have hqR : ∀ i, (2 : ℝ) ≤ q i := fun i => by exact_mod_cast hq i
  have hx0 : ∀ i, (0 : ℝ) < 1 / (q i : ℝ) := fun i => by have := hqR i; positivity
  have hx2 : ∀ i, 1 / (q i : ℝ) ≤ 1 / 2 := fun i =>
    one_div_le_one_div_of_le (by norm_num) (hqR i)
  have hanti : ∀ i, Antitone (Slice.tailU (a i) (q i) (e i)) := fun i =>
    Slice.tailU_antitone _ (ha0 i) (ha1 i) _ _ (by have := hq i; omega)
  have hR' : ∀ i, (e i : ℝ) + 1 ≤ (2 : ℝ) ^ R i := fun i => by exact_mod_cast hR i
  apply majorize (fun i => (2 : ℝ) ^ R i)
  · intro K b _
    simp only [lawX]
    linarith [hanti K (Nat.le_succ b)]
  · intro K b _
    unfold hybLaw
    split_ifs
    · simp only [lawX]; linarith [hanti K (Nat.le_succ b)]
    · exact piY_nonneg _ _ (ha0 K) (ha1 K) (hx0 K).le (hx2 K) _ _
  · intro K b hb
    have hb' : (b : ℝ) ≤ e K := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hb)
    constructor
    · have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      linarith
    · linarith [hR' K]
  · intro K y hy
    unfold hybB at hy; unfold hybVal
    split_ifs at hy ⊢ with hk
    · have hb' : (y : ℝ) ≤ e K := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hy)
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) y,hR' K]
    · exact ⟨one_le_pow₀ (by norm_num),pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (mem_range.1 hy))⟩
  · intro K F hF
    unfold hybB hybLaw hybVal
    split_ifs with hk
    · exact le_rfl
    · apply paper_dyadic (Slice.tailU (a K) (q K) (e K)) (e K + 1) (hanti K)
        (fun b => Slice.tailU_nonneg _ (ha0 K) _ _ _) (Slice.tailU_zero _ _ _)
        (Slice.tailU_top _ _ _) (a K) (1 / (q K : ℝ)) (ha0 K) (hx0 K) (hx2 K)
      · intro c hc
        unfold Slice.tailU
        rw [if_neg (by omega)]
        split_ifs
        · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          rw [Nat.add_sub_cancel]
          have hq0 : (q K : ℝ) ≠ 0 := by linarith [hqR K]
          refine le_of_eq ?_
          rw [one_div_pow, pow_succ]
          field_simp
        · rw [mul_zero]; exact mul_nonneg (ha0 K) (pow_nonneg (hx0 K).le _)
      · intro b hb
        have hb' : (b : ℝ) ≤ e K := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hb)
        linarith [hR' K]
      · exact hF
  · exact hΦ
  · intro i; exact ⟨le_rfl, one_le_pow₀ (by norm_num)⟩

theorem hybrid_majorize_vector (q e R : ℕ → ℕ) (a : ℕ → ℝ) (keep : ℕ → Bool) (Φ : (ℕ → ℝ) → ℝ) (k : ℕ) (hq : ∀ i, 2 ≤ q i)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hR : ∀ i, e i + 1 ≤ 2 ^ R i)
    (hΦ : ∀ i v, InBox (fun i => (2 : ℝ) ^ R i) v → ChordMono (fun x => Φ (Function.update v i x)) 1 ((2 : ℝ) ^ R i)) :
    Ex (hybLaw q e R a keep) (hybB e R keep) (hybVal keep) k
        Φ (fun _ => 1) ≤
      Ex (fun i y => piY (a i) (1 / (q i : ℝ)) (R i) y) (fun i => R i + 1) (fun _ y => (2 : ℝ) ^ y)
        k Φ (fun _ => 1) := by
  have hqR : ∀ i, (2 : ℝ) ≤ q i := fun i => by exact_mod_cast hq i
  have hx0 : ∀ i, (0 : ℝ) < 1 / (q i : ℝ) := fun i => by have := hqR i; positivity
  have hx2 : ∀ i, 1 / (q i : ℝ) ≤ 1 / 2 := fun i =>
    one_div_le_one_div_of_le (by norm_num) (hqR i)
  have hanti : ∀ i, Antitone (Slice.tailU (a i) (q i) (e i)) := fun i =>
    Slice.tailU_antitone _ (ha0 i) (ha1 i) _ _ (by have := hq i; omega)
  have hR' : ∀ i, (e i : ℝ) + 1 ≤ (2 : ℝ) ^ R i := fun i => by exact_mod_cast hR i
  apply majorize (fun i => (2 : ℝ) ^ R i)
  · intro K b _
    unfold hybLaw
    split_ifs
    · simp only [lawX]; linarith [hanti K (Nat.le_succ b)]
    · exact piY_nonneg _ _ (ha0 K) (ha1 K) (hx0 K).le (hx2 K) _ _
  · intro K b _
    exact piY_nonneg _ _ (ha0 K) (ha1 K) (hx0 K).le (hx2 K) _ _
  · intro K y hy
    unfold hybB at hy; unfold hybVal
    split_ifs at hy ⊢ with hk
    · have hb' : (y : ℝ) ≤ e K := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hy)
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) y,hR' K]
    · exact ⟨one_le_pow₀ (by norm_num),pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (mem_range.1 hy))⟩
  · intro K y hy
    constructor
    · exact one_le_pow₀ (by norm_num)
    · exact pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (mem_range.1 hy))
  · intro K F hF
    unfold hybB hybLaw hybVal
    split_ifs with hk
    · apply paper_dyadic (Slice.tailU (a K) (q K) (e K)) (e K + 1) (hanti K)
        (fun b => Slice.tailU_nonneg _ (ha0 K) _ _ _) (Slice.tailU_zero _ _ _)
        (Slice.tailU_top _ _ _) (a K) (1 / (q K : ℝ)) (ha0 K) (hx0 K) (hx2 K)
      · intro c hc
        unfold Slice.tailU
        rw [if_neg (by omega)]
        split_ifs
        · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          rw [Nat.add_sub_cancel]
          have hq0 : (q K : ℝ) ≠ 0 := by linarith [hqR K]
          refine le_of_eq ?_
          rw [one_div_pow, pow_succ]
          field_simp
        · rw [mul_zero]; exact mul_nonneg (ha0 K) (pow_nonneg (hx0 K).le _)
      · intro b hb
        have hb' : (b : ℝ) ≤ e K := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hb)
        linarith [hR' K]
      · exact hF
    · exact le_rfl
  · exact hΦ
  · intro i; exact ⟨le_rfl, one_le_pow₀ (by norm_num)⟩

section
variable {ι : Type*} {κ : Type*} [DecidableEq κ]
variable (Rc : ℕ → Type) [∀ i, Fintype (Rc i)] [∀ i, DecidableEq (Rc i)] [∀ i, Nonempty (Rc i)]
variable (Y : ℕ → Type) [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]

variable {Rc Y}
variable {nC K : ℕ} {I : Finset ι} {cls : ι → SClass (Space Unit Rc nC) Y}
variable {q e P t R : ℕ → ℕ} {key : ι → κ} {Acore : ι → (i : ℕ) → Finset (Rc i)}
variable {cpart : ι → Finset ℕ} {parts : Finset (Finset ℕ)} {mult : Finset ℕ → ℕ}


open Classical in
theorem stage_le_hybrid (h : GridHyp Rc Y nC K I cls q e P t R key Acore cpart parts mult) (k : ℕ) (keep : ℕ→Bool)
    (Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (hΦcongr : ∀ I I' : ℕ → ℝ, (∀ c < nC, I c = I' c) → Φ I = Φ I')
    (hΦvec : ∀ Ic v v', (∀ i < k, v i = v' i) → Φ Ic v = Φ Ic v')
    (hΦchord : ∀ Ic : ℕ → ℝ, (∀ c, 0 ≤ Ic c) → ∀ i v,
      InBox (fun i => (2 : ℝ) ^ R i) v → ChordMono (fun x => Φ Ic (Function.update v i x)) 1 ((2 : ℝ) ^ R i))
    (hcnt : ∀ βc β : ℕ → ℕ, (∀ c, βc c ≤ 1) →
      phi (P k) (t k) ((((I.filter fun l => (cls l).stage = some k).filter fun l =>
        (∀ i < k, (cls l).d i ≤ β i) ∧ ∀ c ∈ cpart l, 1 ≤ βc c).image key).card : ℝ) ≤
      Φ (fun c => (βc c : ℝ)) (fun i => 1 + (β i : ℝ))) :
    rep (mu (mCore Rc nC) (coverAt I cls) (deltaS P t)) (uTail q e (deltaS P t)) (fun i => e i + 1)
        (I.filter (fun l => (cls l).stage = some k)) (fun l => ind (cls l).F)
        (fun l => effD (cls l)) (deltaS P t k) k ({()} : Finset Unit) (fun _ => 1)
        (fun _ l => 1 / (q k : ℝ) ^ (cls l).d k) / (1 - deltaS P t k) ≤
      Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) nC
        (fun I => Ex (hybLaw q e R (aq q (deltaS P t)) keep) (hybB e R keep) (hybVal keep) k
          (Φ I) (fun _ => 1)) (fun _ => 0) := by
  set δ := deltaS P t
  set s := I.filter (fun l => (cls l).stage = some k)
  set w : ι → ℝ := fun l => 1 / (q k : ℝ) ^ (cls l).d k
  have hw : ∀ l, 0 ≤ w l := fun l => by simp only [w]; positivity
  have hanti : ∀ i, Antitone (uTail q e δ i) := fun i =>
    tailU_antitone _ (h.aq_mem i).1 (h.aq_mem i).2 _ _ (by have := h.q_two i; omega)
  have hπX : ∀ i, ∀ b ∈ range (e i + 1), 0 ≤ lawX (uTail q e δ) i b := fun i b _ => by
    simp only [lawX]; linarith [hanti i (Nat.le_succ b)]
  have hπC : ∀ i, ∀ b ∈ range 2, 0 ≤ lawC Rc i b := fun i b _ => lawC_nonneg Rc i b
  -- 1. `rep` as an expectation
  rw [rep_eq_Ex (mCore Rc nC) (uTail q e δ) (fun i => e i + 1) s (fun l => ind (cls l).F)
    (fun l => effD (cls l)) (δ k) (mu (mCore Rc nC) (coverAt I cls) δ) rfl (fun _ => 0)]
  simp only [sum_singleton, one_mul]
  -- 2. the core sum inside
  rw [← Ex_sum (lawX (uTail q e δ)) (fun i => e i + 1) (fun _ b => (b : ℝ)) univ (mCore Rc nC)]
  -- 3. align the core
  have h3 : ∀ v : ℕ → ℝ, ∑ ω, mCore Rc nC ω *
      pos (∑ l ∈ s, w l * alignInd (fun l => effD (cls l)) l k v * ind (cls l).F ω - δ k) ≤
      Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) nC
        (fun Ic => pos (∑ l ∈ s, (w l * alignInd (fun l => effD (cls l)) l k v) *
          alignInd (fun l => dcore (cpart l)) l nC Ic - δ k)) (fun _ => 0) := by
    intro v
    refine le_trans (le_of_eq ?_) (core_align Rc nC s
      (fun l => w l * alignInd (fun l => effD (cls l)) l k v)
      (fun l _ => mul_nonneg (hw l) (alignInd_nonneg _ _ _ _)) Acore cpart
      (fun l hl i hi => h.core_digit l (mem_filter.1 hl).1 k (mem_filter.1 hl).2 i hi) (δ k)
      (fun _ => 0))
    apply sum_congr rfl
    intro ω _
    have hin : ∀ l ∈ s, w l * alignInd (fun l => effD (cls l)) l k v * ind (cls l).F ω =
        w l * alignInd (fun l => effD (cls l)) l k v * cyl (fun _ : Unit => (1 : ℝ)) (Acore l) nC ω := by
      intro l hl
      obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
      congr 1
      have hind : ind (univ : Finset Unit) = fun _ => (1 : ℝ) := by funext x; simp [ind]
      rw [← hind, cyl_ind]
      unfold ind
      by_cases hω : ω ∈ (cls l).F
      · rw [if_pos hω, if_pos ((h.core_cyl l hlI k hlk ω).1 hω)]
      · rw [if_neg hω, if_neg (fun hc => hω ((h.core_cyl l hlI k hlk ω).2 hc))]
    rw [sum_congr rfl hin]
  refine (div_le_div_of_nonneg_right (Ex_mono_pt _ _ _ hπX k _
    (fun v => Ex (lawC Rc) (fun _ => 2) (fun _ b => (b : ℝ)) nC
        (fun Ic => pos (∑ l ∈ s, (w l * alignInd (fun l => effD (cls l)) l k v) *
          alignInd (fun l => dcore (cpart l)) l nC Ic - δ k)) (fun _ => 0))
    _ fun β _ => h3 _) (by linarith [(h.delta_lt k).2])).trans ?_
  -- 4. Fubini
  rw [Ex_comm (lawX (uTail q e δ)) (fun i => e i + 1) (fun _ b => (b : ℝ)) (lawC Rc) (fun _ => 2)
    (fun _ b => (b : ℝ)) nC k
    (fun v Ic => pos (∑ l ∈ s, (w l * alignInd (fun l => effD (cls l)) l k v) *
          alignInd (fun l => dcore (cpart l)) l nC Ic - δ k))]
  rw [Ex_div]
  apply Ex_mono_pt _ _ _ hπC nC
  intro βc hβc
  set Ic := fillv (fun _ b => (b : ℝ)) βc nC (fun _ => 0)
  have hIc0 : ∀ i, 0 ≤ Ic i := fun i => by
    simp only [Ic, fillv]; split_ifs <;> simp
  -- the core values restricted to `{0, 1}`
  set βc' : ℕ → ℕ := fun c => if c < nC then βc c else 0
  have hβc' : ∀ c, βc' c ≤ 1 := fun c => by
    simp only [βc']; split_ifs with hc
    · have := hβc c hc; omega
    · omega
  have hIc : ∀ c < nC, Ic c = (βc' c : ℝ) := fun c hc => by
    simp only [Ic, βc', fillv, if_pos hc]
  have hΦI : Φ Ic = Φ (fun c => (βc' c : ℝ)) := hΦcongr _ _ hIc
  rw [Ex_div]
  -- 5. the count, pointwise
  refine le_trans (Ex_le_Ex (lawX (uTail q e δ)) (fun i => e i + 1) (fun _ b => (b : ℝ))
    (fun _ b => 1 + (b : ℝ)) hπX k _
    (Φ Ic) _ (fun _ => 1) ?_) ?_
  · intro β _
    have hv : Φ Ic (fillv (fun _ b => 1 + (b : ℝ)) β k (fun _ => 1)) = Φ Ic (fun i => 1 + (β i : ℝ)) :=
      hΦvec _ _ _ fun i hi => fillv_lt _ _ _ _ hi
    rw [hv]
    -- the activity of a class
    set cond : ι → Prop := fun l =>
      (∀ i < k, (cls l).d i ≤ β i) ∧ ∀ c ∈ cpart l, 1 ≤ βc' c
    set act : ι → ℝ := fun l => if cond l then 1 else 0
    have hact : ∀ l ∈ s, alignInd (fun l => effD (cls l)) l k
        (fillv (fun _ b => (b : ℝ)) β k (fun _ => 0)) *
        alignInd (fun l => dcore (cpart l)) l nC Ic = act l := by
      intro l hl
      obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
      rw [alignInd_fill _ _ _ _ _ k le_rfl, alignIndC_eq cpart l nC Ic hIc0 (h.cpart_sub l hlI)]
      have e1 : (∀ i < k, effD (cls l) i ≤ β i) ↔ ∀ i < k, (cls l).d i ≤ β i := by
        constructor <;> intro H i hi <;> have := H i hi <;>
          simpa [effD_of_stage hlk, hi] using this
      have e2 : ∏ c ∈ cpart l, (if (1 : ℝ) ≤ Ic c then (1 : ℝ) else 0) =
          if ∀ c ∈ cpart l, 1 ≤ βc' c then 1 else 0 := by
        rw [← prod_boole]
        apply prod_congr rfl
        intro c hc
        rw [hIc c (mem_range.1 (h.cpart_sub l hlI hc))]
        simp only [Nat.one_le_cast]
      rw [e2]
      simp only [act, cond]
      by_cases h1 : ∀ i < k, effD (cls l) i ≤ β i
      · by_cases h2 : ∀ c ∈ cpart l, 1 ≤ βc' c
        · rw [if_pos h1, if_pos h2, if_pos ⟨e1.1 h1, h2⟩, one_mul]
        · rw [if_pos h1, if_neg h2, if_neg (fun H => h2 H.2), mul_zero]
      · rw [if_neg h1, zero_mul, if_neg (fun H : (∀ i < k, (cls l).d i ≤ β i) ∧
          ∀ c ∈ cpart l, 1 ≤ βc' c => h1 (e1.2 H.1))]
    have hsum : ∑ l ∈ s, w l * alignInd (fun l => effD (cls l)) l k
          (fillv (fun _ b => (b : ℝ)) β k (fun _ => 0)) *
          alignInd (fun l => dcore (cpart l)) l nC Ic =
        ∑ l ∈ s, w l * act l :=
      sum_congr rfl fun l hl => by rw [mul_assoc, hact l hl]
    rw [hsum, show δ k = (t k : ℝ) / (2 * (P k : ℝ)) from rfl, hΦI]
    have hPpos : (0 : ℝ) < P k := by exact_mod_cast h.P_pos k
    refine le_trans (count_phi s w act key (P k) (t k) _ hPpos (by linarith [h.d_pos k])
      ?_ ?_ ?_ le_rfl) ?_
    · -- fibre weights
      intro κ0 _
      apply fibre_weight (q k) (P k) (h.q_two k) (h.P_eq k) _ (fun l => (cls l).d k)
      · intro l hl
        obtain ⟨hl, -⟩ := mem_filter.1 hl
        obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
        exact h.exp_pos k l hlI hlk
      · intro hqP l hl
        obtain ⟨hl, -⟩ := mem_filter.1 hl
        obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
        exact ((h.prefix_ok l hlI k hlk k le_rfl).1).trans (h.exp_one k hqP)
      · intro l hl l' hl' hd
        obtain ⟨hl, hk1⟩ := mem_filter.1 hl
        obtain ⟨hl', hk2⟩ := mem_filter.1 hl'
        obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
        obtain ⟨hlI', hlk'⟩ := mem_filter.1 hl'
        exact h.key_exp k l hlI l' hlI' hlk hlk' (hk1.trans hk2.symm) hd
    · intro l _
      simp only [act]; split_ifs <;> simp
    · intro l hl l' hl' hkey
      obtain ⟨hlI, hlk⟩ := mem_filter.1 hl
      obtain ⟨hlI', hlk'⟩ := mem_filter.1 hl'
      obtain ⟨hd, hc⟩ := h.key_prev k l hlI l' hlI' hlk hlk' hkey
      have : cond l ↔ cond l' := by
        simp only [cond, hc]
        constructor
        · rintro ⟨H1, H2⟩; exact ⟨fun i hi => (hd i hi) ▸ H1 i hi, H2⟩
        · rintro ⟨H1, H2⟩; exact ⟨fun i hi => (hd i hi).symm ▸ H1 i hi, H2⟩
      simp only [act]
      by_cases hl1 : cond l
      · rw [if_pos hl1, if_pos (this.1 hl1)]
      · rw [if_neg hl1, if_neg (fun H => hl1 (this.2 H))]
    · -- the count
      have hf : s.filter (fun l => act l = 1) = s.filter cond := by
        apply filter_congr
        intro l _
        simp only [act]; split_ifs with H <;> simp [H]
      rw [hf]
      exact hcnt βc' β hβc'
  · -- 6. the dyadic majorization
    exact stage_majorize_hybrid q e R (aq q δ) keep (Φ Ic) k h.q_two
      (fun i => (h.aq_mem i).1) (fun i => (h.aq_mem i).2) h.R_ge
      (hΦchord Ic hIc0)


end
end NDCS.GridCase

