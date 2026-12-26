/- Uniform initial two-core charge: no singleton survives and
   each core-only pair word hits a single cell of the rectangle. -/
import NDCSGeneral.TwoCoreCount
import NDCSGeneral.TwoCoreWords

namespace NDCSGeneral
open NDCS Finset

variable {ι : Type*} {Y : ℕ → Type} [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]

theorem core_pair_charge (s : Finset ι) (last : ι → ℕ) (need : ι → ℕ → Bool)
    (digit : ι → (i : ℕ) → Y i) (δ : ℕ → ℝ) (r₁ r₂ N : ℕ)
    (hcard₁ : Fintype.card (Y 0)=r₁) (hcard₂ : Fintype.card (Y 1)=r₂)
    (hδ0 : δ 0=0) (hδ1 : δ 1=0) (hlast : ∀ l∈s, 1≤last l)
    (hneed : ∀ l∈atStage s last 1, need l 0=true)
    (hN : (atStage s last 1).card≤N) :
    stageHit (fun _ : PUnit => 1) (patternHit s last need digit) δ 0+
      stageHit (fun _ : PUnit => 1) (patternHit s last need digit) δ 1 ≤
        (N:ℝ)/((r₁:ℝ)*r₂) := by
  classical
  let C := patternHit s last need digit
  have hC0 (x : Space PUnit Y 0) : C 0 x=∅ :=
    patternHit_zero s last need digit hlast x
  have hpos₁ : (0:ℝ)<r₁ := by
    rw [← hcard₁]
    exact_mod_cast Fintype.card_pos
  have hpos₂ : (0:ℝ)<r₂ := by
    rw [← hcard₂]
    exact_mod_cast Fintype.card_pos
  have hz : stageHit (fun _ : PUnit => 1) C δ 0=0 := by
    unfold stageHit
    apply sum_eq_zero
    intro x _
    rw [hC0,hδ0]
    simp [hit,frac]
  rw [hz,zero_add]
  have hmu (x : Space PUnit Y 1) :
      mu (fun _ : PUnit => 1) C δ 1 x=1/(r₁:ℝ) := by
    change 1*weight (δ 0) (C 0 x.1) x.2=_
    rw [hC0,hδ0]
    simp [weight,frac,hcard₁]
  have hh (x : Space PUnit Y 1) : hit (δ 1) (C 1 x) = ((C 1 x).card:ℝ)/(r₂:ℝ) := by
    rw [hδ1]
    unfold hit frac
    rw [hcard₂,sub_zero,sub_zero,div_one,max_eq_left (by positivity)]
  unfold stageHit
  change (∑ x : Space PUnit Y 1, mu (fun _ : PUnit => 1) C δ 1 x *
      hit (δ 1) (C 1 x)) ≤ _
  simp_rw [hmu,hh]
  have hb (x : Space PUnit Y 1) : ((C 1 x).card:ℝ)≤
      ∑ l∈atStage s last 1, patternMatch need digit l 1 x :=
    patternHit_count s last need digit 1 x
  calc _ ≤ ∑ x : Space PUnit Y 1, (1/(r₁:ℝ)) *
      ((∑ l∈atStage s last 1, patternMatch need digit l 1 x)/(r₂:ℝ)) :=
      sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hb x) hpos₂.le) (by positivity))
    _ = (∑ l∈atStage s last 1, ∑ x : Space PUnit Y 1, patternMatch need digit l 1 x)/
        ((r₁:ℝ)*r₂) := by
      calc _ = ∑ x : Space PUnit Y 1,
          (∑ l∈atStage s last 1, patternMatch need digit l 1 x)/((r₁:ℝ)*r₂) := by
            apply sum_congr rfl
            intro x _
            ring
        _ = _ := by rw [← sum_div,sum_comm]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hsingle (l : ι) (hl : l∈atStage s last 1) :
          ∑ x : Space PUnit Y 1, patternMatch need digit l 1 x=1 := by
        change ∑ x : PUnit × Y 0, (1:ℝ)*(if x.2∈patternDigits need digit l 0 then 1 else 0)=1
        simp [patternDigits,hneed l hl]
        have he : (univ : Finset (PUnit × Y 0)).filter (fun x => x.2=digit l 0) =
            {(PUnit.unit,digit l 0)} := by
          ext x
          simp only [mem_filter,mem_univ,true_and,mem_singleton]
          constructor
          · intro h; exact Prod.ext (Subsingleton.elim _ _) h
          · intro h; exact congrArg Prod.snd h
        rw [he,card_singleton]
      rw [sum_congr rfl hsingle]
      simp
      exact_mod_cast hN

end NDCSGeneral
