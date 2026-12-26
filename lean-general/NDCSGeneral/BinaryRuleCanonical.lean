import NDCSGeneral.RuleRoleBridge
namespace NDCSGeneral
open NDCS Finset CertStep GridCert
open NDCS.ListProg

theorem canonical_binary_rule (kind : RuleKind) (prob : ℕ → ℝ)
    (k c b x y t d L : ℕ) (ρ : ℕ → Role)
    (hc : c+x≤kind.nC) (hb : b+y≤kind.nL) (hxy : x+y≤1)
    (hp01 : ∀ i,0≤prob i ∧ prob i≤1)
    (hprob : ∀ m s,3≤m → m≤6 → m<s → s<k → prob s≤prob m)
    (hcn : (before k).countP (fun i => decide (ρ i=.centre))=c)
    (hln : (before k).countP (fun i => decide (ρ i=.leaf))=b) :
    bexp (posList (before k) prob ρ) (gCost kind x y 0 t d L) ≤
      bexp (posList (before k) prob (canonRole 3 c b)) (gCost kind x y 0 t d L) := by
  have hC : c≤1 := (by have h := RuleKind.nC_le_one kind; omega)
  have hB : b≤3 := by have h := rk_nL_le kind; omega
  refine canon_le k 3 c b prob (gCost kind x y 0 t d L) (by decide : 3≤3 ∧ 3≤5) hC hB hp01 hprob ρ hcn hln
    (fun i hi _ => (mem_before.mp hi).1) ?_ (Or.inr ⟨?_,?_⟩)
  · intro c' b' j hc' hb'
    exact gCost_LO kind x y 0 t d L c' b' j hxy (by omega) (by omega)
  · intro c' b' j hc' hb'
    exact gCost_CO kind x y t d L c' b' j (by omega) (by omega)
  · intro c' b' j hc' hb'
    exact gCost_CL kind x y t d L c' b' j (by omega) (by omega)

/-- A finite rule's eligible supports bound a binary aligned contribution.
    Each list uses distinct support keys; no full pairwise disjointness
    is required. -/
theorem rule_count_envelope {α : Type*} [DecidableEq α] (r : Rule α) (hr : r.Distinct)
    (A : Finset α) {p : α} (hp : p∉A) (F : Finset (Finset α))
    (hF : ∀ T∈F,T⊆A ∧ r.Permits (insert p T)) :
    2^A.card+3*F.card ≤
      numberNat r.kind (A∩r.centres).card (A∩r.leaves).card
       (if p∈r.centres then 1 else 0) (if p∈r.leaves then 1 else 0)
       (A \ (r.centres∪r.leaves)).card := by
  classical
  rw [Rule.number_eq_card hr A hp]
  have hsub : F⊆(A.powerset.filter fun T => r.Permits (insert p T)) := by
    intro T hT
    exact mem_filter.mpr ⟨mem_powerset.mpr (hF T hT).1,(hF T hT).2⟩
  have h := card_le_card hsub
  omega

end NDCSGeneral
