/- Replace each actual prime in a certified block by its lower endpoint:
   the threshold decreases and Bernoulli success probability increases.
   This upper comparison never changes the CRT coordinates. -/
import NDCSGeneral.SublistNumeric

namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid

theorem pointRowCost_stage_mono (rows : List Row) {t d t' d' j : ℕ}
    (ht : t'≤t) (hd : d'≤d) (hd' : 0<d') :
    pointRowCost rows t d j≤pointRowCost rows t' d' j := by
  induction rows with
  | nil => simp [pointRowCost]
  | cons ρ rs ih =>
    change (ρ.w:ℝ)*rowPhi t d ρ.r ρ.h j+pointRowCost rs t d j≤
      (ρ.w:ℝ)*rowPhi t' d' ρ.r ρ.h j+pointRowCost rs t' d' j
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ih
    unfold rowPhi NDCS.pos
    have htr : (t':ℝ)≤t := by exact_mod_cast ht
    have hdr : (d':ℝ)≤d := by exact_mod_cast hd
    have hdR : (0:ℝ)<d' := by exact_mod_cast hd'
    have hm : max (2*(ρ.h:ℝ)*2^j-t-2*ρ.r) 0 ≤ max (2*(ρ.h:ℝ)*2^j-t'-2*ρ.r) 0 :=
      max_le_max (by linarith) le_rfl
    refine (div_le_div_of_nonneg_right hm (by linarith : (0:ℝ)≤d)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hdR hdr

theorem transition_mono_prob (a b x y : ℝ) (hab : a≤b) (hxy : x≤y) :
    (1-a)*x+a*y≤(1-b)*x+b*y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hxy)]

theorem costFrom_replace_head (rows : List Row) (t d t' d' : ℕ) (ss : List Stage)
    (ht : t'≤t) (hd : d'≤d) (hd' : 2≤d') (hss : ∀ s∈ss,2≤s.2) (j : ℕ) :
    costFrom rows ((t,d)::ss) j≤costFrom rows ((t',d')::ss) j := by
  have hq : (0:ℝ)<d' := by exact_mod_cast (by omega : 0<d')
  have hqr : (d':ℝ)≤d := by exact_mod_cast hd
  have hprob : 2/(d:ℝ)≤2/(d':ℝ) := div_le_div_of_nonneg_left (by norm_num) hq hqr
  have hmono := costFrom_mono rows ss hss j (j+1) (by omega)
  have h := transition_mono_prob _ _ _ _ hprob hmono
  have hc := pointRowCost_stage_mono rows (j:=j) ht hd (by omega : 0<d')
  simp only [costFrom]
  linarith

theorem costFrom_append_mono (rows : List Row) (xs ys zs : List Stage)
    (hxs : ∀ s∈xs,2≤s.2) (h : ∀ j,costFrom rows ys j≤costFrom rows zs j) :
    ∀ j,costFrom rows (xs++ys) j≤costFrom rows (xs++zs) j := by
  induction xs with
  | nil => simpa using h
  | cons s xs ih =>
    rcases s with ⟨t,d⟩
    have hd := hxs (t,d) List.mem_cons_self
    have hss : ∀ s∈xs,2≤s.2 := fun s hs => hxs s (List.mem_cons_of_mem _ hs)
    have hdR : (2:ℝ)≤d := by exact_mod_cast hd
    have hp : (2:ℝ)/d≤1 := (div_le_one (by linarith : (0:ℝ)<d)).2 hdR
    intro j
    simp only [List.cons_append,costFrom]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih hss j) (by linarith)))
      (mul_le_mul_of_nonneg_left (ih hss (j+1)) (by positivity))

theorem costFrom_block_fill (rows : List Row) (qs : List ℕ) (lo N : ℕ)
    (hlo : 2≤lo) (hq : ∀ q∈qs,lo≤q) (hlen : qs.length≤N)
    (ys : List Stage) (hy : ∀ s∈ys,2≤s.2) (j : ℕ) :
    costFrom rows ((qs.map fun q => (q,q))++ys) j≤
      costFrom rows (List.replicate N (lo,lo)++ys) j := by
  have hfill : ∀ q∈qs,2≤q := fun q h => hlo.trans (hq q h)
  have hmain : ∀ j,costFrom rows ((qs.map fun q => (q,q))++ys) j≤
      costFrom rows (List.replicate qs.length (lo,lo)++ys) j := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have hq' := hq q List.mem_cons_self
      have hqs := fun q' h => hq q' (List.mem_cons_of_mem _ h)
      have hfill' := fun q' h => hfill q' (List.mem_cons_of_mem _ h)
      have hss : ∀ s∈(qs.map fun q => (q,q))++ys,2≤s.2 := by
        intro s hs
        rcases List.mem_append.mp hs with ha|ha
        · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha; exact hfill' p hp
        · exact hy _ ha
      intro j
      simp only [List.map_cons,List.cons_append,List.length_cons,List.replicate_succ]
      refine (costFrom_replace_head rows q q lo lo _ hq' hq' hlo hss j).trans ?_
      exact costFrom_append_mono rows [(lo,lo)] _ _ (by simp [hlo])
        (ih hqs (by simp at hlen; omega) hfill') j
  refine (hmain j).trans ?_
  apply costFrom_sublist
  · have hr : (List.replicate qs.length (lo,lo)).Sublist (List.replicate N (lo,lo)) := by
      rw [← Nat.add_sub_of_le hlen, List.replicate_add]
      exact List.sublist_append_left _ _
    exact hr.append_right _
  · intro s hs
    rcases List.mem_append.mp hs with ha|ha
    · have he := List.eq_of_mem_replicate ha
      simpa [he] using hlo
    · exact hy _ ha

end NDCSGeneral
