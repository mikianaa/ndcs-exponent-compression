import NDCSGeneral.SublistNumeric
import NDCSGeneral.BlockChain
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid

theorem rowsExactOn_mono_range (rows : List Row) (t d L M : ℕ)
    (h : L≤M) (v : ℕ → ℝ) (hv : ∀ j,0≤v j) :
    rowsExactOn rows t d (range L) v≤rowsExactOn rows t d (range M) v := by
  rw [rowsExactOn_point,rowsExactOn_point]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun j _ _=>mul_nonneg (hv j) (pointRowCost_nonneg rows t d j))

theorem exactRun_mono_range (rows : List Row) (L M : ℕ) (h : L≤M) :
    ∀ (ss : List Stage) (v : ℕ → ℝ), (∀ s∈ss,2≤s.2) → (∀ j,0≤v j) →
      exactRun rows L ss v≤exactRun rows M ss v
  | [],_,_,_ => by simp [exactRun]
  | (t,d)::ss,v,hd,hv => by
    have hd2 := hd (t,d) List.mem_cons_self
    have hdR : (2:ℝ)≤d := by exact_mod_cast hd2
    have hd0 : (0:ℝ)<d := by linarith
    have hv' := conv_bin_nonneg (2/(d:ℝ)) (by positivity) ((div_le_one hd0).mpr hdR) v hv
    simp only [exactRun]
    exact add_le_add (rowsExactOn_mono_range rows t d L M h v hv)
      (exactRun_mono_range rows L M h ss _ (fun s hs=>hd s (List.mem_cons_of_mem _ hs)) hv')

theorem exactRun_le_full_sublist (rows : List Row) (M n : ℕ) (xs ys : List Stage)
    (h : xs.Sublist ys) (hd : ∀ s∈ys,2≤s.2) (v : ℕ → ℝ) (hv : ∀ j,0≤v j)
    (hs : ∀ j,n<j→v j=0) :
    exactRun rows M xs v≤exactRun rows (n+ys.length+1) ys v := by
  let N := max M (n+xs.length+1)
  have hh := exactRun_mono_range rows M N (le_max_left _ _) xs v (fun s hS=>hd s (h.subset hS)) hv
  have hN : n+xs.length<N := lt_of_lt_of_le (by omega) (le_max_right _ _)
  rw [exactRun_costFrom rows _ xs n v hN hs] at hh
  rw [exactRun_costFrom rows _ ys n v (by omega) hs]
  refine hh.trans (sum_le_sum (fun j _=>?_))
  exact mul_le_mul_of_nonneg_left (costFrom_sublist rows h hd j) (hv j)

theorem sorted_sublist_of_subset (xs ys : List ℕ)
    (hx : xs.Pairwise (·<·)) (hy : ys.Pairwise (·<·)) (hsub : xs⊆ys) : xs.Sublist ys := by
  let zs := ys.filter (fun p=>p∈xs)
  have hz : zs.Pairwise (·<·) := hy.filter _
  have hperm : xs.Perm zs := by
    apply (List.perm_ext_iff_of_nodup hx.nodup hz.nodup).mpr
    intro p
    simp [zs]
    exact fun h=>hsub h
  have he := hperm.eq_of_pairwise' hx hz
  rw [he]
  exact List.filter_sublist

end NDCSGeneral
