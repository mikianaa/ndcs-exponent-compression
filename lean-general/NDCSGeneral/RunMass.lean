import NDCSGeneral.Centre5ThreePrefix
namespace NDCSGeneral
open NDCS CertStep GridCert SquarefreeGrid Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 300000

theorem run_mass_length (rows : List Row) :
    ∀ (ss : List Stage) (u : List ℕ) (acc : ℕ), (run rows ss u acc).1.length=u.length
  | [],_,_ => rfl
  | (t,d)::ss,u,a => by
    simp only [run,force_eq]
    rw [run_mass_length]
    simp [strictList_eq,step_length]

theorem run_mass_sound (rows : List Row) :
    ∀ (ss : List Stage) (u : List ℕ) (acc : ℕ) (v : ℕ → ℝ),
      (∀ s∈ss,2≤s.2) →
      (∀ i<u.length,v i≤u.getD i 0) →
      ∀ i<u.length, lawAfter ss v i≤(run rows ss u acc).1.getD i 0
  | [],_,_,_,_,hv,i,hi => hv i hi
  | (t,d)::ss,u,a,v,hds,hv,i,hi => by
    have hd := hds (t,d) List.mem_cons_self
    have hss : ∀ s∈ss,2≤s.2 := fun s h => hds s (List.mem_cons_of_mem _ h)
    let u' := strictList (step u 1 1 d 1)
    have hlu : u'.length=u.length := by simp [u',strictList_eq,step_length]
    have hv' : ∀ i<u'.length,conv (binPt ((2:ℝ)/d)) v i≤u'.getD i 0 := by
      intro j hj
      rw [hlu] at hj
      have h := step_one_dominates 1 1 d (by omega) (by simpa using hd) u v hv j hj
      simpa [u',strictList_eq] using h
    have ih := run_mass_sound rows ss u' (rowsCost u t d rows a) _ hss hv' i (by rwa [hlu])
    simpa [run,force_eq,lawAfter,u'] using ih

theorem lawAfter_smul (ss : List Stage) (c : ℝ) (v : ℕ → ℝ) :
    lawAfter ss (fun j => c*v j)=fun j => c*lawAfter ss v j := by
  induction ss generalizing v with
  | nil => rfl
  | cons s ss ih =>
    rcases s with ⟨t,d⟩
    simp only [lawAfter]
    have he : conv (binPt ((2:ℝ)/d)) (fun j => c*v j) =
        fun j => c*conv (binPt ((2:ℝ)/d)) v j := by
      funext j; exact conv_smul _ _ _ _
    rw [he,ih]

attribute [local irreducible] run Centre5ThreePrefix.gStages

theorem prefix_mass_upper :
    ∀ j<48,(10^40:ℝ)*lawAfter Centre5ThreePrefix.gStages delta0 j≤
      Centre5ThreePrefix.gSt20.1.getD j 0 := by
  intro j hj
  have hv : ∀ i<(initial (10^40) 48).length,
      (10^40:ℝ)*delta0 i≤(initial (10^40) 48).getD i 0 := by
    intro i hi
    cases i with
    | zero => norm_num [initial,delta0]
    | succ i => simp only [delta0,if_neg (Nat.succ_ne_zero i),mul_zero]; positivity
  have h := run_mass_sound Centre5ThreePrefix.gridRows Centre5ThreePrefix.gStages
      Centre5ThreePrefix.gStart.1 Centre5ThreePrefix.gStart.2 (fun j => (10^40:ℝ)*delta0 j)
      Centre5ThreePrefix.gDenom hv j (by change j<(initial (10^40) 48).length; rw [initial_length _ _ (by decide)]; exact hj)
  rw [lawAfter_smul] at h
  rwa [Centre5ThreePrefix.gRun_all] at h

end NDCSGeneral
