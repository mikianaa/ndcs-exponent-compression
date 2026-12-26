import NDCSGeneral.Mixed7Charge
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
set_option maxHeartbeats 0

/- Multiplicativity proof reused from NDCS/TailAssembly.lean (Yu Hashimoto, MIT). -/
section ex
variable (π : ℕ → ℕ → ℝ) (B : ℕ → ℕ) (val : ℕ → ℕ → ℝ) (g : ℕ → ℝ → ℝ)

/-- The one-dimensional expectation of `g i` under the law of coordinate `i`. -/
def mixedEx1 (i : ℕ) : ℝ := ∑ b ∈ range (B i), π i b * g i (val i b)

/-- Integrating the first `K` coordinates of `∏_{i<N} g_i(v_i)` (`K ≤ N`) replaces the first `K`
factors by their expectations. -/
theorem mixedEx_prod_aux (N : ℕ) :
    ∀ K, K ≤ N → ∀ v, Ex π B val K (fun v' => ∏ i ∈ range N, g i (v' i)) v
      = (∏ i ∈ range K, mixedEx1 π B val g i) * ∏ i ∈ Ico K N, g i (v i)
  | 0, _, v => by
    show (∏ i ∈ range N, g i (v i)) = _
    rw [range_zero, prod_empty, one_mul, range_eq_Ico]
  | K + 1, hK, v => by
    simp only [Ex]
    have hupd : ∀ b, ∏ i ∈ Ico K N, g i (Function.update v K (val K b) i)
        = g K (val K b) * ∏ i ∈ Ico (K + 1) N, g i (v i) := by
      intro b
      rw [prod_eq_prod_Ico_succ_bot (by omega), Function.update_self]
      congr 1
      apply prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (by rw [mem_Ico] at hi; omega)]
    simp only [mixedEx_prod_aux N K (by omega), hupd]
    rw [prod_range_succ, mixedEx1, mul_sum, sum_mul]
    apply sum_congr rfl
    intro b _
    ring

/-- **Multiplicativity.** The expectation over the independent coordinates `0, …, K-1` of
`∏_{i<K} g_i(v_i)` is the product of the one-dimensional expectations. -/
theorem mixedEx_prod (K : ℕ) (v : ℕ → ℝ) :
    Ex π B val K (fun v' => ∏ i ∈ range K, g i (v' i)) v = ∏ i ∈ range K, mixedEx1 π B val g i := by
  rw [mixedEx_prod_aux π B val g K K le_rfl v, Ico_self, prod_empty, mul_one]


end ex

theorem alignInd_prod_binary {ι : Type*} (need : ι→ℕ→Bool) (l : ι) (v : ℕ→ℝ)
    (hv : BinaryVec v) : ∀ k,
    alignInd (binaryDepth need) l k v=∏ i∈range k,if need l i then v i else 1
  | 0=>by simp [alignInd]
  | k+1=>by
    rw [alignInd,alignInd_prod_binary need l v hv k,prod_range_succ]
    have h : (if ((binaryDepth need l k:ℕ):ℝ)≤v k then (1:ℝ) else 0) =
        if need l k then v k else 1 := by
      rcases hv k with h|h <;> cases hn : need l k <;> simp [binaryDepth,hn,h]
    rw [h]

theorem aligned_expect_prod {ι : Type*} (need : ι→ℕ→Bool) (l : ι) (a : ℕ→ℝ)
    (ha : ∀ i,0≤a i ∧ a i≤1) (k : ℕ) :
    Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k
      (alignInd (binaryDepth need) l k) (fun _=>0)=∏ i∈previousKey need k l,a i := by
  classical
  let g := fun i x=>if need l i then x else (1:ℝ)
  have he : Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k
      (alignInd (binaryDepth need) l k) (fun _=>0)=
      Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k
        (fun v=>∏ i∈range k,g i (v i)) (fun _=>0) := by
    apply le_antisymm <;> apply binaryEx_mono a ha _ _ _ k _ (fun _=>Or.inl rfl)
    · intro v hv; exact (alignInd_prod_binary need l v hv k).le
    · intro v hv; exact (alignInd_prod_binary need l v hv k).ge
  rw [he,mixedEx_prod]
  unfold previousKey
  rw [prod_filter]
  apply prod_congr rfl
  intro i hi
  cases hn : need l i <;> norm_num [mixedEx1,g,hn,binPt,sum_range_succ']

theorem aligned_exception_expect {ι : Type*} (I : Finset ι) (need : ι→ℕ→Bool) (a : ℕ→ℝ)
    (ha : ∀ i,0≤a i ∧ a i≤1) (k : ℕ) :
    a k * Ex (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) k
      (fun v=>∑ l∈I,alignInd (binaryDepth need) l k v) (fun _=>0)=
      ∑ l∈I,∏ i∈insert k (previousKey need k l),a i := by
  classical
  have he := Ex_sum (fun i b=>binPt (a i) b) (fun _=>2) (fun _ b=>(b:ℝ)) I (fun _=>1) (fun l v=>alignInd (binaryDepth need) l k v) k (fun _=>0)
  simp only [one_mul] at he
  rw [he,mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [aligned_expect_prod need l a ha k,prod_insert]
  simp [previousKey]

/-- The total weight of distinct supports which contain four fixed required
    indices, bounded by the unconstrained subset product. -/
theorem exceptional_support_sum {ι : Type*} (I : Finset ι)
    (key : ι→Finset ℕ) (hinj : Set.InjOn key I) (Q R : Finset ℕ)
    (hkey : ∀ l∈I,key l⊆R) (hQ : ∀ l∈I,Q⊆key l)
    (a : ℕ→ℝ) (ha : ∀ i,0≤a i) :
    (∑ l∈I,∏ i∈key l,a i)≤(∏ i∈Q,a i)*(∏ i∈R,(1+a i)) := by
  classical
  let f := fun l=>(key l)\Q
  have hf : Set.InjOn f I := by
    intro l hl m hm hh
    apply hinj hl hm
    have he (x : ι) (hx : x∈I) : key x=Q∪f x := by
      ext i
      simp [f]
      have h := hQ x hx
      tauto
    rw [he l hl,he m hm,hh]
  have he (l : ι) (hl : l∈I) : (∏ i∈key l,a i)=(∏ i∈Q,a i)*(∏ i∈f l,a i) := by
    rw [←prod_sdiff (hQ l hl)]
    simp [f,mul_comm]
  calc
    _ = ∑ l∈I,(∏ i∈Q,a i)*(∏ i∈f l,a i) := sum_congr rfl he
    _ = (∏ i∈Q,a i)*(∑ l∈I,∏ i∈f l,a i) := by rw [mul_sum]
    _ = (∏ i∈Q,a i)*(∑ S∈I.image f,∏ i∈S,a i) := by rw [sum_image (fun _ h₁ _ h₂ h=>hf h₁ h₂ h)]
    _ ≤ (∏ i∈Q,a i)*(∑ S∈R.powerset,∏ i∈S,a i) := by
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _=>ha i)
      apply sum_le_sum_of_subset_of_nonneg
      · intro S hS
        obtain ⟨l,hl,rfl⟩ := mem_image.mp hS
        exact mem_powerset.mpr ((sdiff_subset).trans (hkey l hl))
      · intro S hS _
        exact prod_nonneg fun i _=>ha i
    _ = _ := by
      congr 1
      exact (prod_one_add R).symm

end NDCSGeneral
