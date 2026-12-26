import NDCSGeneral.BinaryRulePayoff
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
open NDCS.ListProg

def compactKeys (kind : RuleKind) : List (List ℕ) :=
  storeKeys.take (kind.nC+kind.nL+1)

def initCompact (kind : RuleKind) (W L : ℕ) : Store :=
  (compactKeys kind).map fun S => (S,initial W L)

theorem slotSet_compact (kind : RuleKind) (c b : ℕ) (hc : c≤1) (hb : b≤3)
    (hcb : c+b≤kind.nC+kind.nL) :
    slotSet 3 c b∈compactKeys kind := by
  have h : ∀ (c : Fin 2) (b : Fin 4), c.val+b.val≤kind.nC+kind.nL →
      slotSet 3 c.val b.val∈compactKeys kind := by cases kind <;> decide
  exact h ⟨c,by omega⟩ ⟨b,by omega⟩ hcb

def StoreInvC (kind : RuleKind) (ss : List Stage) (W L k : ℕ) (store : Store) : Prop :=
  store.map Prod.fst = compactKeys kind ∧ ∀ e ∈ store, e.2.length = L ∧
    ∀ j < L, (W : ℝ) * lawR (ordProbsB ss e.1 k) j ≤ (e.2.getD j 0 : ℝ)

theorem storeInvC_init (kind : RuleKind) (ss : List Stage) (W L : ℕ) (hL : 1 ≤ L) :
    StoreInvC kind ss W L 3 (initCompact kind W L) := by
  refine ⟨by simp [initCompact,List.map_map,Function.comp_def], ?_⟩
  intro e he
  simp only [initCompact, List.mem_map] at he
  obtain ⟨S, -, rfl⟩ := he
  refine ⟨initial_length W L hL, ?_⟩
  intro j _
  have : ordProbsB ss S 3 = [] := by simp [ordProbsB, ordPos, before]
  rw [this]
  simp only [lawR, ListProg.delta0]
  cases j with
  | zero => simp [initial]
  | succ j => simp

theorem storeInvC_step (kind : RuleKind) (ss : List Stage) (hq : GoodB ss) (W L k : ℕ) (hk : 3 ≤ k)
    (hkl : k - 3 < ss.length) (store : Store) (h : StoreInvC kind ss W L k store) :
    StoreInvC kind ss W L (k + 1)
      (stepStore k 1 1 (dAtB ss k) store) := by
  obtain ⟨hkeys, hinv⟩ := h
  have hd := dAtB_ge ss hq k
  refine ⟨by rw [stepStore_keys]; exact hkeys, ?_⟩
  intro e he
  obtain ⟨u, hu, he2⟩ := mem_stepStore _ _ _ _ store e he
  obtain ⟨hlen, hdom⟩ := hinv _ hu
  have hord : ordProbsB ss e.1 (k + 1) =
      if k ∈ e.1 then ordProbsB ss e.1 k else probAtB ss k :: ordProbsB ss e.1 k := by
    unfold ordProbsB; rw [ordPos_succ _ _ hk]; split_ifs <;> simp
  rw [he2, hord]
  split_ifs with hkS
  · exact ⟨hlen, hdom⟩
  · refine ⟨by rw [step_length]; exact hlen, ?_⟩
    intro j hj
    simp only [lawR]
    rw [conv_smul']
    simpa [probAtB] using step_one_dominates 1 1 (dAtB ss k)
      (by omega) (by simpa using hd) u _ (fun i hi => hdom i (hlen ▸ hi)) j (hlen ▸ hj)

theorem payoffC_sound (kind : RuleKind) (ss : List Stage) (hq : GoodB ss) (W L k : ℕ)
    (hk3 : 3≤k) (hkl : k-3<ss.length)
    (hprob : ∀ m s,3≤m → m≤6 → m<s → s<k → probAtB ss s≤probAtB ss m)
    (ρ : ℕ → Role) (store : Store)
    (hS : StoreInvC kind ss W L k store)
    (hcx : stC ρ k+xOf (codeOf (ρ k))≤kind.nC)
    (hby : stB ρ k+yOf (codeOf (ρ k))≤kind.nL) :
    (W:ℝ)*bexp (posList (before k) (probAtB ss) ρ)
      (gCost kind (xOf (codeOf (ρ k))) (yOf (codeOf (ρ k))) 0 (tAtB ss k) (dAtB ss k) L) ≤
      payoffB (numTab kind L) ss store (tAtB ss k) (dAtB ss k) (stC ρ k) (stB ρ k) (codeOf (ρ k)) := by
  set c := stC ρ k with hc_def
  set b := stB ρ k with hb_def
  set r := codeOf (ρ k) with hr_def
  set x := xOf r
  set y := yOf r
  let cut := 0
  set t := tAtB ss k
  set d := dAtB ss k
  set prob := probAtB ss
  set g := gCost kind x y cut t d L with hg
  have hnd := before_nodup k
  have hd : 0<dAtB ss k := by have := dAtB_ge ss hq k; omega
  have hpiv : 3≤3 ∧ 3≤5 := by decide
  have hc1 : c≤1 := (Nat.le_add_right _ _).trans (hcx.trans kind.nC_le_one)
  have hb3 : b≤3 := (Nat.le_add_right _ _).trans (hby.trans (rk_nL_le kind))
  have hcpos : ∀ i∈before k, ρ i=.centre → 3≤i := fun i hi _ => (mem_before.mp hi).1
  have hcanon : bexp (posList (before k) prob ρ) g≤
      bexp (posList (before k) prob (canonRole 3 c b)) g := by
    apply canonical_binary_rule kind prob k c b x y t d L ρ hcx hby
    · simp only [x,y,r]; cases ρ k <;> simp [codeOf,xOf,yOf]
    · exact probAtB_mem ss hq
    · exact hprob
    · rfl
    · rfl
  -- Step 2: the slots lie before `k`
  set S := slotSet 3 c b with hS_def
  have hpk : c = 1 → 3 < k := by
    intro h1
    obtain ⟨i0, hi0, hic⟩ := List.countP_pos_iff.mp (show 0 < c by omega)
    have := hcpos i0 hi0 (by simpa using hic)
    have := (mem_before.mp hi0).2
    omega
  have hcount : b ≤ (before k).countP (fun i => decide (c = 0 ∨ i ≠ 3)) := by
    have hbB : b = (before k).countP (fun i => decide (ρ i = .leaf)) := rfl
    have hcC : c = (before k).countP (fun i => decide (ρ i = .centre)) := rfl
    have hdis := count_disjoint (fun i => decide (ρ i = .centre)) (fun i => decide (ρ i = .leaf))
      (fun i h => by
        obtain ⟨h1, h2⟩ := h
        simp only [decide_eq_true_eq] at h1 h2
        rw [h1] at h2; exact Role.noConfusion h2) (before k)
    rcases Nat.lt_or_ge c 1 with h0 | h1
    · have : c = 0 := by omega
      rw [List.countP_congr (q := fun _ => true) (fun i _ => by simp [this]), List.countP_true]
      omega
    · have h1' : c = 1 := by omega
      have hpb : 3 ∈ before k := mem_before.mpr ⟨hpiv.1, hpk h1'⟩
      rw [List.countP_congr (q := fun i => decide (i ≠ 3)) (fun i _ => by simp [h1']),
        countP_ne _ hnd hpb]
      omega
  have hsub : ∀ i ∈ S, i ∈ before k := by
    intro i hi
    rw [hS_def, mem_slotSet hpiv] at hi
    unfold canonRole at hi
    split_ifs at hi with h1 h2
    · rw [h1.2]; exact mem_before.mpr ⟨hpiv.1, hpk h1.1⟩
    · exact leafSlots_fit (by omega) (by omega) (by omega) hcount h2
    · exact absurd rfl hi
  have hord : ∀ i ∈ before k, i ∉ S → canonRole 3 c b i = .ord := by
    intro i _ hi
    by_contra h
    exact hi ((mem_slotSet hpiv).mpr h)
  -- Step 3: split into slots and ordinary positions
  set O := ordProbsB ss S k with hO
  have hperm := canon_perm (before k) S prob (canonRole 3 c b) hnd (slotSet_nodup _ _ _) hsub
    hord
  set G : Cost3 := fun c' b' j => ∑ j' ∈ range L, lawR O j' * g (c' + 0) (b' + 0) (j + j') with hG
  have hsplit : bexp (posList (before k) prob (canonRole 3 c b)) g =
      bexp (posList S prob (canonRole 3 c b)) G := by
    rw [bexp_perm hperm, bexp_append]
    apply bexp_congr
    funext c' b' j
    have := bexp_ord O (fun c'' b'' j'' => g (c' + c'') (b' + b'') (j + j'')) L (by
      intro j'' hj''
      simp only [hg, gCost]
      rw [if_neg (by omega)])
    exact this
  -- Step 4: the payoff
  have hkeys : S ∈ store.map Prod.fst := by
    rw [hS.1]; exact slotSet_compact kind c b (by omega) (by omega) (by omega)
  set law := findLaw store S
  have hlaw := hS.2 _ (findLaw_mem store S hkeys)
  simp only at hlaw
  obtain ⟨hlawlen, hlawdom⟩ := hlaw
  set f := uFun (numTab kind L) law r cut t
  have hcounts := slotSet_counts 3 (by omega) hpiv.1 c (by omega) b (by omega)
  have hpay := payRecB_sound ss hq (canonRole 3 c b) (uGet f (uMemo f c b) c b) W d S G 0 0
    (fun i hi => ⟨(mem_slotSet hpiv).mp hi, by have := mem_before.mp (hsub i hi); omega⟩) (by
      intro ac ab hac hab
      rw [cntR_posList] at hac hab
      rw [hcounts.1] at hac
      rw [hcounts.2] at hab
      rw [uGet_eq, zero_add, zero_add]
      have hr3 : r < 3 := by simp only [r]; cases ρ k <;> simp [codeOf]
      have hrowlen := numTab_length kind L ac ab r (by omega) (by omega) hr3
      simp only [f, uFun]
      rw [dotGo_eq _ _ _ _ _ (by rw [hlawlen, hrowlen]), zero_add, hlawlen]
      simp only [hG]
      rw [mul_sum]
      push_cast
      apply sum_le_sum
      intro j hj
      have hjL := mem_range.mp hj
      rw [numTab_spec kind L ac ab r j (by omega) (by omega) hr3 hjL]
      have hgj : (d : ℝ) * g (ac + 0) (ab + 0) (0 + j) ≤
          ((2 * (numberNat kind ac ab x y j - 4 * ac * cut) - t : ℕ) : ℝ) := by
        simp only [hg, gCost, add_zero, zero_add]
        split_ifs
        · rw [mul_div_cancel₀ _ (by exact_mod_cast hd.ne')]
        · simp
      have hg0 : 0 ≤ (d : ℝ) * g (ac + 0) (ab + 0) (0 + j) :=
        mul_nonneg (Nat.cast_nonneg _) (gCost_nonneg _ _ _ _ _ _ _ _ _ _)
      have hl := hlawdom j hjL
      calc (W : ℝ) * d * (lawR O j * g (ac + 0) (ab + 0) (0 + j))
          = ((W : ℝ) * lawR O j) * ((d : ℝ) * g (ac + 0) (ab + 0) (0 + j)) := by ring
        _ ≤ (law.getD j 0 : ℝ) * ((d : ℝ) * g (ac + 0) (ab + 0) (0 + j)) :=
          mul_le_mul_of_nonneg_right hl hg0
        _ ≤ (law.getD j 0 : ℝ) *
            ((2 * (numberNat kind ac ab x y j - 4 * ac * cut) - t : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hgj (Nat.cast_nonneg _)
        _ = _ := rfl)
  -- Step 5: rounding
  have hden : 0 < denB ss S * d := by
    refine Nat.mul_pos ?_ hd
    unfold denB
    apply prod_pos_nat
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    have hil : i - 3 < ss.length := by have := mem_before.mp (hsub i hi); omega
    have hdi := dAtB_ge ss hq i
    omega
  unfold payoffB
  simp only [forceList_eq]
  refine le_trans ?_ (le_cdiv _ _ hden)
  have hdenR : (0 : ℝ) < ((denB ss S * d : ℕ) : ℝ) := by exact_mod_cast hden
  rw [le_div_iff₀ hdenR]
  have e1 : (W : ℝ) * bexp (posList (before k) (probAtB ss) ρ)
      (gCost kind (xOf (codeOf (ρ k))) (yOf (codeOf (ρ k))) 0 (tAtB ss k)
        (dAtB ss k) L) = (W : ℝ) * bexp (posList (before k) prob ρ) g := rfl
  rw [e1]
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hcan := mul_le_mul_of_nonneg_left hcanon hW
  rw [hsplit] at hcan
  push_cast
  nlinarith [hcan, hpay, (by positivity : (0 : ℝ) ≤ (denB ss S : ℝ) * d)]

end NDCSGeneral
