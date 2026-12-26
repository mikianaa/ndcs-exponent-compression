/- Exact integer payoff for the squarefree six-rule scalar dynamic program. -/
import NDCSGeneral.BinaryRuleDP
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid
open NDCS.ListProg

def dAtB (ss : List Stage) (i : ℕ) : ℕ := (ss.getD (i-3) (0,2)).2
def tAtB (ss : List Stage) (i : ℕ) : ℕ := (ss.getD (i-3) (0,2)).1
noncomputable def probAtB (ss : List Stage) (i : ℕ) : ℝ := 2/(dAtB ss i:ℝ)
def GoodB (ss : List Stage) : Prop := ∀ s∈ss,2≤s.2

theorem dAtB_ge (ss : List Stage) (h : GoodB ss) (i : ℕ) : 2≤dAtB ss i := by
  unfold dAtB
  by_cases hi : i-3<ss.length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
    decide

theorem probAtB_mem (ss : List Stage) (h : GoodB ss) (i : ℕ) :
    0≤probAtB ss i ∧ probAtB ss i≤1 := by
  have hd : (2:ℝ)≤dAtB ss i := by exact_mod_cast dAtB_ge ss h i
  unfold probAtB
  exact ⟨by positivity,(div_le_one (by linarith)).2 hd⟩

def payRecB (ss : List Stage) (ρ : ℕ → Role) (ug : ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [],ac,ab => ug ac ab
  | i::S,ac,ab =>
    force (dAtB ss i) fun y =>
    force (payRecB ss ρ ug S ac ab) fun p0 =>
    force (payRecB ss ρ ug S (ac+if ρ i=.centre then 1 else 0)
      (ab+if ρ i=.leaf then 1 else 0)) fun p1 =>
    (y-2)*p0+2*p1

def denB (ss : List Stage) (S : List ℕ) : ℕ := (S.map (dAtB ss)).prod

def payoffB (tab : List (List ℕ)) (ss : List Stage) (store : Store)
    (t d c b r : ℕ) : ℕ :=
  let S := slotSet 3 c b
  let f := uFun tab (findLaw store S) r 0 t
  forceList (uMemo f c b) fun m =>
    cdiv (payRecB ss (canonRole 3 c b) (uGet f m c b) S 0 0) (denB ss S*d)

theorem payRecB_sound (ss : List Stage) (hq : GoodB ss) (ρ : ℕ → Role) (ug : ℕ → ℕ → ℕ) (W d : ℕ) :
    ∀ (S : List ℕ) (G : Cost3) (ac0 ab0 : ℕ), (∀ i ∈ S, ρ i ≠ .ord ∧ i - 3 < ss.length) →
      (∀ ac ab, ac ≤ cntR .centre (posList S (probAtB ss) ρ) →
        ab ≤ cntR .leaf (posList S (probAtB ss) ρ) →
        (W * d : ℝ) * G ac ab 0 ≤ ug (ac0 + ac) (ab0 + ab)) →
      (W * d : ℝ) * denB ss S * bexp (posList S (probAtB ss) ρ) G ≤
        payRecB ss ρ ug S ac0 ab0
  | [], G, ac0, ab0, _, hG => by
    have := hG 0 0 (Nat.zero_le _) (Nat.zero_le _)
    simp only [denB, List.map_nil, List.prod_nil, posList, bexp_nil, payRecB, add_zero] at this ⊢
    simpa using this
  | i :: S, G, ac0, ab0, hS, hG => by
    obtain ⟨hio, hil⟩ := hS i (List.mem_cons_self ..)
    have hx := dAtB_ge ss hq i
    have hS' : ∀ i' ∈ S, ρ i' ≠ .ord ∧ i' - 3 < ss.length :=
      fun i' h => hS i' (List.mem_cons_of_mem _ h)
    have hcons : posList (i :: S) (probAtB ss) ρ = (probAtB ss i, ρ i) :: posList S (probAtB ss) ρ :=
      rfl
    have hcc := cntR_cons .centre (probAtB ss i, ρ i) (posList S (probAtB ss) ρ)
    have hcl := cntR_cons .leaf (probAtB ss i, ρ i) (posList S (probAtB ss) ρ)
    rw [← hcons] at hcc hcl
    have IH0 := payRecB_sound ss hq ρ ug W d S G ac0 ab0 hS' (fun ac ab ha hb =>
      hG ac ab (by omega) (by omega))
    have IH1 := payRecB_sound ss hq ρ ug W d S ((ρ i).shift G)
      (ac0 + if ρ i = .centre then 1 else 0) (ab0 + if ρ i = .leaf then 1 else 0) hS' (by
        intro ac ab ha hb
        cases hr : ρ i
        · rw [hr] at hcc hcl
          simp only [Role.shift, if_true, if_neg (show Role.centre ≠ Role.leaf by decide)] at hcc hcl ⊢
          have := hG (ac + 1) ab (by omega) (by omega)
          rw [show ac0 + 1 + ac = ac0 + (ac + 1) by ring, show ab0 + 0 + ab = ab0 + ab by ring]
          exact this
        · rw [hr] at hcc hcl
          simp only [Role.shift, if_true, if_neg (show Role.leaf ≠ Role.centre by decide)] at hcc hcl ⊢
          have := hG ac (ab + 1) (by omega) (by omega)
          rw [show ab0 + 1 + ab = ab0 + (ab + 1) by ring, show ac0 + 0 + ac = ac0 + ac by ring]
          exact this
        · exact absurd hr hio)
    rw [hcons, bexp_cons]
    simp only [payRecB, force_eq, denB, List.map_cons, List.prod_cons]
    simp only [denB] at IH0 IH1
    set B0 := bexp (posList S (probAtB ss) ρ) G
    set B1 := bexp (posList S (probAtB ss) ρ) ((ρ i).shift G)
    set D := ((S.map (dAtB ss)).prod : ℕ)
    set p0 := payRecB ss ρ ug S ac0 ab0
    set p1 := payRecB ss ρ ug S (ac0 + if ρ i = .centre then 1 else 0)
      (ab0 + if ρ i = .leaf then 1 else 0)
    have hdR : (2:ℝ)≤dAtB ss i := by exact_mod_cast hx
    have hy : (0:ℝ)<dAtB ss i := by linarith
    have key : (W*d:ℝ)*((dAtB ss i*D:ℕ):ℝ)*
        ((1-probAtB ss i)*B0+probAtB ss i*B1)=
        ((dAtB ss i:ℝ)-2)*((W*d:ℝ)*D*B0)+2*((W*d:ℝ)*D*B1) := by
      unfold probAtB
      push_cast
      field_simp
    rw [key]
    push_cast
    rw [Nat.cast_sub hx]
    push_cast
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left IH0 (by linarith)
    · exact mul_le_mul_of_nonneg_left IH1 (by positivity)

noncomputable def ordProbsB (ss : List Stage) (S : List ℕ) (k : ℕ) : List ℝ :=
  (ordPos S k).map (probAtB ss)

def StoreInvB (ss : List Stage) (W L k : ℕ) (store : Store) : Prop :=
  store.map Prod.fst = storeKeys ∧ ∀ e ∈ store, e.2.length = L ∧
    ∀ j < L, (W : ℝ) * lawR (ordProbsB ss e.1 k) j ≤ (e.2.getD j 0 : ℝ)

theorem storeInvB_init (ss : List Stage) (W L : ℕ) (hL : 1 ≤ L) :
    StoreInvB ss W L 3 (initStore W L) := by
  refine ⟨by simp [initStore, storeKeys], ?_⟩
  intro e he
  simp only [initStore, List.mem_map] at he
  obtain ⟨S, -, rfl⟩ := he
  refine ⟨initial_length W L hL, ?_⟩
  intro j _
  have : ordProbsB ss S 3 = [] := by simp [ordProbsB, ordPos, before]
  rw [this]
  simp only [lawR, ListProg.delta0]
  cases j with
  | zero => simp [initial]
  | succ j => simp

theorem storeInvB_step (ss : List Stage) (hq : GoodB ss) (W L k : ℕ) (hk : 3 ≤ k)
    (hkl : k - 3 < ss.length) (store : Store) (h : StoreInvB ss W L k store) :
    StoreInvB ss W L (k + 1)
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

theorem payoffB_sound (kind : RuleKind) (ss : List Stage) (hq : GoodB ss) (W L k : ℕ)
    (hk3 : 3≤k) (hkl : k-3<ss.length)
    (hprob : ∀ m s,3≤m → m≤6 → m<s → s<k → probAtB ss s≤probAtB ss m)
    (ρ : ℕ → Role) (store : Store)
    (hS : StoreInvB ss W L k store)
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
    rw [hS.1]; exact slotSet_keys 3 (by omega) hpiv.1 c (by omega) b (by omega)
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
