/- Actual ordinary schedule for an arbitrary single centre. -/
import NDCSGeneral.GeneralTwoCoreSchedule
namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid Average7Prefix Centre7No5
set_option maxRecDepth 100000
set_option maxHeartbeats 300000
attribute [local irreducible] stages stagesNo5
def ordinarySchedule1 (p : ℕ) (qs : List ℕ) : List Stage :=
  (fullSchedule qs).filter (fun s => stagePrime s != p)

def corePrimeList1 (p : ℕ) (qs : List ℕ) : List ℕ :=
  p::(ordinarySchedule1 p qs).map stagePrime

theorem ordinaryPrimeList_eq1 (p : ℕ) (qs : List ℕ) :
    (ordinarySchedule1 p qs).map stagePrime =
      ((fullSchedule qs).map stagePrime).filter (fun q => q != p) := by
  unfold ordinarySchedule1
  rw [List.filter_map]
  rfl

theorem corePrimeList_nodup1 (p : ℕ) (qs : List ℕ)
    (hs : qs.Pairwise (· < ·)) (hq : ∀ q∈qs, 48611<q) :
    (corePrimeList1 p qs).Nodup := by
  unfold corePrimeList1
  rw [ordinaryPrimeList_eq1,List.nodup_cons]
  refine ⟨?_,(fullSchedule_nodup qs hs hq).filter _⟩
  intro h
  have hf := (List.mem_filter.mp h).2
  simp at hf

theorem corePrimeList_prime1 (p : ℕ) (hp : p.Prime)
    (qs : List ℕ) (hq : ∀ q∈qs, q.Prime) {x : ℕ} (hx : x∈corePrimeList1 p qs) :
    x.Prime := by
  unfold corePrimeList1 at hx
  rw [ordinaryPrimeList_eq1,List.mem_cons] at hx
  rcases hx with h | h
  · rwa [h]
  · exact fullSchedule_prime qs hq x (List.mem_filter.mp h).1

theorem corePrimeList_contains1 (p : ℕ) (qs : List ℕ) {x : ℕ}
    (hx : x.Prime) (h5 : 5≤x) (hle : 48612≤x → x∈qs) :
    x∈corePrimeList1 p qs := by
  unfold corePrimeList1
  rw [ordinaryPrimeList_eq1,List.mem_cons]
  by_cases hxp : x=p
  · exact Or.inl hxp
  obtain ⟨i,hi,he⟩ := coordPrime_contains qs hx h5 hle
  have hmem := coordPrime_mem qs hi
  rw [he] at hmem
  have hf := (fullSchedule_perm qs).mem_iff.mpr hmem
  exact Or.inr (List.mem_filter.mpr ⟨hf,by simp [hxp]⟩)

theorem corePrimeList_length1 (p : ℕ) (qs : List ℕ) :
    (corePrimeList1 p qs).length=(ordinarySchedule1 p qs).length+1 := by simp [corePrimeList1]

def coordPrimeG1 (p : ℕ) (qs : List ℕ) (i : ℕ) : ℕ := (corePrimeList1 p qs).getD i 5

noncomputable def coordDeltaG1 (p : ℕ) (qs : List ℕ) (i : ℕ) : ℝ :=
  if i=0 then 0 else ((ordinarySchedule1 p qs).getD (i-1) (0,10)).1/(2*(coordPrimeG1 p qs i:ℝ))

theorem coordPrimeG_mem1 (p : ℕ) (qs : List ℕ) {i : ℕ}
    (hi : i<(ordinarySchedule1 p qs).length+1) : coordPrimeG1 p qs i∈corePrimeList1 p qs := by
  unfold coordPrimeG1
  have h : i<(corePrimeList1 p qs).length := by rwa [corePrimeList_length1]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem coordPrimeG_prime1 (p : ℕ) (hp : p.Prime) (qs : List ℕ)
    (hq : ∀ q∈qs, q.Prime) {i : ℕ} (hi : i<(ordinarySchedule1 p qs).length+1) :
    (coordPrimeG1 p qs i).Prime := corePrimeList_prime1 p hp qs hq (coordPrimeG_mem1 p qs hi)

theorem coordPrimeG_ge_two1 (p : ℕ) (hp : p.Prime) (qs : List ℕ)
    (hq : ∀ q∈qs, q.Prime) (i : ℕ) : 2≤coordPrimeG1 p qs i := by
  by_cases hi : i<(ordinarySchedule1 p qs).length+1
  · exact (coordPrimeG_prime1 p hp qs hq hi).two_le
  · unfold coordPrimeG1
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [corePrimeList_length1]; omega)]
    decide

theorem coordPrimeG_inj1 (p : ℕ)  (qs : List ℕ) (hs : qs.Pairwise (· < ·))
    (hq : ∀ q∈qs, 48611<q) :
    Set.InjOn (coordPrimeG1 p qs) (Set.Iio ((ordinarySchedule1 p qs).length+1)) := by
  intro i hi j hj h
  have hi' : i<(corePrimeList1 p qs).length := by rw [corePrimeList_length1]; exact hi
  have hj' : j<(corePrimeList1 p qs).length := by rw [corePrimeList_length1]; exact hj
  unfold coordPrimeG1 at h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] at h
  exact (corePrimeList_nodup1 p qs hs hq).getElem_inj_iff.mp h

theorem coordPrimeG_contains1 (p : ℕ) (qs : List ℕ) {x : ℕ} (hx : x.Prime)
    (h5 : 5≤x) (hle : 48612≤x → x∈qs) :
    ∃ i<(ordinarySchedule1 p qs).length+1, coordPrimeG1 p qs i=x := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (corePrimeList_contains1 p qs hx h5 hle)
  refine ⟨i,by rwa [← corePrimeList_length1],?_⟩
  unfold coordPrimeG1
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact he

theorem coordPrimeG_zero1 (p : ℕ) (qs : List ℕ) : coordPrimeG1 p qs 0=p := by
  rw [coordPrimeG1,corePrimeList1,List.getD_cons_zero]

theorem coordPrimeG_next1 (p : ℕ) (qs : List ℕ) (k : ℕ)
    (hk : k<(ordinarySchedule1 p qs).length) :
    coordPrimeG1 p qs (k+1)=stagePrime ((ordinarySchedule1 p qs).getD k (0,10)) := by
  unfold coordPrimeG1 corePrimeList1
  rw [List.getD_cons_succ]
  exact getD_map_stagePrime _ k hk

theorem coordDeltaG_zero1 (p : ℕ) (qs : List ℕ) : coordDeltaG1 p qs 0=0 := by simp [coordDeltaG1]
theorem coordDeltaG_range1 (p : ℕ) (hp : p.Prime) (qs : List ℕ)
    (hq : ∀ q∈qs, q.Prime) (i : ℕ) : 0≤coordDeltaG1 p qs i ∧ coordDeltaG1 p qs i≤1/2 := by
  by_cases hi : i=0
  · simp [coordDeltaG1,hi]
  have he : i-1+1=i := by omega
  have hq2 := coordPrimeG_ge_two1 p hp qs hq i
  have hqpos : (0:ℝ)<coordPrimeG1 p qs i := by exact_mod_cast (by omega : 0<coordPrimeG1 p qs i)
  simp only [coordDeltaG1,if_neg hi]
  by_cases hk : i-1<(ordinarySchedule1 p qs).length
  · have hmem : (ordinarySchedule1 p qs).getD (i-1) (0,10) ∈ ordinarySchedule1 p qs := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
      exact List.getElem_mem hk
    have hh := (fullSchedule_half qs (fun q h => (hq q h).two_le) _ (List.mem_filter.mp hmem).1).1
    rw [← coordPrimeG_next1 p qs (i-1) hk,he] at hh
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity : (0:ℝ)<2*coordPrimeG1 p qs i)).2
      have hh' : (((ordinarySchedule1 p qs).getD (i-1) (0,10)).1:ℝ)≤coordPrimeG1 p qs i := by exact_mod_cast hh
      linarith
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : (ordinarySchedule1 p qs).length ≤ i-1)]
    simp

theorem coordG_param1 (p : ℕ) (hp : p.Prime) (qs : List ℕ)
    (hq : ∀ q∈qs, q.Prime) (k : ℕ) (hk : k<(ordinarySchedule1 p qs).length) :
    (coordPrimeG1 p qs (k+1):ℝ)*coordDeltaG1 p qs (k+1)=((ordinarySchedule1 p qs).getD k (0,2)).1/2 ∧
      1/((coordPrimeG1 p qs (k+1):ℝ)*(1-coordDeltaG1 p qs (k+1)))=2/((ordinarySchedule1 p qs).getD k (0,2)).2 := by
  let s := (ordinarySchedule1 p qs).getD k (0,10)
  have he : (ordinarySchedule1 p qs).getD k (0,2)=s := by
    dsimp [s]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
    rfl
  have hmem : s∈ordinarySchedule1 p qs := by
    dsimp [s]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk
  have hh := fullSchedule_half qs (fun q h => (hq q h).two_le) s (List.mem_filter.mp hmem).1
  have hqeq : coordPrimeG1 p qs (k+1)=stagePrime s := coordPrimeG_next1 p qs k hk
  have hqpos : (0:ℝ)<coordPrimeG1 p qs (k+1) := by
    have := coordPrimeG_ge_two1 p hp qs hq (k+1)
    exact_mod_cast (by omega : 0<coordPrimeG1 p qs (k+1))
  have hs : (s.1:ℝ)+(s.2:ℝ)=2*coordPrimeG1 p qs (k+1) := by rw [hqeq]; exact_mod_cast hh.2.1
  have hspos : (0:ℝ)<s.2 := by
    have h := hh.1
    have h' := hh.2.1
    have h'' := hh.2.2
    exact_mod_cast (by omega : 0<s.2)
  simp only [coordDeltaG1,show k+1≠0 by omega,if_false,Nat.add_sub_cancel,he]
  change (coordPrimeG1 p qs (k+1):ℝ)*((s.1:ℝ)/(2*coordPrimeG1 p qs (k+1)))=(s.1:ℝ)/2 ∧ _
  constructor
  · field_simp
  · have h : (coordPrimeG1 p qs (k+1):ℝ)*(1-(s.1:ℝ)/(2*coordPrimeG1 p qs (k+1)))=(s.2:ℝ)/2 := by
      field_simp
      nlinarith
    rw [h]
    field_simp


end NDCSGeneral
