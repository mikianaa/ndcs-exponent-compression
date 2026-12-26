/- Construct an actual prime schedule for arbitrary distinct core primes.
   The additional numeric fictitious stages are never used in CRT. -/
import NDCSGeneral.TwoCore57Schedule
import NDCSGeneral.Centres511
import NDCSGeneral.Centres5Ge13
import NDCSGeneral.Centres7Ge11
import NDCSGeneral.CentresGe11Ge13
import NDCSGeneral.SublistNumeric

namespace NDCSGeneral
open NDCS Finset GridCert SquarefreeGrid CertStep Average7Prefix Centre7No5
set_option maxRecDepth 100000
set_option maxHeartbeats 300000
attribute [local irreducible] stages stagesNo5

def fullSchedule (qs : List ℕ) : List Stage := (2,8)::(2,12)::primeScheduleNo5 qs

theorem fullSchedule_perm (qs : List ℕ) :
    ((fullSchedule qs).map stagePrime).Perm (primeList qs) := by
  unfold fullSchedule primeList
  rw [primeSchedule_cons]
  simp only [List.map_cons]
  change (5::7::(primeScheduleNo5 qs).map stagePrime).Perm (7::5::(primeScheduleNo5 qs).map stagePrime)
  exact List.Perm.swap 7 5 _

theorem fullSchedule_nodup (qs : List ℕ) (hs : qs.Pairwise (· < ·))
    (hq : ∀ q∈qs, 48611<q) : ((fullSchedule qs).map stagePrime).Nodup :=
  (fullSchedule_perm qs).nodup_iff.mpr (primeList_nodup qs hs hq)

theorem fullSchedule_prime (qs : List ℕ) (hq : ∀ q∈qs, q.Prime)
    (p : ℕ) (hp : p∈(fullSchedule qs).map stagePrime) : p.Prime := by
  have h := (fullSchedule_perm qs).mem_iff.mp hp
  rw [primeList_eq,List.mem_cons,List.mem_append] at h
  rcases h with h | h | h
  · rw [h]; exact Nat.prime_seven
  · exact (prefixPrimes_mem h).1
  · exact hq p h

theorem fullSchedule_half (qs : List ℕ) (hq : ∀ q∈qs, 2≤q) (s : Stage)
    (hs : s∈fullSchedule qs) :
    s.1≤stagePrime s ∧ s.1+s.2=2*stagePrime s ∧ 2≤stagePrime s := by
  unfold fullSchedule at hs
  rcases List.mem_cons.mp hs with rfl | h
  · decide
  rcases List.mem_cons.mp h with rfl | h
  · decide
  · apply schedule_half qs hq s
    rw [primeSchedule_cons]
    exact List.mem_cons_of_mem _ h

def ordinarySchedule (p r : ℕ) (qs : List ℕ) : List Stage :=
  (fullSchedule qs).filter (fun s => stagePrime s != p && stagePrime s != r)

def corePrimeList (p r : ℕ) (qs : List ℕ) : List ℕ :=
  p::r::(ordinarySchedule p r qs).map stagePrime

theorem ordinaryPrimeList_eq (p r : ℕ) (qs : List ℕ) :
    (ordinarySchedule p r qs).map stagePrime =
      ((fullSchedule qs).map stagePrime).filter (fun q => q != p && q != r) := by
  unfold ordinarySchedule
  rw [List.filter_map]
  rfl

theorem corePrimeList_nodup (p r : ℕ) (hp : p≠r) (qs : List ℕ)
    (hs : qs.Pairwise (· < ·)) (hq : ∀ q∈qs, 48611<q) :
    (corePrimeList p r qs).Nodup := by
  unfold corePrimeList
  rw [ordinaryPrimeList_eq,List.nodup_cons,List.nodup_cons]
  refine ⟨?_,?_,(fullSchedule_nodup qs hs hq).filter _⟩
  · intro h
    rcases List.mem_cons.mp h with h | h
    · exact hp h
    · have hf := (List.mem_filter.mp h).2
      simp at hf
  · intro h
    have hf := (List.mem_filter.mp h).2
    simp at hf

theorem corePrimeList_prime (p r : ℕ) (hp : p.Prime) (hr : r.Prime)
    (qs : List ℕ) (hq : ∀ q∈qs, q.Prime) {x : ℕ} (hx : x∈corePrimeList p r qs) :
    x.Prime := by
  unfold corePrimeList at hx
  rw [ordinaryPrimeList_eq,List.mem_cons,List.mem_cons] at hx
  rcases hx with h | h | h
  · rwa [h]
  · rwa [h]
  · exact fullSchedule_prime qs hq x (List.mem_filter.mp h).1

theorem corePrimeList_contains (p r : ℕ) (qs : List ℕ) {x : ℕ}
    (hx : x.Prime) (h5 : 5≤x) (hle : 48612≤x → x∈qs) :
    x∈corePrimeList p r qs := by
  unfold corePrimeList
  rw [ordinaryPrimeList_eq,List.mem_cons,List.mem_cons]
  by_cases hxp : x=p
  · exact Or.inl hxp
  by_cases hxr : x=r
  · exact Or.inr (Or.inl hxr)
  obtain ⟨i,hi,he⟩ := coordPrime_contains qs hx h5 hle
  have hmem := coordPrime_mem qs hi
  rw [he] at hmem
  have hf := (fullSchedule_perm qs).mem_iff.mpr hmem
  exact Or.inr (Or.inr (List.mem_filter.mpr ⟨hf,by simp [hxp,hxr]⟩))

theorem corePrimeList_length (p r : ℕ) (qs : List ℕ) :
    (corePrimeList p r qs).length=(ordinarySchedule p r qs).length+2 := by simp [corePrimeList]

def coordPrimeG (p r : ℕ) (qs : List ℕ) (i : ℕ) : ℕ := (corePrimeList p r qs).getD i 5

noncomputable def coordDeltaG (p r : ℕ) (qs : List ℕ) (i : ℕ) : ℝ :=
  if i<2 then 0 else ((ordinarySchedule p r qs).getD (i-2) (0,10)).1/(2*(coordPrimeG p r qs i:ℝ))

theorem coordPrimeG_mem (p r : ℕ) (qs : List ℕ) {i : ℕ}
    (hi : i<(ordinarySchedule p r qs).length+2) : coordPrimeG p r qs i∈corePrimeList p r qs := by
  unfold coordPrimeG
  have h : i<(corePrimeList p r qs).length := by rwa [corePrimeList_length]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem coordPrimeG_prime (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (qs : List ℕ)
    (hq : ∀ q∈qs, q.Prime) {i : ℕ} (hi : i<(ordinarySchedule p r qs).length+2) :
    (coordPrimeG p r qs i).Prime := corePrimeList_prime p r hp hr qs hq (coordPrimeG_mem p r qs hi)

theorem coordPrimeG_ge_two (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (qs : List ℕ)
    (hq : ∀ q∈qs, q.Prime) (i : ℕ) : 2≤coordPrimeG p r qs i := by
  by_cases hi : i<(ordinarySchedule p r qs).length+2
  · exact (coordPrimeG_prime p r hp hr qs hq hi).two_le
  · unfold coordPrimeG
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [corePrimeList_length]; omega)]
    decide

theorem coordPrimeG_inj (p r : ℕ) (hp : p≠r) (qs : List ℕ) (hs : qs.Pairwise (· < ·))
    (hq : ∀ q∈qs, 48611<q) :
    Set.InjOn (coordPrimeG p r qs) (Set.Iio ((ordinarySchedule p r qs).length+2)) := by
  intro i hi j hj h
  have hi' : i<(corePrimeList p r qs).length := by rw [corePrimeList_length]; exact hi
  have hj' : j<(corePrimeList p r qs).length := by rw [corePrimeList_length]; exact hj
  unfold coordPrimeG at h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] at h
  exact (corePrimeList_nodup p r hp qs hs hq).getElem_inj_iff.mp h

theorem coordPrimeG_contains (p r : ℕ) (qs : List ℕ) {x : ℕ} (hx : x.Prime)
    (h5 : 5≤x) (hle : 48612≤x → x∈qs) :
    ∃ i<(ordinarySchedule p r qs).length+2, coordPrimeG p r qs i=x := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (corePrimeList_contains p r qs hx h5 hle)
  refine ⟨i,by rwa [← corePrimeList_length],?_⟩
  unfold coordPrimeG
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact he

theorem coordPrimeG_zero (p r : ℕ) (qs : List ℕ) : coordPrimeG p r qs 0=p := by
  rw [coordPrimeG,corePrimeList,List.getD_cons_zero]

theorem coordPrimeG_one (p r : ℕ) (qs : List ℕ) : coordPrimeG p r qs 1=r := by
  rw [coordPrimeG,corePrimeList,List.getD_cons_succ,List.getD_cons_zero]

theorem coordPrimeG_next (p r : ℕ) (qs : List ℕ) (k : ℕ)
    (hk : k<(ordinarySchedule p r qs).length) :
    coordPrimeG p r qs (k+2)=stagePrime ((ordinarySchedule p r qs).getD k (0,10)) := by
  unfold coordPrimeG corePrimeList
  rw [List.getD_cons_succ,List.getD_cons_succ]
  exact getD_map_stagePrime _ k hk

theorem coordDeltaG_zero (p r : ℕ) (qs : List ℕ) : coordDeltaG p r qs 0=0 := by simp [coordDeltaG]
theorem coordDeltaG_one (p r : ℕ) (qs : List ℕ) : coordDeltaG p r qs 1=0 := by simp [coordDeltaG]

theorem coordDeltaG_range (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (qs : List ℕ)
    (hq : ∀ q∈qs, q.Prime) (i : ℕ) : 0≤coordDeltaG p r qs i ∧ coordDeltaG p r qs i≤1/2 := by
  by_cases hi : i<2
  · simp [coordDeltaG,hi]
  have he : i-2+2=i := by omega
  have hq2 := coordPrimeG_ge_two p r hp hr qs hq i
  have hqpos : (0:ℝ)<coordPrimeG p r qs i := by exact_mod_cast (by omega : 0<coordPrimeG p r qs i)
  simp only [coordDeltaG,if_neg hi]
  by_cases hk : i-2<(ordinarySchedule p r qs).length
  · have hmem : (ordinarySchedule p r qs).getD (i-2) (0,10) ∈ ordinarySchedule p r qs := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
      exact List.getElem_mem hk
    have hh := (fullSchedule_half qs (fun q h => (hq q h).two_le) _ (List.mem_filter.mp hmem).1).1
    rw [← coordPrimeG_next p r qs (i-2) hk,he] at hh
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity : (0:ℝ)<2*coordPrimeG p r qs i)).2
      have hh' : (((ordinarySchedule p r qs).getD (i-2) (0,10)).1:ℝ)≤coordPrimeG p r qs i := by exact_mod_cast hh
      linarith
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : (ordinarySchedule p r qs).length ≤ i-2)]
    simp

theorem coordG_param (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (qs : List ℕ)
    (hq : ∀ q∈qs, q.Prime) (k : ℕ) (hk : k<(ordinarySchedule p r qs).length) :
    (coordPrimeG p r qs (k+2):ℝ)*coordDeltaG p r qs (k+2)=((ordinarySchedule p r qs).getD k (0,2)).1/2 ∧
      1/((coordPrimeG p r qs (k+2):ℝ)*(1-coordDeltaG p r qs (k+2)))=2/((ordinarySchedule p r qs).getD k (0,2)).2 := by
  let s := (ordinarySchedule p r qs).getD k (0,10)
  have he : (ordinarySchedule p r qs).getD k (0,2)=s := by
    dsimp [s]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
    rfl
  have hmem : s∈ordinarySchedule p r qs := by
    dsimp [s]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk
  have hh := fullSchedule_half qs (fun q h => (hq q h).two_le) s (List.mem_filter.mp hmem).1
  have hqeq : coordPrimeG p r qs (k+2)=stagePrime s := coordPrimeG_next p r qs k hk
  have hqpos : (0:ℝ)<coordPrimeG p r qs (k+2) := by
    have := coordPrimeG_ge_two p r hp hr qs hq (k+2)
    exact_mod_cast (by omega : 0<coordPrimeG p r qs (k+2))
  have hs : (s.1:ℝ)+(s.2:ℝ)=2*coordPrimeG p r qs (k+2) := by rw [hqeq]; exact_mod_cast hh.2.1
  have hspos : (0:ℝ)<s.2 := by
    have h := hh.1
    have h' := hh.2.1
    have h'' := hh.2.2
    exact_mod_cast (by omega : 0<s.2)
  simp only [coordDeltaG,show ¬ k+2<2 by omega,if_false,Nat.add_sub_cancel,he]
  change (coordPrimeG p r qs (k+2):ℝ)*((s.1:ℝ)/(2*coordPrimeG p r qs (k+2)))=(s.1:ℝ)/2 ∧ _
  constructor
  · field_simp
  · have h : (coordPrimeG p r qs (k+2):ℝ)*(1-(s.1:ℝ)/(2*coordPrimeG p r qs (k+2)))=(s.2:ℝ)/2 := by
      field_simp
      nlinarith
    rw [h]
    field_simp

end NDCSGeneral
