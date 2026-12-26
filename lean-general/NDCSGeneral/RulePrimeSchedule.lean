import NDCSGeneral.RuleTotal
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid Average7Prefix Centre7No5 BinaryRuleCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 300000
attribute [local irreducible] bStages stages stagesNo5

def ruleSchedule (hi : ℕ) : List Stage := bStages++ruleTail hi

theorem ruleSchedule_eq (hi : ℕ) :
    ruleSchedule hi=fullSchedule ((primesBetween 48611 hi).sort (·≤·)) := by
  unfold ruleSchedule ruleTail
  rw [bStages_eq]
  simp [fullSchedule,primeScheduleNo5,List.append_assoc]

def rulePrime (ss : List Stage) (i : ℕ) : ℕ := (ss.map stagePrime).getD i 5

noncomputable def ruleDelta (ss : List Stage) (i : ℕ) : ℝ :=
  (ss.getD i (0,2)).1/(2*(rulePrime ss i:ℝ))

theorem rulePrime_mem (ss : List Stage) (i : ℕ) (hi : i<ss.length) :
    rulePrime ss i∈ss.map stagePrime := by
  unfold rulePrime
  have hh : i<(ss.map stagePrime).length := by simpa
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]
  exact List.getElem_mem hh

theorem rulePrime_eq (ss : List Stage) (i : ℕ) (hi : i<ss.length) :
    rulePrime ss i=stagePrime (ss.getD i (0,2)) := by
  unfold rulePrime
  have hh : i<(ss.map stagePrime).length := by simpa
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh,List.getElem_map,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  rfl

theorem ruleSchedule_nodup (hi : ℕ) : ((ruleSchedule hi).map stagePrime).Nodup := by
  rw [ruleSchedule_eq]
  exact fullSchedule_nodup _ (sorted_primesBetween _ _) (fun q h=>
    (mem_Ioc.mp (mem_filter.mp ((Finset.mem_sort _).mp h)).1).1)

theorem ruleSchedule_prime (hi i : ℕ) (h : i<(ruleSchedule hi).length) :
    (rulePrime (ruleSchedule hi) i).Prime := by
  have hm := rulePrime_mem _ i h
  rw [ruleSchedule_eq] at hm ⊢
  exact fullSchedule_prime _ (fun q hq=> (mem_filter.mp ((Finset.mem_sort _).mp hq)).2) _ hm

theorem rulePrime_ge_two (hi i : ℕ) : 2≤rulePrime (ruleSchedule hi) i := by
  by_cases h : i<(ruleSchedule hi).length
  · exact (ruleSchedule_prime hi i h).two_le
  · unfold rulePrime
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp; omega)]
    decide

theorem ruleSchedule_inj (hi : ℕ) :
    Set.InjOn (rulePrime (ruleSchedule hi)) (Set.Iio (ruleSchedule hi).length) := by
  intro i hi' j hj' he
  have hi'' : i<((ruleSchedule hi).map stagePrime).length := by simpa using hi'
  have hj'' : j<((ruleSchedule hi).map stagePrime).length := by simpa using hj'
  unfold rulePrime at he
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi'',
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj''] at he
  exact (ruleSchedule_nodup hi).getElem_inj_iff.mp he

theorem ruleSchedule_contains (hi p : ℕ) (hp : p.Prime) (h5 : 5≤p) (hhi : p≤hi) :
    ∃ i<(ruleSchedule hi).length,rulePrime (ruleSchedule hi) i=p := by
  have hmem : p∈(ruleSchedule hi).map stagePrime := by
    rw [ruleSchedule_eq]
    apply (fullSchedule_perm _).mem_iff.mpr
    obtain ⟨i,hi',he⟩ := coordPrime_contains ((primesBetween 48611 hi).sort (·≤·)) hp h5
      (fun hp' => (Finset.mem_sort _).mpr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hhi⟩,hp⟩))
    have hm := coordPrime_mem _ hi'
    rwa [he] at hm
  obtain ⟨i,hi',he⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨i,by simpa using hi',?_⟩
  unfold rulePrime
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']
  exact he

theorem ruleSchedule_half (hi : ℕ) (s : Stage) (h : s∈ruleSchedule hi) :
    s.1≤stagePrime s ∧ s.1+s.2=2*stagePrime s ∧ 2≤stagePrime s := by
  rw [ruleSchedule_eq] at h
  exact fullSchedule_half _ (fun q hq=> ((mem_filter.mp ((Finset.mem_sort _).mp hq)).2).two_le) s h

theorem ruleDelta_range (hi i : ℕ) :
    0≤ruleDelta (ruleSchedule hi) i ∧ ruleDelta (ruleSchedule hi) i≤1/2 := by
  let ss := ruleSchedule hi
  have hqN : 0<rulePrime ss i := lt_of_lt_of_le (by decide : 0<2) (rulePrime_ge_two hi i)
  have hq : (0:ℝ)<rulePrime ss i := by exact_mod_cast hqN
  unfold ruleDelta
  constructor
  · positivity
  · by_cases h : i<ss.length
    · have hm : ss.getD i (0,2)∈ss := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
        exact List.getElem_mem h
      have hsmall := (ruleSchedule_half hi _ hm).1
      have he := rulePrime_eq ss i h
      change ((ss.getD i (0,2)).1:ℝ)/(2*rulePrime ss i)≤1/2
      apply (div_le_iff₀ (by positivity)).mpr
      rw [← he] at hsmall
      have hsmallR : ((ss.getD i (0,2)).1:ℝ)≤rulePrime ss i := by exact_mod_cast hsmall
      linarith
    · have he : (ss.getD i (0,2)).1=0 := by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]; rfl
      change ((ss.getD i (0,2)).1:ℝ)/(2*rulePrime ss i)≤1/2
      rw [he]; norm_num

theorem ruleDelta_param (hi i : ℕ) (h : i<(ruleSchedule hi).length) :
    (rulePrime (ruleSchedule hi) i:ℝ)*ruleDelta (ruleSchedule hi) i=((ruleSchedule hi).getD i (0,2)).1/2 ∧
    1/((rulePrime (ruleSchedule hi) i:ℝ)*(1-ruleDelta (ruleSchedule hi) i))=
      2/((ruleSchedule hi).getD i (0,2)).2 := by
  let ss := ruleSchedule hi
  let s := ss.getD i (0,2)
  have hm : s∈ss := by
    dsimp [s]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    exact List.getElem_mem h
  have hh := ruleSchedule_half hi s hm
  have he := rulePrime_eq ss i h
  have hpN : 0<rulePrime ss i := lt_of_lt_of_le (by decide : 0<2) (rulePrime_ge_two hi i)
  have hp : (0:ℝ)<rulePrime ss i := by exact_mod_cast hpN
  have hd : (0:ℝ)<s.2 := by exact_mod_cast (by omega : 0<s.2)
  have hsum : (s.1:ℝ)+(s.2:ℝ)=2*rulePrime ss i := by rw [he]; exact_mod_cast hh.2.1
  change (rulePrime ss i:ℝ)*(s.1/(2*rulePrime ss i:ℝ))=s.1/2 ∧
    1/((rulePrime ss i:ℝ)*(1-s.1/(2*rulePrime ss i:ℝ)))=2/s.2
  constructor
  · field_simp
  · have hh' : (rulePrime ss i:ℝ)*(1-s.1/(2*rulePrime ss i:ℝ))=s.2/2 := by
      field_simp
      nlinarith
    rw [hh']
    field_simp

end NDCSGeneral
