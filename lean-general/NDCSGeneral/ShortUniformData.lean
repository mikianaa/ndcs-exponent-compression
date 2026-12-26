import NDCSGeneral.RuleTotal
namespace NDCSGeneral
namespace ShortUniform
open NDCS Finset CertStep GridCert SquarefreeGrid Average7Prefix BinaryRuleCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
attribute [local irreducible] bStages run
def uSt0 : List ℕ × ℕ := (initial (10^40) 48,0)
def uSt1 : List ℕ × ℕ := (LargeCentreGe13.gSt1.1,43614817560393581653270442661023230709373)
def uSt2 : List ℕ × ℕ := (LargeCentreGe13.gSt2.1,44200051763825707272101530876811192199893)
def uSt3 : List ℕ × ℕ := (LargeCentreGe13.gSt3.1,44383364278124590171105945676896422789831)
def uSt4 : List ℕ × ℕ := (LargeCentreGe13.gSt4.1,44492615448364725470285846771179714224086)
def uSt5 : List ℕ × ℕ := (LargeCentreGe13.gSt5.1,44554992683098046288138169874450067059173)
def uSt6 : List ℕ × ℕ := (LargeCentreGe13.gSt6.1,44604406602052868114841566212673801337679)
def uSt7 : List ℕ × ℕ := (LargeCentreGe13.gSt7.1,44640772029114609748050738676534394738607)
def uSt8 : List ℕ × ℕ := (LargeCentreGe13.gSt8.1,44665105774861144954209450137828807485572)
def uSt9 : List ℕ × ℕ := (LargeCentreGe13.gSt9.1,44685235656793446054459997774950905929879)
def uSt10 : List ℕ × ℕ := (LargeCentreGe13.gSt10.1,44703002654605183422929748867731035909352)
def uSt11 : List ℕ × ℕ := (LargeCentreGe13.gSt11.1,44718469432723615232158594329224642192429)
def uSt12 : List ℕ × ℕ := (LargeCentreGe13.gSt12.1,44731505894256190551672951326185860001656)
def uSt13 : List ℕ × ℕ := (LargeCentreGe13.gSt13.1,44742176711597604306457105375555755623982)
def uSt14 : List ℕ × ℕ := (LargeCentreGe13.gSt14.1,44750466515155451749355247490744503831378)
def uSt15 : List ℕ × ℕ := (LargeCentreGe13.gSt15.1,44757366276516625827380221318348128363968)
def uSt16 : List ℕ × ℕ := (LargeCentreGe13.gSt16.1,44763848180121484226323936796292007847211)
def uSt17 : List ℕ × ℕ := (LargeCentreGe13.gSt17.1,44769907329996332820252638927639029962511)
def uSt18 : List ℕ × ℕ := (LargeCentreGe13.gSt18.1,44775555791681733930416123880880708816192)
def uSt19 : List ℕ × ℕ := (LargeCentreGe13.gSt19.1,44780793759627229688125746486284798055867)
def uSt20 : List ℕ × ℕ := (LargeCentreGe13.gSt20.1,44785544164846469425642477282895582160735)
theorem uCheck0 : run uniformRuleRows bChunk0 uSt0.1 uSt0.2=uSt1 := by decide +kernel
theorem uCheck1 : run uniformRuleRows chunk1 uSt1.1 uSt1.2=uSt2 := by decide +kernel
theorem uCheck2 : run uniformRuleRows chunk2 uSt2.1 uSt2.2=uSt3 := by decide +kernel
theorem uCheck3 : run uniformRuleRows chunk3 uSt3.1 uSt3.2=uSt4 := by decide +kernel
theorem uCheck4 : run uniformRuleRows chunk4 uSt4.1 uSt4.2=uSt5 := by decide +kernel
theorem uCheck5 : run uniformRuleRows chunk5 uSt5.1 uSt5.2=uSt6 := by decide +kernel
theorem uCheck6 : run uniformRuleRows chunk6 uSt6.1 uSt6.2=uSt7 := by decide +kernel
theorem uCheck7 : run uniformRuleRows chunk7 uSt7.1 uSt7.2=uSt8 := by decide +kernel
theorem uCheck8 : run uniformRuleRows chunk8 uSt8.1 uSt8.2=uSt9 := by decide +kernel
theorem uCheck9 : run uniformRuleRows chunk9 uSt9.1 uSt9.2=uSt10 := by decide +kernel
theorem uCheck10 : run uniformRuleRows chunk10 uSt10.1 uSt10.2=uSt11 := by decide +kernel
theorem uCheck11 : run uniformRuleRows chunk11 uSt11.1 uSt11.2=uSt12 := by decide +kernel
theorem uCheck12 : run uniformRuleRows chunk12 uSt12.1 uSt12.2=uSt13 := by decide +kernel
theorem uCheck13 : run uniformRuleRows chunk13 uSt13.1 uSt13.2=uSt14 := by decide +kernel
theorem uCheck14 : run uniformRuleRows chunk14 uSt14.1 uSt14.2=uSt15 := by decide +kernel
theorem uCheck15 : run uniformRuleRows chunk15 uSt15.1 uSt15.2=uSt16 := by decide +kernel
theorem uCheck16 : run uniformRuleRows chunk16 uSt16.1 uSt16.2=uSt17 := by decide +kernel
theorem uCheck17 : run uniformRuleRows chunk17 uSt17.1 uSt17.2=uSt18 := by decide +kernel
theorem uCheck18 : run uniformRuleRows chunk18 uSt18.1 uSt18.2=uSt19 := by decide +kernel
theorem uCheck19 : run uniformRuleRows chunk19 uSt19.1 uSt19.2=uSt20 := by decide +kernel
def pref1 : List Stage := bChunk0
def suff1 : List Stage := chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19
theorem split1 : bStages=pref1++suff1 := by unfold bStages pref1 suff1; simp only [List.append_assoc]
theorem preLen1 : pref1.length=251 := by decide +kernel
theorem preTake1 : bStages.take 251=pref1 := by rw [split1,← preLen1,List.take_append_length]
theorem preRun1 : run uniformRuleRows pref1 uSt0.1 uSt0.2=uSt1 := by
  exact uCheck0
theorem suffRun1 : run uniformRuleRows suff1 uSt1.1 uSt1.2=uSt20 := by
  unfold suff1
  try simp only [List.append_assoc]
  rw [run_append,uCheck1]
  rw [run_append,uCheck2]
  rw [run_append,uCheck3]
  rw [run_append,uCheck4]
  rw [run_append,uCheck5]
  rw [run_append,uCheck6]
  rw [run_append,uCheck7]
  rw [run_append,uCheck8]
  rw [run_append,uCheck9]
  rw [run_append,uCheck10]
  rw [run_append,uCheck11]
  rw [run_append,uCheck12]
  rw [run_append,uCheck13]
  rw [run_append,uCheck14]
  rw [run_append,uCheck15]
  rw [run_append,uCheck16]
  rw [run_append,uCheck17]
  rw [run_append,uCheck18]
  exact uCheck19
def pref2 : List Stage := bChunk0 ++ chunk1
def suff2 : List Stage := chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19
theorem split2 : bStages=pref2++suff2 := by unfold bStages pref2 suff2; simp only [List.append_assoc]
theorem preLen2 : pref2.length=501 := by decide +kernel
theorem preTake2 : bStages.take 501=pref2 := by rw [split2,← preLen2,List.take_append_length]
theorem preRun2 : run uniformRuleRows pref2 uSt0.1 uSt0.2=uSt2 := by
  unfold pref2
  try simp only [List.append_assoc]
  rw [run_append,uCheck0]
  exact uCheck1
theorem suffRun2 : run uniformRuleRows suff2 uSt2.1 uSt2.2=uSt20 := by
  unfold suff2
  try simp only [List.append_assoc]
  rw [run_append,uCheck2]
  rw [run_append,uCheck3]
  rw [run_append,uCheck4]
  rw [run_append,uCheck5]
  rw [run_append,uCheck6]
  rw [run_append,uCheck7]
  rw [run_append,uCheck8]
  rw [run_append,uCheck9]
  rw [run_append,uCheck10]
  rw [run_append,uCheck11]
  rw [run_append,uCheck12]
  rw [run_append,uCheck13]
  rw [run_append,uCheck14]
  rw [run_append,uCheck15]
  rw [run_append,uCheck16]
  rw [run_append,uCheck17]
  rw [run_append,uCheck18]
  exact uCheck19
def pref3 : List Stage := bChunk0 ++ chunk1 ++ chunk2
def suff3 : List Stage := chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19
theorem split3 : bStages=pref3++suff3 := by unfold bStages pref3 suff3; simp only [List.append_assoc]
theorem preLen3 : pref3.length=751 := by decide +kernel
theorem preTake3 : bStages.take 751=pref3 := by rw [split3,← preLen3,List.take_append_length]
theorem preRun3 : run uniformRuleRows pref3 uSt0.1 uSt0.2=uSt3 := by
  unfold pref3
  try simp only [List.append_assoc]
  rw [run_append,uCheck0]
  rw [run_append,uCheck1]
  exact uCheck2
theorem suffRun3 : run uniformRuleRows suff3 uSt3.1 uSt3.2=uSt20 := by
  unfold suff3
  try simp only [List.append_assoc]
  rw [run_append,uCheck3]
  rw [run_append,uCheck4]
  rw [run_append,uCheck5]
  rw [run_append,uCheck6]
  rw [run_append,uCheck7]
  rw [run_append,uCheck8]
  rw [run_append,uCheck9]
  rw [run_append,uCheck10]
  rw [run_append,uCheck11]
  rw [run_append,uCheck12]
  rw [run_append,uCheck13]
  rw [run_append,uCheck14]
  rw [run_append,uCheck15]
  rw [run_append,uCheck16]
  rw [run_append,uCheck17]
  rw [run_append,uCheck18]
  exact uCheck19
def pref4 : List Stage := bChunk0 ++ chunk1 ++ chunk2 ++ chunk3
def suff4 : List Stage := chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19
theorem split4 : bStages=pref4++suff4 := by unfold bStages pref4 suff4; simp only [List.append_assoc]
theorem preLen4 : pref4.length=1001 := by decide +kernel
theorem preTake4 : bStages.take 1001=pref4 := by rw [split4,← preLen4,List.take_append_length]
theorem preRun4 : run uniformRuleRows pref4 uSt0.1 uSt0.2=uSt4 := by
  unfold pref4
  try simp only [List.append_assoc]
  rw [run_append,uCheck0]
  rw [run_append,uCheck1]
  rw [run_append,uCheck2]
  exact uCheck3
theorem suffRun4 : run uniformRuleRows suff4 uSt4.1 uSt4.2=uSt20 := by
  unfold suff4
  try simp only [List.append_assoc]
  rw [run_append,uCheck4]
  rw [run_append,uCheck5]
  rw [run_append,uCheck6]
  rw [run_append,uCheck7]
  rw [run_append,uCheck8]
  rw [run_append,uCheck9]
  rw [run_append,uCheck10]
  rw [run_append,uCheck11]
  rw [run_append,uCheck12]
  rw [run_append,uCheck13]
  rw [run_append,uCheck14]
  rw [run_append,uCheck15]
  rw [run_append,uCheck16]
  rw [run_append,uCheck17]
  rw [run_append,uCheck18]
  exact uCheck19
end ShortUniform
end NDCSGeneral
