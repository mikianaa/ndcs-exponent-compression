import NDCSGeneral.ChordNo15AllC49
namespace NDCSGeneral
namespace ChordNo15All
open NDCS CertStep GridCert SquarefreeGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def allStages : List Stage := sc0 ++ sc1 ++ sc2 ++ sc3 ++ sc4 ++ sc5 ++ sc6 ++ sc7 ++ sc8 ++ sc9 ++ sc10 ++ sc11 ++ sc12 ++ sc13 ++ sc14 ++ sc15 ++ sc16 ++ sc17 ++ sc18 ++ sc19 ++ sc20 ++ sc21 ++ sc22 ++ sc23 ++ sc24 ++ sc25 ++ sc26 ++ sc27 ++ sc28 ++ sc29 ++ sc30 ++ sc31 ++ sc32 ++ sc33 ++ sc34 ++ sc35 ++ sc36 ++ sc37 ++ sc38 ++ sc39 ++ sc40 ++ sc41 ++ sc42 ++ sc43 ++ sc44 ++ sc45 ++ sc46 ++ sc47 ++ sc48 ++ sc49
theorem allStages_eq : Centre5FourPrefix.gStages=allStages := by decide +kernel
theorem run_all : chordRun no15Base no15Prices thresholds Centre5FourPrefix.gStages (initial (10^40) 48) 0=st50 := by
  rw [allStages_eq]
  unfold allStages
  simp only [List.append_assoc]
  rw [chordRun_append,ck0]
  rw [chordRun_append,ck1]
  rw [chordRun_append,ck2]
  rw [chordRun_append,ck3]
  rw [chordRun_append,ck4]
  rw [chordRun_append,ck5]
  rw [chordRun_append,ck6]
  rw [chordRun_append,ck7]
  rw [chordRun_append,ck8]
  rw [chordRun_append,ck9]
  rw [chordRun_append,ck10]
  rw [chordRun_append,ck11]
  rw [chordRun_append,ck12]
  rw [chordRun_append,ck13]
  rw [chordRun_append,ck14]
  rw [chordRun_append,ck15]
  rw [chordRun_append,ck16]
  rw [chordRun_append,ck17]
  rw [chordRun_append,ck18]
  rw [chordRun_append,ck19]
  rw [chordRun_append,ck20]
  rw [chordRun_append,ck21]
  rw [chordRun_append,ck22]
  rw [chordRun_append,ck23]
  rw [chordRun_append,ck24]
  rw [chordRun_append,ck25]
  rw [chordRun_append,ck26]
  rw [chordRun_append,ck27]
  rw [chordRun_append,ck28]
  rw [chordRun_append,ck29]
  rw [chordRun_append,ck30]
  rw [chordRun_append,ck31]
  rw [chordRun_append,ck32]
  rw [chordRun_append,ck33]
  rw [chordRun_append,ck34]
  rw [chordRun_append,ck35]
  rw [chordRun_append,ck36]
  rw [chordRun_append,ck37]
  rw [chordRun_append,ck38]
  rw [chordRun_append,ck39]
  rw [chordRun_append,ck40]
  rw [chordRun_append,ck41]
  rw [chordRun_append,ck42]
  rw [chordRun_append,ck43]
  rw [chordRun_append,ck44]
  rw [chordRun_append,ck45]
  rw [chordRun_append,ck46]
  rw [chordRun_append,ck47]
  rw [chordRun_append,ck48]
  exact ck49
def fixedCost : ℕ := 109523809523809523809523809523809523809553
def roundedTotal : ℕ := 585744567005956226356303912773285548103688
theorem total_eq : st50.2+fixedCost=roundedTotal := by decide +kernel
end ChordNo15All
end NDCSGeneral
