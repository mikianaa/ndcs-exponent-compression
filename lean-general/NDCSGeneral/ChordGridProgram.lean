/- Rounded two-core chord grid. Prices use positive differences of
   nonnegative row payoffs; threshold excesses bound the largest allowed
   number of prices. -/
import NDCSGeneral.BareChord
import NDCSGeneral.Centre5FourPrefix
namespace NDCSGeneral
open NDCS Finset CertStep GridCert SquarefreeGrid

def diffRowsCost (u : List ℕ) (t d : ℕ) : List Row → ℕ → ℕ
  | [],a=>a
  | r::rs,a=>force (a+cdiv (r.w*(rowA t 0 u (2*r.h) 0-rowA t r.r u (2*r.h) 0)) d)
      fun a' => diffRowsCost u t d rs a'

def chordStage (base : List Row) (prices : List (List Row)) (thresholds : List ℕ)
    (u : List ℕ) (t d : ℕ) : ℕ :=
  rowsCost u t d base 0 + ((prices.zip thresholds).map fun z=>diffRowsCost u t d z.1 0-z.2).sum

def chordRun (base : List Row) (prices : List (List Row)) (thresholds : List ℕ) :
    List Stage → List ℕ → ℕ → List ℕ × ℕ
  | [],u,a=>(u,a)
  | (t,d)::ss,u,a=>force (a+chordStage base prices thresholds u t d) fun a'=>
      chordRun base prices thresholds ss (strictList (step u 1 1 d 1)) a'

theorem chordRun_append (base : List Row) (prices : List (List Row)) (thresholds : List ℕ)
    (xs ys : List Stage) (u : List ℕ) (a : ℕ) :
    chordRun base prices thresholds (xs++ys) u a=
      chordRun base prices thresholds ys (chordRun base prices thresholds xs u a).1
        (chordRun base prices thresholds xs u a).2 := by
  induction xs generalizing u a with
  | nil=>rfl
  | cons s ss ih=>
    rcases s with ⟨t,d⟩
    simp only [List.cons_append,chordRun,force_eq]
    exact ih _ _

def no15Base : List Row := [⟨20,1,0⟩,⟨20,2,1⟩,⟨10,3,2⟩,⟨10,6,5⟩]
def no15Prices : List (List Row) :=
  [[⟨20,2,1⟩,⟨2,6,5⟩],[⟨10,3,2⟩,⟨4,6,5⟩],[⟨4,6,5⟩]]
def two15Base : List Row := [⟨40,1,0⟩,⟨10,3,2⟩,⟨10,5,4⟩]
def two15Prices : List (List Row) :=
  [[],[⟨10,3,2⟩,⟨5,5,4⟩],[⟨5,5,4⟩]]

end NDCSGeneral
