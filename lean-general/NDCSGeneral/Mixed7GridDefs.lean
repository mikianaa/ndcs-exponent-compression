import NDCSGeneral.ChordGridProgram
import NDCSGeneral.Average7Prefix
namespace NDCSGeneral
open NDCS GridCert SquarefreeGrid

def mixed7FullRows : List Row := [⟨5,1,0⟩,⟨1,5,0⟩]
def mixed7BaseRows : List Row := [⟨5,1,0⟩,⟨1,5,3⟩]
def mixed7Prices : List (List Row) := [[⟨1,5,3⟩]]
end NDCSGeneral
