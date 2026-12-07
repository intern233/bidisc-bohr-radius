import SchurInverseControl
import FrozenDegreeTen
open Matrix Finset Bidisc.CoeffGram BidiscBohr.Certificate.Frozen
noncomputable section
namespace BidiscBohr.SchurCert
def trueU (k : Fin 63) := shiftDual (J true) (matrixMode k)
def trueB (k : Fin 63) := trueBase (matrixP true k) (matrixQ true k) (trueU k)
def trueM : M := shiftDual (J true) matrixBase-∑ k,trueB k
end BidiscBohr.SchurCert
