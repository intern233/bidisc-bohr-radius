import PhaseRawRecipe
import PackedMatrixArithmetic
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.Certificate.FrozenPhase

/-- Core-only evaluator used to certify the basis arrays once per radix. -/
def basisGrid (n cut : Nat) (doubled imag : Bool) (t : Basis) (x y : Int) : Int :=
  pack x (fun i => pack y (fun j => realBasis cut doubled imag t i j) n 0) n 0

def evalCore (terms : List Term) (f : Basis → Bool → Int) : Int :=
  (terms.map fun t => t.weight*f t.basis t.imag).sum

end BidiscBohr.Certificate.FrozenPhase
