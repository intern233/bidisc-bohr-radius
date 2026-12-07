import PhaseSourceCore
namespace BidiscBohr.Certificate.FrozenPhase
open KernelMatrix

def smallGridRow (m cut : Nat) (y : Int) (t : Basis) (i : Nat) : Int :=
  pack y (fun j => basisEntry t (i+cut) (j+cut)) m 0

def memoRowsValid (m cut : Nat) (y : Int) (t : Basis) (f : Nat → Int) :=
  allUpTo (fun i => decide (f i=smallGridRow m cut y t i)) m

end BidiscBohr.Certificate.FrozenPhase
