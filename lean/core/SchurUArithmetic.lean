import RawCubeIntegers
import FrozenPhaseDyadic
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen BidiscBohr.Certificate.FrozenPhase
namespace BidiscBohr.SchurCert
def uNumer (k i j : Nat) : Int :=
  (4192:Int)^(degree (k+3))*rawDiff true (z k) i j

def uDen (k : Nat) : Int := 281474976710656*(13843:Int)^(degree (k+3))

def uRow (k : Fin 7) (i : Nat) : Bool :=
  allUpTo (fun j => decide ((uNumer k i j*(2:Int)^50-dyadicU k i j*uDen k).natAbs < (uDen k).natAbs)) 66
end BidiscBohr.SchurCert
