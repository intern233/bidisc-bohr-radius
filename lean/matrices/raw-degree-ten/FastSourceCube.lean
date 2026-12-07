import OriginalRowWords
import WholeMatchCore
namespace BidiscBohr.Certificate.Frozen
open KernelMatrix
structure FourRows where
  p : SourceWord
  q : SourceWord
  z : SourceWord
  next : SourceWord
deriving DecidableEq
def originalFour (b : Bool) (k i : Nat) : FourRows :=
  ⟨pWord b k i,qWord b k i,zW k i,zW k (up b i)⟩

def fastCubeRow (b : Bool) (i w : Nat) (offset p q : Int) (top bot : Nat) (src : FourRows) :=
  let shifted := up b i<66
  allUpTo (fun j =>
    let uj := up b j
    let z := (if shifted ∧ uj<66 then readWord src.next uj else 0)-readWord src.z j
    decide (wordEntry w offset top j = q*readWord src.p j ∧
      wordEntry w offset top (66+j) = p*z ∧
      wordEntry w offset bot (66+j) = q*readWord src.q j)) 66

end BidiscBohr.Certificate.Frozen
