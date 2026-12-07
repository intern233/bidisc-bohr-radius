import WholePhaseArithmetic
namespace BidiscBohr.Certificate.KernelMatrix

/-- Each mask bounds one digit without enumerating the entire square table.
The source word A has one unused high digit between successive rows. -/
def wholeGuardCheck (n w rowLimit highLimit rowMask bMask cMask : Nat)
    (a : Nat) (b c : Nat → Nat) : Bool :=
  decide (a<highLimit) && allUpTo (fun k =>
    let row := (a >>> ((w*(n+1))*k)) % (2^(w*(n+1)))
    decide (row<rowLimit ∧ row &&& rowMask=row ∧
      b k<highLimit ∧ b k &&& bMask=b k ∧
      c k<highLimit ∧ c k &&& cMask=c k)) n

end BidiscBohr.Certificate.KernelMatrix
