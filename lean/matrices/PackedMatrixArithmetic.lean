import KernelMatrixArithmetic

namespace BidiscBohr.Certificate.KernelMatrix

def pack (base : Int) (f : Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | n+1, start => f start + base * pack base f n (start+1)

def packedTest (n : Nat) (scale base coeffBound factorBound : Int)
    (a b r : Nat → Nat → Int) (c : Nat → Int) (i : Nat) : Bool :=
  let m := fun j => scale^2 * a i j - r i j
  (allUpTo (fun j => decide (((Int.ofNat (m j).natAbs) ≤ coeffBound) ∧
    ((Int.ofNat (b i j).natAbs) ≤ factorBound) ∧ (a i j = a j i))) n) &&
  (decide (isum (fun j => Int.ofNat (r i j).natAbs) n < 2 * r i i)) &&
  (decide (c i = pack base (fun j => b j i) n 0)) &&
  (decide (pack base m n 0 = isum (fun k => b i k * c k) n))

end BidiscBohr.Certificate.KernelMatrix
