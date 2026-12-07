import PackedMatrixArithmetic
namespace BidiscBohr.Certificate.KernelMatrix

def geo (β : Int) : Nat → Int
  | 0 => 0
  | n+1 => 1 + β * geo β n

def digit (w : Nat) (o : Int) (z : Nat) (j : Nat) : Int :=
  ((z >>> (w*j)) % (2^w) : Nat) - o

def unpacked (w n : Nat) (o : Int) (z : Nat) : Int :=
  (Int.ofNat (z % (2^(w*n)))) - o * geo (2^w) n

def wideCheck (n w : Nat) (scale coeffBound factorBound ao bo ro : Int)
    (a b r : Nat → Nat) (i : Nat) : Bool :=
  let A := fun i j => digit w ao (a i) j
  let B := fun i j => digit w bo (b j) i
  let R := fun i j => digit w ro (r i) j
  (allUpTo (fun j => decide (((Int.ofNat (scale^2*A i j-R i j).natAbs) ≤ coeffBound) ∧
      ((Int.ofNat (B i j).natAbs) ≤ factorBound) ∧ (A i j = A j i))) n) &&
    (decide (isum (fun j => Int.ofNat (R i j).natAbs) n < 2*R i i)) &&
    (decide (scale^2 * unpacked w n ao (a i) - unpacked w n ro (r i) =
      isum (fun k => B i k * unpacked w n bo (b k)) n))
end BidiscBohr.Certificate.KernelMatrix
