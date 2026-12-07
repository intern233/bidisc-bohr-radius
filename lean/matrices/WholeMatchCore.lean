import KernelMatrixArithmetic
namespace BidiscBohr.Certificate.KernelMatrix
def wordRow (n w z i : Nat) :=
  (z >>> ((w*(n+1))*i)) % (2^(w*(n+1)))
def wordEntry (w : Nat) (o : Int) (row j : Nat) :=
  ((row >>> (w*j)) % (2^w) : Nat) - o
def compareSourceRow (n w : Nat) (o : Int) (word : Nat) (f : Nat → Nat → Int) (i : Nat) :=
  allUpTo (fun j => decide (wordEntry w o word j = f i j)) n
end BidiscBohr.Certificate.KernelMatrix
