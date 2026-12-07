import KernelMatrixArithmetic
namespace BidiscBohr.Certificate.KernelMatrix

/-- The two polynomial bases are 2^w and 2^(w*(n+1)).
A high-column word reduces modulo 2^(w*n)-1 to the low-column word. -/
def wholeIdentity (n w modulus : Nat) (scale δ ao bo co geomLow geomHigh diag : Int)
    (wholeA : Nat) (b c : Nat → Nat) : Bool :=
  let lo := fun (word : Nat) (o : Int) => (Int.ofNat (word % modulus)) - o*geomLow
  let hi := fun (word : Nat) (o : Int) => (Int.ofNat word) - o*geomHigh
  let gram := isum (fun k => hi (b k) bo * lo (b k) bo) n
  let correction := isum (fun k =>
    (Int.ofNat (1 <<< (w*k))) * hi (c k) co +
    (Int.ofNat (1 <<< ((w*(n+1))*k))) * lo (c k) co) n
  decide (2*scale^2*(Int.ofNat wholeA - ao*geomLow*geomHigh) =
    2*gram + 2*δ*diag + correction)

def guardWords (n : Nat) (maskB maskC : Nat) (b c : Nat → Nat) :=
  allUpTo (fun k => decide ((b k &&& maskB)=b k ∧ (c k &&& maskC)=c k)) n

end BidiscBohr.Certificate.KernelMatrix
