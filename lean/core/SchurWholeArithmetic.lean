import KernelMatrixArithmetic
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole
def n : Nat := 66
def width : Nat := 704
def gap : Nat := width*(n+1)
def bits (a : Nat) := 1 <<< a
def rep (b j : Nat) := (bits (b*j)-1)/(bits b-1)
def geoLow := rep width n
def geoHigh := rep gap n
def modulus := bits (width*n)-1

structure Word where
  offset : Nat
  value : Nat
  rows : Nat → Nat
  cols : Nat → Nat

def lowRow (a : Word) (i : Nat) : Nat := a.rows i
def highCol (a : Word) (i : Nat) : Nat :=
  (a.cols i * rep (width*n) n) &&& ((2*a.offset-1)*geoHigh)
def eval (a : Word) : Int := (a.value:Int) - (a.offset:Int)*geoLow*geoHigh
def row (a : Word) (i : Nat) : Int := lowRow a i - (a.offset:Int)*geoLow
def col (a : Word) (i : Nat) : Int := highCol a i - (a.offset:Int)*geoHigh
def lowCol (a : Word) (i : Nat) : Int := (highCol a i % modulus:Nat) - (a.offset:Int)*geoLow
def product (a b : Word) : Int := isum (fun i => col a i*row b i) n
def transposeEval (a : Word) : Int := isum (fun i => (bits (gap*i):Int)*lowCol a i) n
def wordOK (a : Word) : Bool :=
  decide (0<a.offset ∧ 2*a.offset < bits width ∧ a.value<bits (gap*n)) &&
  allUpTo (fun i => let r := lowRow a i
    decide (r<bits (width*n) ∧ r &&& ((2*a.offset-1)*geoLow)=r ∧ highCol a i<bits (gap*n))) n &&
  decide (isum (fun i => (bits (gap*i):Int)*row a i) n = eval a) &&
  decide (isum (fun i => (bits (width*i):Int)*col a i) n = eval a)

def expandStep (b w s : Nat) (k : Nat) :=
   (k ||| (k <<< ((w-b)*s))) &&& ((bits (s*b)-1)*rep (s*w) ((n+s-1)/s))
def expand (b w : Nat) (k : Nat) :=
  expandStep b w 1 (expandStep b w 2 (expandStep b w 4 (expandStep b w 8
    (expandStep b w 16 (expandStep b w 32 (expandStep b w 64 k))))))
def theDiagonal : Int := rep (gap+width) n

structure Mode where
  a : Word
  b : Word
  c : Word
  ct : Word
  xp : Word
  xq : Word
  rp : Word
  rq : Word
  yp : Word
  yq : Word
  quad : Word
  mid : Word
  loss : Word
  complement : Word

def solveCheck (a x r : Word) :=
  decide (product a x = (2:Int)^232*theDiagonal + eval r)
def quadCheck (m : Mode) :=
  decide (transposeEval m.c = eval m.ct ∧ product m.xp m.c = eval m.yp ∧
    product m.xq m.ct = eval m.yq ∧ product m.c m.yq + product m.ct m.yp = eval m.quad)
def roundCoeff (d : Nat) : Int := (13843:Int)^(2*d)*(2:Int)^184*(2:Int)^48
def roundCoefU (d : Nat) : Int := (4192:Int)^(2*d)
def roundDen (d : Nat) : Int := 2*(2:Int)^184*(2:Int)^96*(13843:Int)^(2*d)
def unitGrid : Int := (geoLow:Int)*geoHigh

-- Loss and its complement encode nonnegative integer entries summing to the denominator.
def roundCheck (m : Mode) (d : Nat) := decide (
  roundDen d * eval m.mid - (roundCoeff d * (eval m.a+eval m.b) + roundCoefU d * eval m.quad)*(2:Int)^76 =
    eval m.loss + ((m.loss.offset:Int)-roundDen d/2)*unitGrid ∧
  eval m.loss + eval m.complement =
    (roundDen d-(m.loss.offset:Int)-(m.complement.offset:Int))*unitGrid)
def limitOK (m : Mode) (d : Nat) : Bool :=
  let A := (m.a.offset:Int)
  let B := (m.b.offset:Int)
  let C := (m.c.offset:Int)
  let T := (m.ct.offset:Int)
  let P := (m.xp.offset:Int)
  let Q := (m.xq.offset:Int)
  let EP := (m.rp.offset:Int)
  let EQ := (m.rq.offset:Int)
  let YP := (m.yp.offset:Int)
  let YQ := (m.yq.offset:Int)
  let G := (m.quad.offset:Int)
  let V := (m.mid.offset:Int)
  let L := (m.loss.offset:Int)
  let E := (m.complement.offset:Int)
  let D := roundDen d
  let Z := (bits width:Int)
  decide (P≤2^229 ∧ Q≤2^229 ∧ C≤2^50 ∧ EP≤2^56 ∧ EQ≤2^56 ∧ C+T<Z ∧
    66*A*P+(2^232+EP)<Z ∧ 66*B*Q+(2^232+EQ)<Z ∧
    66*P*C+YP<Z ∧ 66*Q*T+YQ<Z ∧ 66*C*YQ+66*T*YP+G<Z ∧
    D.natAbs*V+(2:Int)^76*(roundCoeff d*(A+B)+roundCoefU d*G)+
      (L+((L-D/2).natAbs:Int))<Z ∧
    L+E+((D-L-E).natAbs:Int)<Z ∧ 2*(D/2)=D)
end BidiscBohr.SchurCert.Whole
