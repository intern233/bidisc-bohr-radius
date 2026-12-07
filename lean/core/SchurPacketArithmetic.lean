import PackedMatrixArithmetic
import RawCubeIntegers
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert
abbrev Tbl := Nat → Nat → Int
abbrev Vec := Nat → Int
def radix : Int := 2^360
def denRaw : Int := 2^48
def denInv : Int := 2^184
def denMid : Int := 2^76

structure RowPacket where
  xp : Tbl
  xq : Tbl
  rp : Tbl
  rq : Tbl
  quad : Tbl
  mid : Tbl
  px : Vec
  qx : Vec
  cv : Vec
  ct : Vec
  pv : Vec
  qv : Vec

def numApprox (d : Nat) (a b : Tbl) (w : RowPacket) (i j : Nat) : Int :=
  (13843:Int)^(2*d)*denInv*denRaw*(a i j+b i j)+(4192:Int)^(2*d)*w.quad i j
def denApprox (d : Nat) : Int := 2*denInv*denRaw^2*(13843:Int)^(2*d)
def eyeAt (i j : Nat) : Int := if i=j then denRaw*denInv else 0

def rowPacketCheck (d : Nat) (a b c : Tbl) (w : RowPacket) (i : Nat) : Bool :=
  allUpTo (fun j => decide (
    (a i j).natAbs≤2^50 ∧ (b i j).natAbs≤2^50 ∧ (c i j).natAbs≤2^50 ∧
    (w.xp i j).natAbs≤2^229 ∧ (w.xq i j).natAbs≤2^229 ∧ (w.rp i j).natAbs≤2^56 ∧
    (w.rq i j).natAbs≤2^56 ∧ (w.quad i j).natAbs≤2^345 ∧
    2*(denApprox d*w.mid i j-numApprox d a b w i j*denMid).natAbs ≤ (denApprox d).natAbs)) 66 &&
  decide (w.px i=pack radix (fun j => w.xp i j) 66 0 ∧
    w.qx i=pack radix (fun j => w.xq i j) 66 0 ∧
    w.cv i=pack radix (fun j => c i j) 66 0 ∧
    w.ct i=pack radix (fun j => c j i) 66 0 ∧
    w.pv i=isum (fun j => w.xp i j*w.cv j) 66 ∧
    w.qv i=isum (fun j => w.xq i j*w.ct j) 66 ∧
    pack radix (fun j => eyeAt i j+w.rp i j) 66 0=isum (fun j => a i j*w.px j) 66 ∧
    pack radix (fun j => eyeAt i j+w.rq i j) 66 0=isum (fun j => b i j*w.qx j) 66 ∧
    pack radix (w.quad i) 66 0=isum (fun j => c i j*w.qv j+c j i*w.pv j) 66)

end BidiscBohr.SchurCert
