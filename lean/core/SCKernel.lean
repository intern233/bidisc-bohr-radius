import SCBasisData
import SCPhaseData
import SCProduct00
import SCProduct01
import SCProduct10
import SCProduct11
import SCTarget0
import SCTarget1
import SCTarget2
import SCTarget3
namespace BidiscBohr.SC

def lag (f : Nat → Nat → Int) (j k a b : Nat) : Int :=
 if a ≤ j ∧ b ≤ k then f (j-a) (k-b) else 0

def first (j k : Nat) : Int := lag basis j k 1 0 + lag basis j k 0 1
def diag (j k : Nat) : Int := lag basis j k 1 1
def hnum (j k : Nat) : Gauss := ⟨C*first j k - 2*D^2*diag j k, -S*first j k⟩
def calcBasis (j k : Nat) : Int := if j+k=0 then 1 else C*first j k-D^2*diag j k
def calcSquare (j k : Nat) : Int :=
 ((rectIndices j k).map fun t => basis t.1 t.2 * basis (j-t.1) (k-t.2)).sum

def NatTerm := (Nat × Nat) × Gauss
def xa : Nat → List NatTerm
 | 0 => [((1,0),⟨-1,0⟩),((1,1),⟨C,-S⟩)]
 | _ => [((0,1),⟨0,-1⟩),((1,1),⟨S,C⟩)]
def yb : Nat → List NatTerm
 | 0 => [((0,0),⟨-C,-S⟩),((0,1),⟨D^2,0⟩)]
 | _ => [((0,0),⟨-S,C⟩),((1,0),⟨0,-D^2⟩)]
def calcProduct (j k p q : Nat) : Gauss :=
 (((xa p).flatMap fun x => (yb q).map fun y =>
   (x.2.mul y.2).scale (D^(12-j-k)*lag squareBasis j k (x.1.1+y.1.1) (x.1.2+y.1.2)))).foldr Gauss.add Gauss.zero

def product (j k p q : Nat) : Gauss :=
 match p,q with
 | 0,0 => ab00 j k
 | 0,_ => ab01 j k
 | _,0 => ab10 j k
 | _,_ => ab11 j k

def coordTest (x n : Int) (d : Nat) (b : Bounds) : Prop :=
 let a := if x < 0 then b.neg else b
 0 ≤ a.lo ∧ 0 ≤ a.hi ∧ a.lo^2*n*K^(2*d) ≤ W^2*x^2*L^(2*d) ∧
   W^2*x^2*U^(2*d) ≤ a.hi^2*n*K^(2*d)
instance (x n : Int) (d : Nat) (b : Bounds) : Decidable (coordTest x n d b) := by
 unfold coordTest
 infer_instance

def phaseTest (j k : Nat) : Prop :=
 let h := hnum j k
 let n := h.re^2+h.im^2
 if j+k=0 then h=Gauss.zero ∧ phaseBox j k=Rect.zero else
  0<n ∧ coordTest h.re n (j+k) (phaseBox j k).x ∧ coordTest h.im n (j+k) (phaseBox j k).y
instance (j k : Nat) : Decidable (phaseTest j k) := by unfold phaseTest; infer_instance

def calcEntry (j k p q : Nat) : Rect :=
 ((simplex (12-j-k)).map fun t => Rect.gmul (product t.1 t.2 p q)
   (phaseBox (j+t.1) (k+t.2))).foldr Rect.add Rect.zero

def hermFrom (m ch : Nat) (v : Nat → Nat → Rect) : Rect :=
 let c := v 0 0
 let d := v 1 1
 let b := v 0 1
 let a := v 1 0
 let (x,y) := match ch with
  | 0 => (c.x.add c.x, (c.y.add c.y).neg)
  | 1 => (d.x.add d.x, (d.y.add d.y).neg)
  | 2 => (b.x.add a.x, (b.y.add a.y).neg)
  | _ => (b.y.add a.y.neg,b.x.add a.x.neg)
 ⟨x.scale m,y.scale m⟩
def mult (j k : Nat) := if j+k=0 then 1 else 2
def herm (j k ch : Nat) : Rect := hermFrom (mult j k) ch (calcEntry j k)
def rounded (j k : Nat) (ch : Nat) : Gauss :=
 match ch with
 | 0 => rounded0 j k
 | 1 => rounded1 j k
 | 2 => rounded2 j k
 | _ => rounded3 j k
def rate (j k : Nat) (ch : Nat) : Nat :=
 match ch with
 | 0 => rate0 j k
 | 1 => rate1 j k
 | 2 => rate2 j k
 | _ => rate3 j k
def absI (z : Int) : Int := if z<0 then -z else z
def errI (b : Bounds) (z : Int) : Int :=
 max (absI (G*b.lo-W*Q*z)) (absI (G*b.hi-W*Q*z))
def rateTest (j k ch : Nat) : Prop :=
 let u := herm j k ch
 let z := rounded j k ch
 10^12 * (errI u.x z.re + errI u.y z.im) ≤ (rate j k ch : Int)* (2*G*W*Q)
instance (j k ch : Nat) : Decidable (rateTest j k ch) := by unfold rateTest; infer_instance
def basisTest (j k : Nat) : Prop :=
 basis j k=calcBasis j k ∧ squareBasis j k=calcSquare j k ∧ phaseTest j k
instance (j k : Nat) : Decidable (basisTest j k) := by unfold basisTest; infer_instance
def productTest (j k : Nat) : Prop :=
 product j k 0 0=calcProduct j k 0 0 ∧ product j k 0 1=calcProduct j k 0 1 ∧
 product j k 1 0=calcProduct j k 1 0 ∧ product j k 1 1=calcProduct j k 1 1
instance (j k : Nat) : Decidable (productTest j k) := by unfold productTest; infer_instance
def allRates (j k : Nat) : Prop := rateTest j k 0 ∧ rateTest j k 1 ∧ rateTest j k 2 ∧ rateTest j k 3
instance (j k : Nat) : Decidable (allRates j k) := by unfold allRates; infer_instance
end BidiscBohr.SC
