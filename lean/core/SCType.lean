import SCConstants
namespace BidiscBohr.SC

structure Gauss where
  re : Int
  im : Int
  deriving DecidableEq, Repr
structure Bounds where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr
structure Rect where
  x : Bounds
  y : Bounds
  deriving DecidableEq, Repr

def Gauss.zero : Gauss := ⟨0,0⟩
def Gauss.add (a b : Gauss) : Gauss := ⟨a.re+b.re,a.im+b.im⟩
def Gauss.mul (a b : Gauss) : Gauss := ⟨a.re*b.re-a.im*b.im,a.im*b.re+a.re*b.im⟩
def Gauss.scale (a : Int) (b : Gauss) : Gauss := ⟨a*b.re,a*b.im⟩
def Bounds.zero : Bounds := ⟨0,0⟩
def Bounds.add (a b : Bounds) : Bounds := ⟨a.lo+b.lo,a.hi+b.hi⟩
def Bounds.neg (a : Bounds) : Bounds := ⟨-a.hi,-a.lo⟩
def Bounds.scale (z : Int) (a : Bounds) : Bounds :=
 if 0 ≤ z then ⟨z*a.lo,z*a.hi⟩ else ⟨z*a.hi,z*a.lo⟩
def Rect.zero : Rect := ⟨Bounds.zero,Bounds.zero⟩
def Rect.add (a b : Rect) : Rect := ⟨a.x.add b.x,a.y.add b.y⟩
def Rect.gmul (z : Gauss) (a : Rect) : Rect :=
 ⟨(a.x.scale z.re).add (a.y.scale (-z.im)),(a.y.scale z.re).add (a.x.scale z.im)⟩
def simplex (n : Nat) : List (Nat × Nat) :=
 (List.range (n+1)).flatMap fun j => (List.range (n+1-j)).map fun k => (j,k)
def rectIndices (j k : Nat) : List (Nat × Nat) :=
 (List.range (j+1)).flatMap fun a => (List.range (k+1)).map fun b => (a,b)
end BidiscBohr.SC
