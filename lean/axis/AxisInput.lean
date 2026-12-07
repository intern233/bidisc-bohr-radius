import FixedEvaluator
namespace Bohr135.Axis.Input
open Bohr135.Axis
abbrev Grid := Array ℕ
abbrev Table := ℕ → ℕ → Fixed

def unpack (q offset : ℕ) : ℤ := ((q / 2^(92*offset) % 2^92 : ℕ):ℤ)-2^91
def lookup (G : Grid) (mid : Bool) (j k : ℕ) : Fixed :=
  let q := G[(j+k+1)^2/4+min j k]?.getD 0
  if mid then ⟨unpack q 0,unpack q 1⟩ else ⟨unpack q 2,unpack q 3⟩
def parameter (r : Row) : Fixed := ⟨r.lo,r.hi⟩
def midNum (r : Row) := (r.lo+r.hi)/2
def midParameter (r : Row) : Fixed := ⟨midNum r,midNum r⟩
def width (r : Row) := max (midNum r-r.lo) (r.hi-midNum r)
def wt (r : Row) (n : ℕ) : ℤ := 2*(n:ℤ)*width r
def whole : Fixed := ⟨-Fixed.S,Fixed.S⟩
def nonnegUnit : Fixed := ⟨0,Fixed.S⟩
def constOne := Fixed.point 1
def constZero := Fixed.point 0
def rawCos (a : Fixed) := (constOne.minus a.sqr).times (constOne.plus a.sqr).inv
def rawSin (a : Fixed) := (a.plus a).times (constOne.plus a.sqr).inv
def cos (r : Row) := (rawCos (parameter r)).intersection whole
def sin (r : Row) := (rawSin (parameter r)).intersection nonnegUnit
def midpointCos (r : Row) := rawCos (midParameter r)
def left (F : Table) (j k : ℕ) := if j=0 then constZero else F (j-1) k
def down (F : Table) (j k : ℕ) := if k=0 then constZero else F j (k-1)
def cross (F : Table) (j k : ℕ) := if j=0 ∨ k=0 then constZero else F (j-1) (k-1)
def step (c : Fixed) (F : Table) (j k : ℕ) :=
  (c.times ((left F j k).plus (down F j k))).minus (cross F j k)
def enclosure (A B : Fixed) := A.lo ≤ B.lo && B.hi ≤ A.hi
def expand (A : Fixed) (w : ℤ) : Fixed := ⟨A.lo-w,A.hi+w⟩

/-- Executable candidate endpoints, matching the original midpoint and
Lipschitz clipping step, with every recurrence checked. -/
def ValidAt (r : Row) (G : Grid) (j k : ℕ) : Bool :=
  let pm := lookup G true
  let p := lookup G false
  if j+k=0 then enclosure (pm j k) constOne && enclosure (p j k) constOne else
    enclosure (pm j k) ((step (midpointCos r) pm j k).intersection whole) &&
    enclosure (p j k) ((step (cos r) p j k).intersection
      ((expand (pm j k) (wt r (j+k))).intersection whole))

def Valid (r : Row) (G : Grid) := (List.range 16).all fun n =>
  (List.range (n+1)).all fun j => ValidAt r G j (n-j)

def familyReal (r : Row) (G : Grid) (j k : ℕ) : Fixed :=
  let T := lookup G false
  ((cos r).times (((left T j k).plus (down T j k)).halve)).minus (cross T j k)
def familyImag (r : Row) (G : Grid) (j k : ℕ) : Fixed :=
  let T := lookup G false
  (sin r).times (((left T j k).plus (down T j k)).halve)
def familyAbs (r : Row) (G : Grid) (j k : ℕ) : Fixed :=
  (((familyReal r G j k).sqr).plus (familyImag r G j k).sqr).root

end Bohr135.Axis.Input
