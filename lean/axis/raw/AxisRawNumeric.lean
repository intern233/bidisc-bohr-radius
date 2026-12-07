import Init
namespace Bohr135.Axis.Raw
structure Row where
  lo : Nat
  hi : Nat
structure I where
  lo : Int
  hi : Int
namespace I
def S : Int := 2^90
def plus (A B : I) : I := ⟨A.lo+B.lo,A.hi+B.hi⟩
def minus (A B : I) : I := ⟨A.lo-B.hi,A.hi-B.lo⟩
def neg (A : I) : I := ⟨-A.hi,-A.lo⟩
def down (n d : Int) := n/d
def up (n d : Int) := -(-n/d)
def times (A B : I) : I :=
  let a := A.lo*B.lo
  let b := A.hi*B.lo
  let c := A.lo*B.hi
  let d := A.hi*B.hi
  ⟨down (min (min a b) (min c d)) S, up (max (max a b) (max c d)) S⟩
def inv (A : I) : I := ⟨down (S^2) A.hi, up (S^2) A.lo⟩
def halve (A : I) : I := ⟨down A.lo 2,up A.hi 2⟩
def point (n : Int) : I := ⟨n*S,n*S⟩
def intersection (A B : I) := (⟨max A.lo B.lo,min A.hi B.hi⟩:I)
def abs (A : I) : I := ⟨max 0 (max (-A.hi) A.lo),max (-A.lo) A.hi⟩
def sqr (A : I) : I :=
  let a := abs A
  ⟨down (a.lo^2) S,up (a.hi^2) S⟩
def maximum (A B : I) : I := ⟨max A.lo B.lo,max A.hi B.hi⟩
def minimum (A B : I) : I := ⟨min A.lo B.lo,min A.hi B.hi⟩

end I
abbrev Grid := Array Nat
abbrev Table := Nat → Nat → I

def unpack (q offset : Nat) : Int := ((q / 2^(92*offset) % 2^92 : Nat):Int)-2^91
def lookup (G : Grid) (mid : Bool) (j k : Nat) : I :=
  let q := G[(j+k+1)^2/4+min j k]?.getD 0
  if mid then ⟨unpack q 0,unpack q 1⟩ else ⟨unpack q 2,unpack q 3⟩
def parameter (r : Row) : I := ⟨r.lo,r.hi⟩
def midNum (r : Row) := (r.lo+r.hi)/2
def midParameter (r : Row) : I := ⟨midNum r,midNum r⟩
def width (r : Row) := max (midNum r-r.lo) (r.hi-midNum r)
def wt (r : Row) (n : Nat) : Int := 2*(n:Int)*width r
def whole : I := ⟨-I.S,I.S⟩
def nonnegUnit : I := ⟨0,I.S⟩
def constOne := I.point 1
def constZero := I.point 0
def rawCos (a : I) := (constOne.minus a.sqr).times (constOne.plus a.sqr).inv
def rawSin (a : I) := (a.plus a).times (constOne.plus a.sqr).inv
def cos (r : Row) := (rawCos (parameter r)).intersection whole
def sin (r : Row) := (rawSin (parameter r)).intersection nonnegUnit
def midpointCos (r : Row) := rawCos (midParameter r)
def left (F : Table) (j k : Nat) := if j=0 then constZero else F (j-1) k
def down (F : Table) (j k : Nat) := if k=0 then constZero else F j (k-1)
def cross (F : Table) (j k : Nat) := if j=0 ∨ k=0 then constZero else F (j-1) (k-1)
def step (c : I) (F : Table) (j k : Nat) :=
  (c.times ((left F j k).plus (down F j k))).minus (cross F j k)
def enclosure (A B : I) := A.lo ≤ B.lo && B.hi ≤ A.hi
def expand (A : I) (w : Int) : I := ⟨A.lo-w,A.hi+w⟩

/-- Executable candidate endpoints, matching the original midpoint and
Lipschitz clipping step, with every recurrence checked. -/
def ValidAt (r : Row) (G : Grid) (j k : Nat) : Bool :=
  let pm := lookup G true
  let p := lookup G false
  if j+k=0 then enclosure (pm j k) constOne && enclosure (p j k) constOne else
    enclosure (pm j k) ((step (midpointCos r) pm j k).intersection whole) &&
    enclosure (p j k) ((step (cos r) p j k).intersection
      ((expand (pm j k) (wt r (j+k))).intersection whole))

def Valid (r : Row) (G : Grid) := (List.range 16).all fun n =>
  (List.range (n+1)).all fun j => ValidAt r G j (n-j)


end Bohr135.Axis.Raw
