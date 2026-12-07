import AxisRawNumeric
namespace Bohr135.Axis.Raw

def I.rootDown (n : Int) := (n.toNat.sqrt:Int)
def I.rootUp (n : Int) := let u := I.rootDown n; if u^2<n then u+1 else u
def I.root (A : I) : I := ⟨I.rootDown (I.S*A.lo),I.rootUp (I.S*A.hi)⟩
def familyReal (r : Row) (G : Grid) (j k : Nat) : I :=
  let f := lookup G false
  ((cos r).times (((left f j k).plus (down f j k)).halve)).minus (cross f j k)
def familyImag (r : Row) (G : Grid) (j k : Nat) : I :=
  let f := lookup G false
  (sin r).times (((left f j k).plus (down f j k)).halve)
def familyAbs (r : Row) (G : Grid) (j k : Nat) : I :=
  (((familyReal r G j k).sqr).plus (familyImag r G j k).sqr).root

def sumBlocks (f : Nat → I) : Nat → I
  | 0 => constZero
  | n+1 => (sumBlocks f n).plus (f n)
def minLower (f : Nat → I) : Nat → Int
  | 0 => I.S
  | n+1 => min (minLower f n) (f n).lo

/-- Store both total endpoints and the least individual lower endpoint. -/
structure Stat where
  lo : Int
  hi : Int
  min : Int
abbrev LayerStats := Array Stat
def readStat (ss : LayerStats) (n : Nat) : Stat := ss[n]?.getD ⟨0,0,0⟩

def checkStatsAt (r : Row) (G : Grid) (ss : LayerStats) (n : Nat) : Bool :=
  let f := fun j => familyAbs r G j (n-j)
  let total := sumBlocks f (n+1)
  let target := readStat ss n
  target.lo ≤ total.lo && total.hi ≤ target.hi && target.min ≤ minLower f (n+1)
def checkStats (r : Row) (G : Grid) (ss : LayerStats) :=
  (List.range 16).all (checkStatsAt r G ss)

def radiusBox : I := ⟨374878573426575639056189843,374879563778607067360409763⟩
def radiusPow : Nat → I | 0=>constOne | n+1=>(radiusPow n).times radiusBox
def tailBox : I := (((radiusPow 16).times (I.point 17).root).times (I.point 2))
def layerInterval (ss : LayerStats) (n : Nat) : I := ⟨(readStat ss n).lo,(readStat ss n).hi⟩
def gap (ref ss : LayerStats) := max 0
  (((sumBlocks (fun n => (radiusPow n).times ((layerInterval ref n).minus (layerInterval ss n))) 16).minus tailBox).lo)

def tmax : I := ⟨61897001964269013744956,61897001964269013744957⟩
def factor : I := ⟨2228292070713684494818423603,2228292070713684494818423604⟩
def cap (d : Nat) := (I.point (2*(d:Int)^2)).times (I.point (d+1:Int)).root

def errorCoefficient (d : Nat) (m : Int) : I :=
  let c := cap d
  let den := factor.times ⟨m,m⟩
  if 0<m && 0<den.lo then c.minimum
    ((tmax.times (I.point ((d:Int)^4))).times den.inv)
  else c

def nonlinear (ss : LayerStats) := (sumBlocks (fun j =>
  (radiusPow (j+1)).times (errorCoefficient (j+1) (readStat ss (j+1)).min)) 10).hi

end Bohr135.Axis.Raw
