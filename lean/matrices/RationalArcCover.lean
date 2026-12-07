import Init.Data.Rat

namespace BidiscBohr.Certificate.ArcPacket

abbrev Point := Rat × Rat
structure Row where
  observer : Bool
  firstMode : Nat
  secondMode : Nat
  firstPhase : Point
  secondPhase : Point
deriving DecidableEq

structure Arc where
  lo : Rat
  hi : Rat
  rotate : Bool
  conjugate : Bool

def direction (a : Arc) (x y : Rat) : Point :=
  let z := if a.rotate then (-y,x) else (x,y)
  (z.1, if a.conjugate then -z.2 else z.2)
def unit (a : Arc) (t : Rat) : Point := direction a ((1-t*t)/(1+t*t)) (2*t/(1+t*t))
def tangent (a : Arc) : Point :=
  direction a ((1-a.lo*a.hi)/(1+a.lo*a.hi)) ((a.lo+a.hi)/(1+a.lo*a.hi))
def vertices (a : Arc) := [unit a a.lo,tangent a,unit a a.hi]
def firstHalf (a : Arc) : Arc := {a with hi := (a.lo+a.hi)/2}
def secondHalf (a : Arc) : Arc := {a with lo := (a.lo+a.hi)/2}
inductive Tree where
  | leaf (ids : List Nat)
  | first (left right : Tree)
  | second (left right : Tree)

def expected (obs : Bool) (m n : Nat) (a b : Arc) : List Row :=
  (vertices a).flatMap fun u =>
    (if n=0 then [(0,0)] else vertices b).map fun v => ⟨obs,m,n,u,v⟩

def checkTree (row : Nat → Option Row) (obs : Bool) (m n : Nat) (tree : Tree)
    (a b : Arc) : Bool := match tree with
  | .leaf ids => decide ((ids.map row) = (expected obs m n a b).map some)
  | .first l r => checkTree row obs m n l (firstHalf a) b && checkTree row obs m n r (secondHalf a) b
  | .second l r => checkTree row obs m n l a (firstHalf b) && checkTree row obs m n r a (secondHalf b)

def allTree (V : Row → Prop) (obs : Bool) (m n : Nat) (tree : Tree) (a b : Arc) : Prop :=
  match tree with
  | .leaf _ => ∀ v ∈ expected obs m n a b, V v
  | .first l r => allTree V obs m n l (firstHalf a) b ∧ allTree V obs m n r (secondHalf a) b
  | .second l r => allTree V obs m n l a (firstHalf b) ∧ allTree V obs m n r a (secondHalf b)

/-- Every required vertex at every leaf is a recorded certified vertex.
This statement checks the actual lookup indices and all rational coordinates. -/
theorem checkedTree_valid {V : Row → Prop} {row : Nat → Option Row}
    (hrecord : ∀ i v, row i = some v → V v) (obs : Bool) (m n : Nat)
    (tree : Tree) (a b : Arc) (checked : checkTree row obs m n tree a b = true) :
    allTree V obs m n tree a b := by
  induction tree generalizing a b with
  | leaf ids =>
    change decide _ = true at checked
    have he := of_decide_eq_true checked
    intro v hv
    have hi : some v ∈ ids.map row := he ▸ List.mem_map_of_mem hv
    obtain ⟨i,_,h⟩ := List.mem_map.mp hi
    exact hrecord _ _ h
  | first l r hl hr =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp checked
    exact ⟨hl _ _ x,hr _ _ y⟩
  | second l r hl hr =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp checked
    exact ⟨hl _ _ x,hr _ _ y⟩

end BidiscBohr.Certificate.ArcPacket
