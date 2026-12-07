import FrozenPhaseDyadic
namespace BidiscBohr.Certificate.FrozenPhase
inductive Basis
  | main | band (k : Fin 7) | sym (k : Fin 7) | skew (k : Fin 7)
  | identity | initial | head | observationReal | observationImag
deriving DecidableEq

def basisEntry (f : Basis) (i j : Nat) : Int :=
  match f with
  | .main => dyadicBase i j
  | .band k => dyadicB k i j
  | .sym k => dyadicU k i j+dyadicU k j i
  | .skew k => dyadicU k i j-dyadicU k j i
  | .identity => if i=j then 1 else 0
  | .initial => if i=0 ∧ j=0 then 1 else 0
  | .head => if i=j ∧ (i=1 ∨ i=2) then 1 else 0
  | .observationReal =>
    match i,j with
    | 0,0 => 10002
    | 0,1 | 1,0 => -6000
    | 0,2 | 2,0 => -4000
    | 1,1 | 2,2 => 10000
    | _,_ => 0
  | .observationImag =>
    match i,j with
    | 0,1 | 2,0 => 4900
    | 1,0 | 0,2 => -4900
    | _,_ => 0

structure Term where
  basis : Basis
  imag : Bool
  weight : Int
deriving DecidableEq

structure Recipe where
  cut : Nat
  doubled : Bool
  den : Nat
  terms : List Term

def dim (r : Recipe) : Nat := (if r.doubled then 2 else 1)*(66-r.cut)

def realBasis (cut : Nat) (doubled imag : Bool) (t : Basis) (i j : Nat) : Int :=
  let m := 66-cut
  let ri := if i<m then i else i-m
  let rj := if j<m then j else j-m
  let z := basisEntry t (ri+cut) (rj+cut)
  if !doubled then (if imag then 0 else z)
  else if i<m then (if j<m then (if imag then 0 else z) else (if imag then -z else 0))
  else if j<m then (if imag then z else 0) else (if imag then 0 else z)

def originalPhaseInteger (r : Recipe) (i j : Nat) : Int :=
  (r.terms.map fun t => t.weight*realBasis r.cut r.doubled t.imag t.basis i j).sum
end BidiscBohr.Certificate.FrozenPhase
