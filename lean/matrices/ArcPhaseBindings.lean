import ActualArcData
import PhaseRecipes
import BandRatChecks
open BidiscBohr.Certificate
namespace BidiscBohr.Certificate.FrozenPhase
abbrev RTerm := Basis × Bool × Rat

def RationalMode (m : Nat) (b : Rat) (v : Rat × Rat) : List RTerm :=
  if hk : m-3<7 then
    let k : Fin 7 := ⟨m-3,hk⟩
    [(.band k,false,b),(.sym k,false,v.1),(.skew k,true,v.2)]
  else []

def absv (a : Rat) := if a<0 then -a else a

def slot (p : Rat × Rat) (b : Rat) : Rat := absv b+2*(absv p.1+absv p.2)

def readTerms (terms : List Term) (den : Nat) : List RTerm :=
  terms.map fun t => (t.basis,t.imag,(t.weight:Rat)*((2^50:Nat):Rat)/(den:Rat))

def arcTerms (r : ArcPacket.Row) : List RTerm :=
  let first := RationalMode r.firstMode 1 r.firstPhase
  let second := if r.secondMode=0 then [] else RationalMode r.secondMode 1 r.secondPhase
  let err := 1+slot r.firstPhase 1+(if r.secondMode=0 then 0 else slot r.secondPhase 1)
  let extra : List RTerm := if r.observer then
    [(.observationReal,false,-(2^50:Rat)/(10000*2300)),(.observationImag,true,-(2^50:Rat)/(10000*2300))]
    else [(.initial,false,-(2021:Rat)*(2^50)/1000000000)]
  ([(Basis.main,false,1)]++first++second++[(Basis.identity,false,-66*err)]++extra).filter fun t => t.2.2≠0

def lastTerms : List RTerm :=
  let modes := Bands.rationalBands.zipIdx
  let core := modes.flatMap fun z => RationalMode (z.2+3) z.1.coeff (z.1.x,z.1.y)
  let err := 1+((modes.map fun z => slot (z.1.x,z.1.y) z.1.coeff).sum)
  [(Basis.main,false,1)]++core++[(Basis.identity,false,-66*err),(.head,false,-(7:Rat)*(2^50)/2000)]

def binding (i : Nat) : Bool :=
  if hi : i<504 then
    let r := originalRecipe ⟨i,hi⟩
    let matchTerms := fun (ts : List RTerm) => decide (readTerms r.terms r.den=ts)
    if i=503 then decide (r.cut=1) && matchTerms lastTerms else
      match ArcPacket.sourceRow i with
      | none => false
      | some row => decide (r.cut=0) && matchTerms (arcTerms row)
  else false

end BidiscBohr.Certificate.FrozenPhase
