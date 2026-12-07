import Init.Data.Rat

namespace BidiscBohr.Certificate.Bands
structure Band where
  lo : Rat
  hi : Rat
  neg : Bool
  coeff : Rat
  x : Rat
  y : Rat
def rationalBands : List Band := [
  ⟨3/10,42/100,false,639303529/1000000000,884/1765,585/1412⟩,
  ⟨44/100,512/1000,true,80840917/125000000,48339/117940,-2975/5897⟩,
  ⟨3/10,42/100,false,639303529/1000000000,884/1765,585/1412⟩,
  ⟨695/1000,955/1000,false,78207651/125000000,6643/53780,1716/2689⟩,
  ⟨24/100,365/1000,true,159412323/250000000,1889667/3492820,-62920/174641⟩,
  ⟨24/100,365/1000,true,159412323/250000000,1889667/3492820,-62920/174641⟩,
  ⟨695/1000,955/1000,false,78207651/125000000,6643/53780,1716/2689⟩]
def bandCheck (b : Band) : Bool :=
  let η := (13/20 : Rat)
  let c := (b.lo+b.hi)/2
  let sq := fun t => (1-η)^2 + (4*η/(1+c^2))*((t-c)^2/(1+t^2))
  decide (0≤b.lo ∧ b.lo≤c ∧ c≤b.hi ∧ b.coeff≤1 ∧
    η*((1-c*c)/(1+c*c))=b.x ∧
    (if b.neg then -1 else 1)*η*(2*c/(1+c*c))=b.y ∧
    sq b.lo ≤ (1-b.coeff)^2 ∧ sq b.hi ≤ (1-b.coeff)^2)
theorem all_seven_bounds : rationalBands.all bandCheck = true := by decide +kernel
#print axioms all_seven_bounds
end BidiscBohr.Certificate.Bands
