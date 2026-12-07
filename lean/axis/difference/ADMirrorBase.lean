import ADValidity
namespace Bohr135.Axis.Raw.Difference

def negate (a : Z) : Z := (a.1.neg,a.2.neg)
def reflect (c : Nat) (a : Z) := if c=2 then negate a else a

def mirrors (w : Witness) (d : Nat) : Bool := band d fun j k =>
  eqZ (getZ w.phases j k) (getZ w.phases k j) &&
  (List.range 2).all (fun t =>
    let c := t+2
    eqZ (getZ (w.polys c) j k) (reflect c (getZ (w.polys (3-c)) k j)) &&
      (d==10 || eqZ (getZ (w.moments c) j k) (reflect c (getZ (w.moments (3-c)) k j))))

end Bohr135.Axis.Raw.Difference
