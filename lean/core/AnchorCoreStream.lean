import AnchorTypes
namespace BidiscBohr.Anchor

def kernelPass (p : Params) (n j : Nat) (u v w z : Cell) : Bool :=
  let qx := p.a*(v.x+w.x)-p.e*z.x + (if n=1 then p.scale*p.a else 0) -
    (if j=1 ∧ n-j=1 then 2*p.e*p.scale else 0)
  let qy := p.a*(v.y+w.y)-p.e*z.y + (if n=1 then p.scale*p.b else 0)
  let rx := p.d*u.x-qx
  let ry := p.d*u.y-qy
  decide ((-p.d≤rx ∧ rx≤p.d) ∧ (-p.d≤ry ∧ ry≤p.d) ∧
    (u.m:Int)^2 ≤ u.x^2+u.y^2 ∧ u.x^2+u.y^2 < ((u.m:Int)+1)^2)

def kernelRun (p : Params) (n : Nat) : Nat → List Cell → List Cell → List Cell → List Cell → Bool
  | _, [], _, _, _ => true
  | j, u::us, vs, ws, zs =>
    kernelPass p n j u (vs.headD default) (ws.headD default) (zs.headD default) &&
      kernelRun p n (j+1) us vs.tail ws.tail zs.tail

def kernelStream (p : Params) (n : Nat) (cur prv bak : Array Cell) : Bool :=
  kernelRun p n 0 cur.toList (default::prv.toList) prv.toList (default::bak.toList)

def kernelSum (a : Array Cell) : Nat := (a.toList.map Cell.m).sum
end BidiscBohr.Anchor
