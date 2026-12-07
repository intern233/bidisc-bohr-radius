import ADRaw
namespace Bohr135.Axis.Raw.Difference
abbrev Packed := Nat → Nat
structure Witness where
  squares : Packed
  phases : Packed
  polys : Nat → Packed
  moments : Nat → Packed

def digit (n shift : Nat) : Int := ((n >>> (104*shift)) % 2^104 : Nat)- (2^103:Int)
def unI (n : Nat) (k : Nat) : I := ⟨digit n k,digit n (k+1)⟩
def unZ (n : Nat) : Z := (unI n 0,unI n 2)
def getI (v : Packed) (j k : Nat) : I := unI (v (idx j k)) 0
def getZ (v : Packed) (j k : Nat) : Z := unZ (v (idx j k))
def eqI (a b : I) := a.lo==b.lo && a.hi==b.hi
def eqZ (a b : Z) := eqI a.1 b.1 && eqI a.2 b.2
def wo (w : Witness) (r : Row) (c j k : Nat) : Z :=
 sumZ (num r (c/2) (c%2)) fun t => if t.1.1≤j ∧ t.1.2≤k then
 smul (getI w.squares (j-t.1.1) (k-t.1.2)) t.2 else zero
def wm (w : Witness) (c j k : Nat) : Z :=
 sumZ (nonconstant (10-j-k)) fun a =>
   times (getZ (w.polys c) a.1 a.2) (getZ w.phases (j+a.1) (k+a.2))
def wd (w ref : Witness) (j k : Nat) : I :=
 root (sumI (List.range 4) fun c =>
    let a := getZ (w.moments c) j k
    let b := getZ (ref.moments c) j k
    ((a.1.minus b.1).sqr).plus (a.2.minus b.2).sqr)
def wt (w ref : Witness) : Int :=
 (sumI (qs 9) fun t => (wd w ref t.1 t.2).times (I.point (if t.1+t.2=0 then 1 else 2))).hi

def band (n : Nat) (f : Nat → Nat → Bool) := (List.range (n+1)).all (fun j => f j (n-j))
def bandS (r : Row) (G : Grid) (w : Witness) (d : Nat) : Bool :=
 band d (fun j k => eqI (getI w.squares j k) (f2 G j k) &&
   (j+k==0 || eqZ (getZ w.phases j k) (phase r G j k)))
def bandP (r : Row) (w : Witness) (c d : Nat) : Bool :=
 band d (fun j k => eqZ (getZ (w.polys c) j k) (wo w r c j k))
def bandM (w : Witness) (c d : Nat) : Bool :=
 band d (fun j k => eqZ (getZ (w.moments c) j k) (wm w c j k))
end Bohr135.Axis.Raw.Difference
