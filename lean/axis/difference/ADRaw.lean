import AxisRawReference
namespace Bohr135.Axis.Raw.Difference
abbrev Z := I × I
abbrev Idx := Nat × Nat
def zero : Z := (constZero,constZero)
def plus (a b : Z) : Z := (a.1.plus b.1,a.2.plus b.2)
def times (a b : Z) : Z := ((a.1.times b.1).minus (a.2.times b.2),(a.1.times b.2).plus (a.2.times b.1))
def smul (a : I) (z : Z) : Z := (z.1.times a,z.2.times a)
def rootUp (u : Int) : Int := let t := (u.toNat.sqrt:Int); if t^2<u then t+1 else t
def root (v : I) : I := ⟨((I.S*v.lo).toNat.sqrt:Int),rootUp (I.S*v.hi)⟩
def mag (z : Z) : I := root (z.1.sqr.plus z.2.sqr)
def qs (n : Nat) := ((List.range (n+1)).flatMap fun d => (List.range (d+1)).map fun j => (j,d-j))
def rectangle (j k : Nat) := ((List.range (j+1)).flatMap fun a => (List.range (k+1)).map fun b => (a,b))
def sumZ {α : Type} (l : List α) (f : α → Z) := (l.map f).foldr plus zero
def sumI {α : Type} (l : List α) (f : α → I) := (l.map f).foldr I.plus constZero
def idx (j k : Nat) := (j+k)*(j+k+1)/2+j
def value {α : Type} (l : Array α) (d : α) (j k : Nat) := l[idx j k]?.getD d
def memo {α : Type} (n : Nat) (f : Nat → Nat → α) : Array α := ((qs n).map (fun t => f t.1 t.2)).toArray
def radius : I := ⟨374878573426575639056189843,374879563778607067360409763⟩
def rp : Nat → I | 0=>constOne | n+1=>(rp n).times radius
def hparts (r : Row) (G : Grid) (j k : Nat) : Z :=
 let T := lookup G false
 let v := ((left T j k).plus (down T j k)).halve
 (((cos r).times v).minus (cross T j k),(sin r).times v)
def phase (r : Row) (G : Grid) (j k : Nat) : Z :=
 let z := hparts r G j k
 let b := mag z
 let v := if b.lo=0 then (whole,whole) else
   ((z.1.times b.inv).intersection whole,(z.2.neg.times b.inv).intersection whole)
 smul (rp (j+k)) v
def f2 (G : Grid) (j k : Nat) : I :=
 let f := lookup G false
 sumI (rectangle j k) fun t => (f t.1 t.2).times (f (j-t.1) (k-t.2))
def X (c s : I) : Nat → List (Idx × Z)
 | 0 => [((1,0),(I.point (-1),constZero)),((1,1),(c,s.neg))]
 | _ => [((0,1),(constZero,I.point (-1))),((1,1),(s,c))]
def Y (c s : I) : Nat → List (Idx × Z)
 | 0 => [((0,0),(c.neg,s.neg)),((0,1),(constOne,constZero))]
 | _ => [((0,0),(s.neg,c)),((1,0),(constZero,I.point (-1)))]
def num (r : Row) (p q : Nat) : List (Idx × Z) :=
 ((X (cos r) (sin r) p).flatMap fun x => (Y (cos r) (sin r) q).map fun y =>
    ((x.1.1+y.1.1,x.1.2+y.1.2),smul (constOne.halve) (times x.2 y.2)))
def op (v : Array I) (poly : List (Idx × Z)) (j k : Nat) : Z :=
 sumZ poly fun t => if t.1.1≤j ∧ t.1.2≤k then smul (value v constZero (j-t.1.1) (k-t.1.2)) t.2 else zero
def nonconstant (n : Nat) := (qs n).drop 1
def coef (ops ph : Array Z) (j k : Nat) : Z :=
 sumZ (nonconstant (10-j-k)) fun a =>
   times (value ops zero a.1 a.2) (value ph zero (j+a.1) (k+a.2))
def coeffs (r : Row) (G : Grid) : Array (Array Z) :=
 let v := memo 10 (f2 G)
 let ph := memo 10 (phase r G)
 ((List.range 4).map (fun c =>
   let ops := memo 10 (op v (num r (c/2) (c%2)))
   memo 9 (coef ops ph))).toArray
def normDiff (A B : Array (Array Z)) (j k : Nat) : I :=
 let ss := sumI (List.range 4) fun c =>
   let a := value (A[c]?.getD #[]) zero j k
   let b := value (B[c]?.getD #[]) zero j k
   ((a.1.minus b.1).sqr).plus ((a.2.minus b.2).sqr)
 root ss
def total (A B : Array (Array Z)) : I :=
 sumI (qs 9) fun t => (normDiff A B t.1 t.2).times (I.point (if t.1+t.2=0 then 1 else 2))
def refRow : Row := ⟨440577221659963910643598255,440577221659963910643598256⟩
def bound (r : Row) (G : Grid) : Int := (total (coeffs r G) (coeffs refRow refGrid)).hi
end Bohr135.Axis.Raw.Difference
