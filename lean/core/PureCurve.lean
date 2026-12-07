import Init
namespace BidiscBohr.PureCurve
abbrev P := List Int
def plus : P → P → P
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b)::plus p q

def sc (a : Int) (p : P) : P := p.map (a*·)
def neg (p : P) := sc (-1) p
def minus (p q : P) := plus p (neg q)

def times : P → P → P
  | [],_ => []
  | a::p,q => plus (sc a q) (0::times p q)

def derivP : P → P
  | [] => []
  | _::p => plus p (0::derivP p)

def shift (a b q : Int) : P → Int × P
  | [] => (1,[])
  | c::p =>
    let (d,s) := shift a b q p
    (q*d,plus [c*q*d] (plus (sc a s) (0::sc b s)))

def limits : P → Int × Int
  | [] => (0,0)
  | a::p =>
    let (l,h) := limits p
    (a + min 0 l, a + max 0 h)

def box (a b q : Int) (p : P) : Int × Int × Int :=
  let (d,s) := shift a b q p
  let (l,h) := limits s
  (l,h,d)

structure Tables where
  invRows : Array P
  normRows : Array P
  numRows : Array P
  upperRows : Array (Array Int)

def idx (n j : Nat) := n*(n+1)/2+j
def readP (a : Array P) (j k : Nat) : P := a[idx (j+k) j]?.getD []
def recurrence (a : Tables) (j k : Nat) : P :=
  match j,k with
  | 0,k => List.replicate k 0 ++ [1]
  | j+1,0 => List.replicate (j+1) 0 ++ [1]
  | j+1,k+1 => minus (0::plus (readP a.invRows j (k+1)) (readP a.invRows (j+1) k))
      (readP a.invRows j k)

def fromInv (a : Tables) (j k : Nat) : P :=
  let l := plus (if j=0 then [] else readP a.invRows (j-1) k)
    (if k=0 then [] else readP a.invRows (k-1) j)
  let u := minus (0::l) (sc 2 (if j=0 ∨ k=0 then [] else readP a.invRows (j-1) (k-1)))
  plus (times u u) (times [1,0,-1] (times l l))

def fromF (f : P) : P :=
  let d := derivP f
  let a := minus (times [1,0,-1] (derivP d)) (0::d)
  minus (sc 2 (times f a)) (times [1,0,-1] (times d d))

def rowOK (a : Tables) (n j : Nat) : Prop :=
  let k := n-j
  readP a.invRows j k = recurrence a j k ∧
  readP a.normRows j k = fromInv a j k ∧
  readP a.numRows j k = fromF (readP a.normRows j k)
instance (a : Tables) (n j : Nat) : Decidable (rowOK a n j) := by unfold rowOK; infer_instance

def low (c : Nat) : Int := 710+8*c

def signed (a : Tables) (c n j : Nat) : Int := (a.upperRows[c]?.getD #[])[idx n j]?.getD 0
def cap (f v : Int × Int × Int) (u : Int) : Prop :=
  (0 ≤ u ∧ (v.2.1 ≤ 0 ∨ (0 ≤ f.1 ∧
      v.2.1^2 * f.2.2^3 * (1000000:Int)^2 ≤ 16*u^2*f.1^3*v.2.2^2))) ∨
  (u < 0 ∧ v.2.1 ≤ 0 ∧ 0 ≤ f.2.1 ∧
      16*u^2*f.2.1^3*v.2.2^2 ≤ v.2.1^2 * f.2.2^3 * (1000000:Int)^2)
instance (f v : Int × Int × Int) (u : Int) : Decidable (cap f v u) := by unfold cap; infer_instance
def entry (a : Tables) (c n j : Nat) : Prop :=
  cap (box (low c) 8 1000 (readP a.normRows j (n-j))) (box (low c) 8 1000 (readP a.numRows j (n-j))) (signed a c n j)
instance (a : Tables) (c n j : Nat) : Decidable (entry a c n j) := by unfold entry; infer_instance
end BidiscBohr.PureCurve
