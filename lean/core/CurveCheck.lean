import IntegerPolynomial
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace BidiscBohr.IntPoly
def qLower (B : ℤ × ℤ × ℤ) : ℚ := B.1 / (B.2.2 : ℚ)
def qUpper (B : ℤ × ℤ × ℤ) : ℚ := B.2.1 / (B.2.2 : ℚ)

def capOK (f v : ℤ × ℤ × ℤ) (u : ℚ) : Prop :=
  (0 ≤ u ∧ (qUpper v ≤ 0 ∨ (0 ≤ qLower f ∧ (qUpper v)^2 ≤ 16*u^2*(qLower f)^3))) ∨
  (u < 0 ∧ qUpper v ≤ 0 ∧ 0 ≤ qUpper f ∧ 16*u^2*(qUpper f)^3 ≤ (qUpper v)^2)
instance (f v : ℤ × ℤ × ℤ) (u : ℚ) : Decidable (capOK f v u) := by unfold capOK; infer_instance


structure Tables where
  invRows : Array P
  normRows : Array P
  numRows : Array P
  upperRows : Array (Array ℤ)

def idx (n j : ℕ) := n*(n+1)/2+j
def readP (a : Array P) (j k : ℕ) : P := a[idx (j+k) j]?.getD []
def readU (a : Tables) (c n j : ℕ) : ℚ :=
  (a.upperRows[c]?.getD #[])[idx n j]?.getD 0 / (1000000:ℚ)

def recurrence (a : Tables) (j k : ℕ) : P :=
  match j,k with
  | 0,k => List.replicate k 0 ++ [1]
  | j+1,0 => List.replicate (j+1) 0 ++ [1]
  | j+1,k+1 => minus (0::plus (readP a.invRows j (k+1)) (readP a.invRows (j+1) k))
      (readP a.invRows j k)

def fromInv (a : Tables) (j k : ℕ) : P :=
  let l := plus (if j=0 then [] else readP a.invRows (j-1) k)
    (if k=0 then [] else readP a.invRows (k-1) j)
  let u := minus (0::l) (sc 2 (if j=0 ∨ k=0 then [] else readP a.invRows (j-1) (k-1)))
  plus (times u u) (times [1,0,-1] (times l l))

def fromF (f : P) : P :=
  let d := derivP f
  let a := minus (times [1,0,-1] (derivP d)) (0::d)
  minus (sc 2 (times f a)) (times [1,0,-1] (times d d))

def rowOK (a : Tables) (n j : ℕ) : Prop :=
  let k := n-j
  readP a.invRows j k = recurrence a j k ∧
  readP a.normRows j k = fromInv a j k ∧
  readP a.numRows j k = fromF (readP a.normRows j k)
instance (a : Tables) (n j : ℕ) : Decidable (rowOK a n j) := by unfold rowOK; infer_instance

def low (c : ℕ) : ℤ := 710+8*c
def entryOK (a : Tables) (c n j : ℕ) : Prop :=
  capOK (box (low c) 8 1000 (readP a.normRows j (n-j)))
    (box (low c) 8 1000 (readP a.numRows j (n-j))) (readU a c n j)
instance (a : Tables) (c n j : ℕ) : Decidable (entryOK a c n j) := by unfold entryOK; infer_instance

def radialWeight (n : ℕ) (v : ℚ) : ℚ :=
  if v < 0 then (30282/100000:ℚ)^n*v else (30283/100000:ℚ)^n*v

def cellSum (a : Tables) (c : ℕ) : ℚ :=
  ∑ n ∈ Finset.range 19, if n=0 then 0 else ∑ j ∈ Finset.range (n+1), radialWeight n (readU a c n j)

end BidiscBohr.IntPoly
