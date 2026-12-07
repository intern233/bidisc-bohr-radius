import AnchorTypes
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Int.Basic
namespace BidiscBohr.Anchor

def cell (rows : Array (Array Cell)) (j k : ℕ) : Cell :=
  ((rows[j+k]?).getD #[])[j]?.getD default

def testCell (p : Params) (rows : Array (Array Cell)) (j k : ℕ) : Bool := Id.run do
  let v := if j=0 then default else cell rows (j-1) k
  let w := if k=0 then default else cell rows j (k-1)
  let z := if j=0 ∨ k=0 then default else cell rows (j-1) (k-1)
  let u := cell rows j k
  let qx := p.a*(v.x+w.x)-p.e*z.x + (if j+k=1 then p.scale*p.a else 0) -
    (if j=1 ∧ k=1 then 2*p.e*p.scale else 0)
  let qy := p.a*(v.y+w.y)-p.e*z.y + (if j+k=1 then p.scale*p.b else 0)
  return decide (|p.d*u.x-qx| ≤ p.d ∧ |p.d*u.y-qy| ≤ p.d ∧
    (u.m:ℤ)^2 ≤ u.x^2+u.y^2 ∧ u.x^2+u.y^2 < ((u.m:ℤ)+1)^2)

def rowOK (p : Params) (rows : Array (Array Cell)) (n : ℕ) : Bool :=
  (List.range (n+1)).all fun j => testCell p rows j (n-j)

def rowSum (rows : Array (Array Cell)) (n : ℕ) : ℕ :=
  ((List.range (n+1)).map fun j => (cell rows j (n-j)).m).sum

theorem testCell_of_rowOK (p : Params) (rows : Array (Array Cell)) (j k : ℕ)
    (h : rowOK p rows (j+k) = true) : testCell p rows j k = true := by
  rw [rowOK,List.all_eq_true] at h
  simpa using h j (List.mem_range.mpr (by omega))
end BidiscBohr.Anchor
