import Mathlib.Analysis.Matrix.Order
noncomputable section
namespace Bidisc.CoeffGram
abbrev Multi := ℕ × ℕ

/-- The paper's downward shift of both Gram indices; the two axes have zero predecessor. -/
def lowerShift (first : Bool) (G : Matrix Multi Multi ℂ) (r c : Multi) : ℂ :=
  if first then
    if 0 < r.1 ∧ 0 < c.1 then G (r.1-1,r.2) (c.1-1,c.2) else 0
  else
    if 0 < r.2 ∧ 0 < c.2 then G (r.1,r.2-1) (c.1,c.2-1) else 0

/-- The coefficient matrix of H in the first variable plus conjugate H in the second. -/
def boundary (a : ℕ → ℕ → ℂ) (r c : Multi) : ℂ :=
  (if c=(0,0) then a r.1 r.2 else 0) + (if r=(0,0) then star (a c.1 c.2) else 0)
end Bidisc.CoeffGram
