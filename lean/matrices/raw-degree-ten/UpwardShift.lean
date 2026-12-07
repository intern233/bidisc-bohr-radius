import DegreeTen

open Matrix Finset
open scoped BigOperators ComplexConjugate
namespace Bidisc.CoeffGram
noncomputable section

/-- Truncation in the degree-ten upper (dual) shift. -/
def successorIndex (b : Bool) (i : Fin 66) : Option (Fin 66) :=
  let u := monomial i
  if u.1+u.2 < 10 then some (index (if b then (u.1+1,u.2) else (u.1,u.2+1))) else none

/-- A finite check certifies the agreement of both sparse definitions of J. -/
theorem successor_predecessor : ∀ b : Bool, ∀ i j : Fin 66,
    (active b (monomial i) ∧ j=index (predecessor b (monomial i))) ↔
      successorIndex b j = some i := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in decide +kernel

theorem J_successor (b : Bool) (i j : Fin 66) : J b i j =
    (if successorIndex b j = some i then 1 else 0) := by
  by_cases hs : successorIndex b j = some i
  · obtain ⟨h,hj⟩ := (successor_predecessor b i j).mpr hs
    rw [if_pos hs]
    simp [J,h,hj]
  · have hl := mt (successor_predecessor b i j).mp hs
    by_cases h : active b (monomial i)
    · have hj : j≠index (predecessor b (monomial i)) := fun he => hl ⟨h,he⟩
      simp [J,h,hj,hs]
    · simp [J,h,hs]

/-- Entrywise rule for each numerator in the original dual certificates. -/
theorem shiftDual_successor (b : Bool) (Z : Matrix (Fin 66) (Fin 66) ℂ) (i j : Fin 66) :
    shiftDual (J b) Z i j = (match successorIndex b i, successorIndex b j with
      | some u,some v => Z u v | _,_ => 0)-Z i j := by
  simp only [shiftDual,Matrix.sub_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,J_successor]
  cases hu : successorIndex b i with
  | none =>
    cases hv : successorIndex b j <;> simp [hu,hv]
  | some u =>
    cases hv : successorIndex b j with
    | none => simp [hu,hv]
    | some v => simp [hu,hv,ite_mul,mul_ite]

end
end Bidisc.CoeffGram
