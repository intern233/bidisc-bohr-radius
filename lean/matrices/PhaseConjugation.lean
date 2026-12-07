import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic

open scoped BigOperators ComplexConjugate ComplexOrder
namespace BidiscBohr.Certificate

noncomputable def entryConjugate {α β : Type*} (A : Matrix α β ℂ) : Matrix α β ℂ :=
  fun i j => conj (A i j)

theorem posSemidef_entryConjugate {α : Type*} {A : Matrix α α ℂ}
    (hA : A.PosSemidef) : (entryConjugate A).PosSemidef := by
  have he : entryConjugate A = A.transpose := by
    ext i j
    exact hA.isHermitian.apply j i
  rw [he]
  exact hA.transpose

noncomputable def realPhasePencil {α κ : Type*} [Fintype κ]
    (D : Matrix α α ℂ) (U : κ → Matrix α α ℂ) (u : κ → ℂ) : Matrix α α ℂ :=
  fun i j => D i j + ∑ k, (u k*U k i j + conj (u k)*U k j i)

/-- An anchor arc and its reflected arc have the same positive test,
provided the underlying coefficient arrays are real. Any complex observation
matrix is reflected at the same time. No replacement of the analytic
function or of its actual feature vectors is required. -/
theorem phase_reflection {α κ : Type*} [Fintype κ]
    (D V : Matrix α α ℂ) (U : κ → Matrix α α ℂ) (u : κ → ℂ)
    (hD : ∀ i j, conj (D i j)=D i j) (hU : ∀ k i j, conj (U k i j)=U k i j)
    (h : (realPhasePencil D U u - V).PosSemidef) :
    (realPhasePencil D U (fun k => conj (u k)) - entryConjugate V).PosSemidef := by
  apply (show entryConjugate (realPhasePencil D U u-V) =
      realPhasePencil D U (fun k => conj (u k)) - entryConjugate V by
    ext i j
    simp only [entryConjugate,Matrix.sub_apply,realPhasePencil,map_sub,map_add,map_sum,map_mul,
      Complex.conj_conj,hD,hU]) ▸ posSemidef_entryConjugate h

#print axioms phase_reflection
end BidiscBohr.Certificate
