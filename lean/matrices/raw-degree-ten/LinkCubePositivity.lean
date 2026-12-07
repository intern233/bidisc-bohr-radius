import RawCubeLink
import KernelMatrixSound

open scoped ComplexOrder MatrixOrder
open Matrix
namespace BidiscBohr.Certificate.Frozen
open KernelMatrix

/-- A row certificate over Fin 132 and the checked dyadic entrywise
identification transfer positive definiteness to the actual raw coefficient
block indexed by the disjoint union of two degree-ten triangles. -/
theorem transfer_to_original_cube (b : Bool) (k : Fin 63) (f : Nat → Nat → Int) (den : Nat)
    (ht : ∀ i j, i<132 → j<132 → f i j = cubeNumer b k i j)
    (hd : den=cubeDen k)
    (hpos : ((den:ℝ)⁻¹ • complexify (restrict 132 f)).PosDef) :
    (originalCube b k).PosDef := by
  let e : Fin 66 ⊕ Fin 66 ≃ Fin 132 := finSumFinEquiv
  have hslot (i : Fin 66 ⊕ Fin 66) : (e i).val = pairSlot i := by
    rcases i with i|i
    · rfl
    · rfl
  rw [originalCube_scaled]
  convert hpos.submatrix e.injective using 1
  ext i j
  change (cubeNumer b k (pairSlot i) (pairSlot j):ℂ)/(cubeDen k:ℂ) =
    (den:ℝ)⁻¹ • ((f (e i) (e j):ℤ):ℂ)
  rw [ht (e i) (e j) (e i).isLt (e j).isLt,hslot,hslot,hd]
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,mul_comm]

end BidiscBohr.Certificate.Frozen
