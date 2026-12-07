import SchurInverseControl
import PhasePencil
open Matrix BidiscBohr.Certificate
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace BidiscBohr.SchurCert

private theorem posSemidef_inv {A : M} (hA : A.PosSemidef) (hi : IsUnit A.det) :
    A⁻¹.PosSemidef := by
  have hh : A⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hA.isHermitian.eq]
  have he : A⁻¹ᴴ * A * A⁻¹ = A⁻¹ := by
    rw [hh.eq, Matrix.nonsing_inv_mul A hi, Matrix.one_mul]
  exact he ▸ hA.conjTranspose_mul_mul_same A⁻¹

theorem schur_phase_posSemidef (P Q U : M) (z : ℂ) (hz : star z * z = 1)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hiP : IsUnit P.det) (hiQ : IsUnit Q.det) :
    (trueBase P Q U + phasePencil U z).PosSemidef := by
  have hz' : z * star z = 1 := by rw [mul_comm, hz]
  have hPi : P⁻¹.PosSemidef := posSemidef_inv hP hiP
  have hQi : Q⁻¹.PosSemidef := posSemidef_inv hQ hiQ
  have hA : ((P + z • U)ᴴ * P⁻¹ * (P + z • U)).PosSemidef := hPi.conjTranspose_mul_mul_same _
  have hB : ((Q + star z • Uᴴ)ᴴ * Q⁻¹ * (Q + star z • Uᴴ)).PosSemidef := hQi.conjTranspose_mul_mul_same _
  have eA : (P + z • U)ᴴ * P⁻¹ * (P + z • U) =
      P + z • U + star z • Uᴴ + (Uᴴ * P⁻¹) * U := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hP.isHermitian.eq,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_smul, hz, hz', one_smul]
    rw [Matrix.mul_nonsing_inv P hiP, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_assoc Uᴴ P⁻¹ P, Matrix.nonsing_inv_mul P hiP, Matrix.mul_one]
    abel
  have eB : (Q + star z • Uᴴ)ᴴ * Q⁻¹ * (Q + star z • Uᴴ) =
      Q + star z • Uᴴ + z • U + (U * Q⁻¹) * Uᴴ := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
      star_star, hQ.isHermitian.eq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_smul, hz, hz', one_smul]
    rw [Matrix.mul_nonsing_inv Q hiQ, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_assoc U Q⁻¹ Q, Matrix.nonsing_inv_mul Q hiQ, Matrix.mul_one]
    abel
  have hsum : ((1 / 2 : ℝ) • ((P + z • U)ᴴ * P⁻¹ * (P + z • U) +
      (Q + star z • Uᴴ)ᴴ * Q⁻¹ * (Q + star z • Uᴴ))).PosSemidef :=
    (hA.add hB).smul (by norm_num)
  convert hsum using 1
  rw [eA, eB]
  unfold trueBase phasePencil
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

#print axioms schur_phase_posSemidef
end BidiscBohr.SchurCert
