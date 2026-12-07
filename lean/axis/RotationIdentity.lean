import RotationCoefficient
import RotationSymbol

noncomputable section
namespace Bohr135.Axis
open BidiscBohr Polynomial

theorem rotation_reciprocal (j k : ℕ) (hj : 0<j) (hk : 0<k) (θ : ℝ) :
    (rotationP j k θ).coeff k=(reciprocalCoeff (Real.cos θ) j k:ℂ) := by
  have sj : Real.sqrt (j:ℝ)≠0 := (Real.sqrt_pos.mpr (by exact_mod_cast hj)).ne'
  have sk : Real.sqrt (k:ℝ)≠0 := (Real.sqrt_pos.mpr (by exact_mod_cast hk)).ne'
  have hsc : rotationAlpha j k*rotationBeta j k=1 := by
    unfold rotationBeta rotationAlpha
    field_simp
  let a : ℂ := ((Real.sin θ*rotationAlpha j k:ℝ):ℂ)*Complex.I
  let b : ℂ := ((Real.sin θ*rotationBeta j k:ℝ):ℂ)*Complex.I
  have hab : a*b=(Real.cos θ:ℂ)^2-1 := by
    have hi : Complex.I^2= -1 := Complex.I_sq
    have hh : ((Real.sin θ:ℂ)^2)*(rotationAlpha j k:ℂ)*(rotationBeta j k:ℂ) =
        (Real.sin θ:ℂ)^2 := by
      rw [mul_assoc,← Complex.ofReal_mul,hsc,Complex.ofReal_one,mul_one]
    have ht : (Real.sin θ:ℂ)^2+(Real.cos θ:ℂ)^2=1 := by exact_mod_cast Real.sin_sq_add_cos_sq θ
    dsimp only [a,b]
    simp only [Complex.ofReal_mul]
    linear_combination ((Real.sin θ:ℂ)^2*(rotationAlpha j k:ℂ)*(rotationBeta j k:ℂ))*hi - hh - ht
  simpa [rotationP,rotationA,rotationB,a,b,map_mul] using reciprocal_from_affine (Real.cos θ) a b hab j k

#print axioms rotation_reciprocal
end Bohr135.Axis
