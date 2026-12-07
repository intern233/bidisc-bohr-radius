import SCAngleGerm
open Matrix WithLp Optim.BohrRadius Bidisc.CoeffGram
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace BidiscBohr.SC
open SupportLayers
noncomputable section

private def angleAdj (θ : ℝ) (p : ℂ × ℂ) : Mat :=
  !![1-p.2*angleCos θ,-p.1*angleSin θ;p.2*angleSin θ,1-p.1*angleCos θ]

theorem angle_resolvent (θ : ℝ) (p : ℂ × ℂ) : Ring.inverse (1-coordinates p*(angleU θ))=(angleDen θ p)⁻¹ • angleAdj θ p := by
  have hA : 1-coordinates p*(angleU θ) = !![1-p.1*angleCos θ,p.1*angleSin θ;-p.2*angleSin θ,1-p.2*angleCos θ] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [angleU,coordinates,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  rw [← Matrix.nonsing_inv_eq_ringInverse,Matrix.inv_def,hA,Matrix.det_fin_two_of,
    Matrix.adjugate_fin_two_of,Ring.inverse_eq_inv]
  have hd : (1-p.1*angleCos θ)*(1-p.2*angleCos θ)-p.1*angleSin θ*(-p.2*angleSin θ) = angleDen θ p := by
    change _ = 1+(-angleCos θ)*p.1+(-angleCos θ)*p.2+1*p.1*p.2
    linear_combination (p.1*p.2)*(angle_trig_sq θ)
  rw [hd]
  simp [angleAdj]

private def angleXPoly (θ : ℝ) (i : Fin 2) (p : ℂ × ℂ) : ℂ :=
 if i=0 then -p.1+(angleCos θ-angleSin θ*Complex.I)*p.1*p.2
 else -Complex.I*p.2+(angleSin θ+angleCos θ*Complex.I)*p.1*p.2
private def angleYPoly (θ : ℝ) (j : Fin 2) (p : ℂ × ℂ) : ℂ :=
 if j=0 then -angleCos θ-angleSin θ*Complex.I+p.2 else -angleSin θ+angleCos θ*Complex.I-Complex.I*p.1

private theorem angle_left_formula (θ : ℝ) (p : ℂ × ℂ) (i : Fin 2) :
    (star (ofLp referenceState) ᵥ* ((Ring.inverse (1-coordinates p*(angleU θ)))*coordinates p)) i =
    (refScale:ℂ)*(angleDen θ p)⁻¹*angleXPoly θ i p := by
  rw [angle_resolvent θ]
  fin_cases i <;> simp [referenceState,Matrix.vecMul,Matrix.mul_apply,dotProduct,angleAdj,coordinates,
    angleXPoly,Fin.sum_univ_two,Complex.star_def] <;> ring

private theorem angle_right_formula (θ : ℝ) (p : ℂ × ℂ) (j : Fin 2) :
    (((angleU θ)*(Ring.inverse (1-coordinates p*(angleU θ)))) *ᵥ ofLp referenceState) j =
      (refScale:ℂ)*(angleDen θ p)⁻¹*angleYPoly θ j p := by
  rw [angle_resolvent θ]
  fin_cases j <;> simp [referenceState,Matrix.mulVec,Matrix.mul_apply,dotProduct,angleAdj,angleU,
    angleYPoly,Fin.sum_univ_two]
  · linear_combination ((refScale:ℂ)*(angleDen θ p)⁻¹*p.2)*(angle_trig_sq θ)
  · linear_combination (-((refScale:ℂ)*(angleDen θ p)⁻¹*Complex.I*p.1))*(angle_trig_sq θ)

private theorem angle_sparse_eval (θ : ℝ) (p : ℂ × ℂ) (i j : Fin 2) :
    angleFunction θ i j p = (1/2:ℂ)*angleXPoly θ i p*angleYPoly θ j p*((angleDen θ p)⁻¹*(angleDen θ p)⁻¹) := by
  have cx : (⟨Real.cos θ,-Real.sin θ⟩:ℂ) = angleCos θ-angleSin θ*Complex.I := by
    apply Complex.ext <;> simp [angleCos,angleSin,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]
  have sx : (⟨Real.sin θ,Real.cos θ⟩:ℂ) = angleSin θ+angleCos θ*Complex.I := by
    apply Complex.ext <;> simp [angleCos,angleSin,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]
  have cy : (⟨-Real.cos θ,-Real.sin θ⟩:ℂ) = -angleCos θ-angleSin θ*Complex.I := by
    apply Complex.ext <;> simp [angleCos,angleSin,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]
  have sy : (⟨-Real.sin θ,Real.cos θ⟩:ℂ) = -angleSin θ+angleCos θ*Complex.I := by
    apply Complex.ext <;> simp [angleCos,angleSin,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]
  fin_cases i <;> fin_cases j <;>
    simp [angleFunction,xPositions,yPositions,angleX,angleY,angleXPoly,angleYPoly,cx,sx,cy,sy,flatMap_sum] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem angle_outer_identity (θ : ℝ) (p : ℂ × ℂ) (i j : Fin 2) :
    outerProduct (angleU θ) referenceState p i j = angleFunction θ i j p := by
  change (star (ofLp referenceState) ᵥ* ((Ring.inverse _)*coordinates p)) i *
    (((angleU θ)*(Ring.inverse _))*ᵥofLp referenceState) j = _
  rw [angle_left_formula θ,angle_right_formula θ,angle_sparse_eval θ]
  have hs : (refScale:ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow,refScale_sq]; norm_num
  linear_combination ((angleDen θ p)⁻¹*angleXPoly θ i p*(angleDen θ p)⁻¹*angleYPoly θ j p)*hs

theorem angle_outer_coefficients (θ : ℝ) :
    HasOuterCoefficients (angleU θ) referenceState (fun a b i j => angleProduct θ a b i j) := by
  intro i j
  simpa only [angle_outer_identity θ] using angle_sparse_germ θ i j

#print axioms angle_outer_coefficients
end
end BidiscBohr.SC
