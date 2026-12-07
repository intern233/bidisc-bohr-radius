import SCOuterFrame
import SCOuterGerm
open Matrix WithLp Optim.BohrRadius Bidisc.CoeffGram
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace BidiscBohr.SC
open SupportLayers
noncomputable section

private def adj (p : ℂ × ℂ) : Mat :=
  !![1-p.2*refCos,-p.1*refSin;p.2*refSin,1-p.1*refCos]

theorem reference_resolvent (p : ℂ × ℂ) : Ring.inverse (1-coordinates p*referenceU)=(refDen p)⁻¹ • adj p := by
  have hA : 1-coordinates p*referenceU = !![1-p.1*refCos,p.1*refSin;-p.2*refSin,1-p.2*refCos] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [referenceU,coordinates,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  rw [← Matrix.nonsing_inv_eq_ringInverse,Matrix.inv_def,hA,Matrix.det_fin_two_of,
    Matrix.adjugate_fin_two_of,Ring.inverse_eq_inv]
  have hd : (1-p.1*refCos)*(1-p.2*refCos)-p.1*refSin*(-p.2*refSin) = refDen p := by
    change _ = 1+(-refCos)*p.1+(-refCos)*p.2+1*p.1*p.2
    linear_combination (p.1*p.2)*refTrig_sq
  rw [hd]
  simp [adj]

private def xPoly (i : Fin 2) (p : ℂ × ℂ) : ℂ :=
 if i=0 then -p.1+(refCos-refSin*Complex.I)*p.1*p.2
 else -Complex.I*p.2+(refSin+refCos*Complex.I)*p.1*p.2
private def yPoly (j : Fin 2) (p : ℂ × ℂ) : ℂ :=
 if j=0 then -refCos-refSin*Complex.I+p.2 else -refSin+refCos*Complex.I-Complex.I*p.1

private theorem left_formula (p : ℂ × ℂ) (i : Fin 2) :
    (star (ofLp referenceState) ᵥ* ((Ring.inverse (1-coordinates p*referenceU))*coordinates p)) i =
    (refScale:ℂ)*(refDen p)⁻¹*xPoly i p := by
  rw [reference_resolvent]
  fin_cases i <;> simp [referenceState,Matrix.vecMul,Matrix.mul_apply,dotProduct,adj,coordinates,
    xPoly,Fin.sum_univ_two,Complex.star_def] <;> ring

private theorem right_formula (p : ℂ × ℂ) (j : Fin 2) :
    ((referenceU*(Ring.inverse (1-coordinates p*referenceU))) *ᵥ ofLp referenceState) j =
      (refScale:ℂ)*(refDen p)⁻¹*yPoly j p := by
  rw [reference_resolvent]
  fin_cases j <;> simp [referenceState,Matrix.mulVec,Matrix.mul_apply,dotProduct,adj,referenceU,
    yPoly,Fin.sum_univ_two]
  · linear_combination ((refScale:ℂ)*(refDen p)⁻¹*p.2)*refTrig_sq
  · linear_combination (-((refScale:ℂ)*(refDen p)⁻¹*Complex.I*p.1))*refTrig_sq

private theorem sparse_eval (p : ℂ × ℂ) (i j : Fin 2) :
    referenceFunction i j p = (1/2:ℂ)*xPoly i p*yPoly j p*((refDen p)⁻¹*(refDen p)⁻¹) := by
  have cx : (⟨Real.cos referenceAngle,-Real.sin referenceAngle⟩:ℂ) = refCos-refSin*Complex.I := by
    apply Complex.ext <;> simp [refCos,refSin,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]
  have sx : (⟨Real.sin referenceAngle,Real.cos referenceAngle⟩:ℂ) = refSin+refCos*Complex.I := by
    apply Complex.ext <;> simp [refCos,refSin,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]
  have cy : (⟨-Real.cos referenceAngle,-Real.sin referenceAngle⟩:ℂ) = -refCos-refSin*Complex.I := by
    apply Complex.ext <;> simp [refCos,refSin,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]
  have sy : (⟨-Real.sin referenceAngle,Real.cos referenceAngle⟩:ℂ) = -refSin+refCos*Complex.I := by
    apply Complex.ext <;> simp [refCos,refSin,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]
  fin_cases i <;> fin_cases j <;>
    simp [referenceFunction,xPositions,yPositions,xSparse,ySparse,xPoly,yPoly,cx,sx,cy,sy,flatMap_sum] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem outer_reference_identity (p : ℂ × ℂ) (i j : Fin 2) :
    outerProduct referenceU referenceState p i j = referenceFunction i j p := by
  change (star (ofLp referenceState) ᵥ* ((Ring.inverse _)*coordinates p)) i *
    ((referenceU*(Ring.inverse _))*ᵥofLp referenceState) j = _
  rw [left_formula,right_formula,sparse_eval]
  have hs : (refScale:ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow,refScale_sq]; norm_num
  linear_combination ((refDen p)⁻¹*xPoly i p*(refDen p)⁻¹*yPoly j p)*hs

theorem canonical_outer_coefficients :
    HasOuterCoefficients referenceU referenceState (fun a b i j => referenceProduct a b i j) := by
  intro i j
  simpa only [outer_reference_identity] using sparse_product_germ i j

#print axioms canonical_outer_coefficients
end
end BidiscBohr.SC
