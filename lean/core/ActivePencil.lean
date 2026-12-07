import PolarPencil
import ComplementPlane

noncomputable section
namespace Bohr135.Bootstrap
open Bidisc.Agler
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem eq_unitary {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [CompleteSpace A] (W : A ≃ₗᵢ[ℂ] A) :
    let B := W.toContinuousLinearEquiv.toContinuousLinearMap
    star B*B=1 ∧ B*star B=1 ∧ ‖B‖≤1 := by
  dsimp only
  change W.toContinuousLinearEquiv.toContinuousLinearMap.adjoint * _ = 1 ∧
    _ * W.toContinuousLinearEquiv.toContinuousLinearMap.adjoint = 1 ∧ _
  rw [W.adjoint_eq_symm]
  exact ⟨ContinuousLinearMap.ext (fun x => W.symm_apply_apply x),
    ContinuousLinearMap.ext (fun x => W.apply_symm_apply x),
    W.toContinuousLinearEquiv.toContinuousLinearMap.opNorm_le_bound zero_le_one fun x => by simp⟩

/-- Every block inequality in the Taylor layer comparison follows on the
original padded plane from the one genuine polar-compression error. -/
theorem active_pencil_blocks (W : SumSpace E F ≃ₗᵢ[ℂ] SumSpace E F)
    (J : Plane →ₗᵢ[ℂ] SumSpace E F)
    (hJ : ∀ z w : ℂ, ∀ x : Plane, pencil z w (J x)=J (pencil z w x))
    (U : Plane ≃ₗᵢ[ℂ] Plane) {t : ℝ} (ht : 0≤t)
    (hT : ‖compression W J-U.toContinuousLinearEquiv.toContinuousLinearMap‖≤t)
    (ζ : ℂ) (hζ : ‖ζ‖≤1) :
    let P := activeProj J
    let Q := 1-P
    let L := W.toContinuousLinearEquiv.toContinuousLinearMap*pencil ζ 1
    let V := corner J U.toContinuousLinearEquiv.toContinuousLinearMap*pencil ζ 1
    ‖L‖≤1 ∧ ‖V‖≤1 ∧ ‖Q*L*P‖≤Real.sqrt (2*t) ∧ ‖P*L*Q‖≤Real.sqrt (2*t) ∧ ‖P*L*P-V‖≤t := by
  have hP := complement_projection J
  obtain ⟨hp,hq,hsp,hsq,hs,hqp,hnP,hnQ⟩ := hP
  obtain ⟨hw,hw',hnw⟩ := eq_unitary W
  obtain ⟨hu,hu',hnu⟩ := eq_unitary U
  apply polar_pencil_bounds (activeProj J) (1-activeProj J)
    W.toContinuousLinearEquiv.toContinuousLinearMap
    (corner J U.toContinuousLinearEquiv.toContinuousLinearMap) (pencil ζ 1)
    hp hq hsp hsq hs hw hw'
  · rw [← corner_star,← corner_mul,hu,corner_one]
  · rw [← corner_star,← corner_mul,hu',corner_one]
  · rw [← corner_compression,corner_norm]
    exact compression_contractive _ _
  · exact hnw
  · rw [corner_norm]
    exact hnu
  · exact ht
  · rwa [corner_distance_to_compression]
  · exact (pencil_norm _ _).trans (max_le hζ (by simp))
  · exact (activeProj_pencil J hJ ζ 1).eq

#print axioms active_pencil_blocks
end Bohr135.Bootstrap
