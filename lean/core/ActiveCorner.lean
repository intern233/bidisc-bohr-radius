import ActiveResolvent

/-! The active 2-by-2 corner embeds isometrically in the full C*-algebra;
the polar comparison on the plane is exactly the ambient comparison. -/
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def corner (J : Plane →ₗᵢ[ℂ] SumSpace E F) (A : Plane →L[ℂ] Plane) :=
  J.toContinuousLinearMap.comp (A.comp J.toContinuousLinearMap.adjoint)

private theorem retract (J : Plane →ₗᵢ[ℂ] SumSpace E F) (x : Plane) :
    J.toContinuousLinearMap.adjoint (J x) = x := DFunLike.congr_fun J.adjoint_comp_self x

theorem corner_mul (J : Plane →ₗᵢ[ℂ] SumSpace E F) (A B : Plane →L[ℂ] Plane) :
    corner J (A*B) = corner J A * corner J B := by
  ext1 x
  change J (A (B (J.toContinuousLinearMap.adjoint x))) =
    J (A (J.toContinuousLinearMap.adjoint (J (B (J.toContinuousLinearMap.adjoint x)))))
  rw [retract J]

theorem corner_sub (J : Plane →ₗᵢ[ℂ] SumSpace E F) (A B : Plane →L[ℂ] Plane) :
    corner J (A-B) = corner J A - corner J B := by
  ext1 x
  exact map_sub J _ _

theorem corner_star (J : Plane →ₗᵢ[ℂ] SumSpace E F) (A : Plane →L[ℂ] Plane) :
    corner J (star A) = star (corner J A) := by
  simp [corner,star_eq_adjoint,adjoint_comp,comp_assoc]

theorem corner_one (J : Plane →ₗᵢ[ℂ] SumSpace E F) : corner J 1 = activeProj J := by
  ext1 x; rfl

theorem corner_norm (J : Plane →ₗᵢ[ℂ] SumSpace E F) (A : Plane →L[ℂ] Plane) :
    ‖corner J A‖ = ‖A‖ := by
  have hj : ‖J.toContinuousLinearMap‖ ≤ 1 :=
    J.toContinuousLinearMap.opNorm_le_bound zero_le_one (by intro x; simp)
  have hja : ‖J.toContinuousLinearMap.adjoint‖ ≤ 1 := by simpa using hj
  apply le_antisymm
  · apply (corner J A).opNorm_le_bound (norm_nonneg _)
    intro x
    change ‖J (A (J.toContinuousLinearMap.adjoint x))‖ ≤ _
    rw [J.norm_map]
    apply (A.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (J.toContinuousLinearMap.adjoint.le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) hja)
  · apply A.opNorm_le_bound (norm_nonneg _)
    intro x
    have he : corner J A (J x) = J (A x) := congrArg (fun y => J (A y)) (retract J x)
    have b := (corner J A).le_opNorm (J x)
    rwa [he,J.norm_map,J.norm_map] at b

theorem corner_compression (W : SumSpace E F ≃ₗᵢ[ℂ] SumSpace E F)
    (J : Plane →ₗᵢ[ℂ] SumSpace E F) :
    corner J (compression W J) = activeProj J * W.toContinuousLinearEquiv.toContinuousLinearMap * activeProj J := by
  ext1 x; rfl

theorem corner_distance_to_compression (W : SumSpace E F ≃ₗᵢ[ℂ] SumSpace E F)
    (J : Plane →ₗᵢ[ℂ] SumSpace E F) (A : Plane →L[ℂ] Plane) :
    ‖activeProj J * W.toContinuousLinearEquiv.toContinuousLinearMap * activeProj J-corner J A‖ =
      ‖compression W J-A‖ := by
  rw [← corner_compression,← corner_sub,corner_norm]

/-- Pythagoras for the explicit exterior residual of any full vector. -/
theorem active_energy (J : Plane →ₗᵢ[ℂ] SumSpace E F) (x : SumSpace E F) :
    ‖J.toContinuousLinearMap.adjoint x‖^2 + ‖x-activeProj J x‖^2 = ‖x‖^2 := by
  have hzero : J.toContinuousLinearMap.adjoint (x-activeProj J x) = 0 := by
    rw [map_sub]
    change J.toContinuousLinearMap.adjoint x -
      J.toContinuousLinearMap.adjoint (J (J.toContinuousLinearMap.adjoint x)) = 0
    rw [retract,sub_self]
  have orth : ⟪activeProj J x,x-activeProj J x⟫_ℂ = 0 := by
    change ⟪J.toContinuousLinearMap (J.toContinuousLinearMap.adjoint x),_⟫_ℂ=0
    rw [← adjoint_inner_right,hzero,inner_zero_right]
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
  rw [show activeProj J x+(x-activeProj J x)=x by abel] at e
  have n : ‖activeProj J x‖ = ‖J.toContinuousLinearMap.adjoint x‖ := J.norm_map _
  rw [n] at e
  simpa only [sq] using e.symm

/-- Exact relation between the exterior part of the weighted input column
and the norm deficit of the same two-dimensional unitary compression. -/
theorem weighted_column_residual (W : SumSpace E F ≃ₗᵢ[ℂ] SumSpace E F)
    (J : Plane →ₗᵢ[ℂ] SumSpace E F) (e : Plane) (a : ℂ) :
    ‖W (J (a • e)) - activeProj J (W (J (a • e)))‖^2 =
      ‖a‖^2*(‖e‖^2-‖compression W J e‖^2) := by
  have q := active_energy J (W (J (a • e)))
  change ‖compression W J (a • e)‖^2 + _ = ‖W (J (a • e))‖^2 at q
  rw [map_smul,norm_smul,mul_pow,W.norm_map,J.norm_map,norm_smul,mul_pow] at q
  linarith

end Bidisc.Agler
#print axioms Bidisc.Agler.corner_distance_to_compression

#print axioms Bidisc.Agler.weighted_column_residual
