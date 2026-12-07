import Lurking

/-! Reverse the order of the state unitary and the coordinate pencil by
unitary conjugation. The chosen state is independent of the pencil. -/
noncomputable section
namespace Bidisc.Agler
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem reverse_unitary_pencil (U : E ≃ₗᵢ[ℂ] E) (Z : E →L[ℂ] E) (v : E)
    (D : (E →L[ℂ] E)ˣ) (hd : (D : E →L[ℂ] E) =
      1-U.toContinuousLinearEquiv.toContinuousLinearMap*Z) :
    ∃ J : (E →L[ℂ] E)ˣ, (J : E →L[ℂ] E) =
      1-Z*U.toContinuousLinearEquiv.toContinuousLinearMap ∧
      ⟪U.symm v,(↑J⁻¹ : E →L[ℂ] E) (U.symm v)⟫_ℂ =
        ⟪v,(↑D⁻¹ : E →L[ℂ] E) v⟫_ℂ := by
  let u := U.toContinuousLinearEquiv.toUnit
  let J := u⁻¹ * D * u
  have hi : (D : E →L[ℂ] E) = 1 - (u : E →L[ℂ] E)*Z := hd
  refine ⟨J,?_,?_⟩
  · change ((↑u⁻¹ : E →L[ℂ] E) * ↑D) * (u : E →L[ℂ] E) = 1 - Z * (u : E →L[ℂ] E)
    rw [hi,mul_sub,mul_one,sub_mul,← mul_assoc,Units.inv_mul,one_mul]
  · have he : (↑J⁻¹ : E →L[ℂ] E) (U.symm v) = U.symm ((↑D⁻¹ : E →L[ℂ] E) v) := by
      change U.symm ((↑D⁻¹ : E →L[ℂ] E) (U (U.symm v))) = _
      rw [U.apply_symm_apply]
    rw [he,U.symm.inner_map_map]

end Bidisc.Agler
#print axioms Bidisc.Agler.reverse_unitary_pencil
