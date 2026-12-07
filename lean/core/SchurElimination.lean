import Transfer
import StateResolvent

/-! Exact Schur-complement elimination for the unitary transfer model on
orthogonal active and exterior spaces, in the coordinate-pencil-first order. -/
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The active resolvent of the contractive transfer matrix agrees with the
full resolvent on vectors supported in the active space. In particular the
two scalar matrix coefficients coincide for every pair of active vectors. -/
theorem schur_eliminate (U : SumSpace E F ≃ₗᵢ[ℂ] SumSpace E F) (Z : E →L[ℂ] E)
    (S : F →L[ℂ] F) (hz : ‖Z‖<1) (hs : ‖S‖<1)
    (D : (SumSpace E F →L[ℂ] SumSpace E F)ˣ)
    (hd : (D : SumSpace E F →L[ℂ] SumSpace E F) = 1 -
      block Z S * U.toContinuousLinearEquiv.toContinuousLinearMap) :
    ∃ (W : E →L[ℂ] E) (Y : E →L[ℂ] F) (B : (E →L[ℂ] E)ˣ),
      ‖W‖≤1 ∧ (B : E →L[ℂ] E)=1-Z*W ∧
      (∀ x, U (WithLp.toLp 2 (x,S (Y x))) = WithLp.toLp 2 (W x,Y x)) ∧
      (∀ x, ((↑D⁻¹ : SumSpace E F →L[ℂ] SumSpace E F) (WithLp.toLp 2 (x,0))).fst =
        (↑B⁻¹ : E →L[ℂ] E) x) ∧
      ∀ a b : E, ⟪WithLp.toLp 2 (a,0),
          (↑D⁻¹ : SumSpace E F →L[ℂ] SumSpace E F) (WithLp.toLp 2 (b,0))⟫_ℂ =
        ⟪a,(↑B⁻¹ : E →L[ℂ] E) b⟫_ℂ := by
  obtain ⟨W,Y,hW,eqU,_⟩ := Bidisc.Proof.exists_transfer_of_isometry U.toLinearIsometry S hs
  have hZW := (norm_mul_le Z W).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hW).trans_lt hz)
  let B := Units.oneSub (Z*W) hZW
  have hB : (B : E →L[ℂ] E)=1-Z*W := Units.val_oneSub _ _
  have he (x : E) : (D : SumSpace E F →L[ℂ] SumSpace E F) (WithLp.toLp 2 (x,S (Y x))) =
      WithLp.toLp 2 ((B : E →L[ℂ] E) x,0) := by
    rw [hd,hB]
    change WithLp.toLp 2 (x,S (Y x)) - block Z S (U (WithLp.toLp 2 (x,S (Y x)))) =
      WithLp.toLp 2 (x-Z (W x),0)
    rw [show U (WithLp.toLp 2 (x,S (Y x))) = WithLp.toLp 2 (W x,Y x) from eqU x]
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext rfl (sub_self _)
  have solve (x : E) :
      (↑D⁻¹ : SumSpace E F →L[ℂ] SumSpace E F) (WithLp.toLp 2 (x,0)) =
        WithLp.toLp 2 ((↑B⁻¹ : E →L[ℂ] E) x,S (Y ((↑B⁻¹ : E →L[ℂ] E) x))) := by
    have h := he ((↑B⁻¹ : E →L[ℂ] E) x)
    have cancel : (B : E →L[ℂ] E) ((↑B⁻¹ : E →L[ℂ] E) x) = x := by
      rw [← mul_apply_eq_comp,Units.mul_inv,one_apply_eq_self]
    rw [cancel] at h
    rw [← h,← mul_apply_eq_comp,Units.inv_mul,one_apply_eq_self]
  refine ⟨W,Y,B,hW,hB,eqU,fun x => ?_,fun a b => ?_⟩
  · rw [solve x]; rfl
  · rw [solve b,WithLp.prod_inner_apply]
    change ⟪a,(↑B⁻¹ : E →L[ℂ] E) b⟫_ℂ+⟪(0:F),_⟫_ℂ = _
    rw [inner_zero_left,add_zero]

/-- Original (UZ) order, retaining exactly the state in the Gram
coefficient inequalities. The effective transfer operator multiplies Z on
the left in this convention. -/
theorem schur_eliminate_original (U : SumSpace E F ≃ₗᵢ[ℂ] SumSpace E F) (Z : E →L[ℂ] E)
    (S : F →L[ℂ] F) (hz : ‖Z‖<1) (hs : ‖S‖<1)
    (D : (SumSpace E F →L[ℂ] SumSpace E F)ˣ)
    (hd : (D : SumSpace E F →L[ℂ] SumSpace E F) = 1 -
      U.toContinuousLinearEquiv.toContinuousLinearMap * block Z S) :
    ∃ (W : E →L[ℂ] E) (Y : E →L[ℂ] F) (B : (E →L[ℂ] E)ˣ),
      ‖W‖≤1 ∧ (B : E →L[ℂ] E)=1-W*Z ∧
      (∀ x, U (WithLp.toLp 2 (x,S (Y x))) = WithLp.toLp 2 (W x,Y x)) ∧
      (∀ x, ((↑D⁻¹ : SumSpace E F →L[ℂ] SumSpace E F) (WithLp.toLp 2 (x,0))).fst =
        (↑B⁻¹ : E →L[ℂ] E) x) ∧
      ∀ a b : E, ⟪WithLp.toLp 2 (a,0),
          (↑D⁻¹ : SumSpace E F →L[ℂ] SumSpace E F) (WithLp.toLp 2 (b,0))⟫_ℂ =
        ⟪a,(↑B⁻¹ : E →L[ℂ] E) b⟫_ℂ := by
  obtain ⟨W,Y,hW,eqU,_⟩ := Bidisc.Proof.exists_transfer_of_isometry U.toLinearIsometry S hs
  have hZW := (norm_mul_le W Z).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hW).trans_lt hz)
  let B := Units.oneSub (W*Z) hZW
  have hB : (B : E →L[ℂ] E)=1-W*Z := Units.val_oneSub _ _
  have he (x : E) : (D : SumSpace E F →L[ℂ] SumSpace E F) (WithLp.toLp 2 (x,Y (Z x))) =
      WithLp.toLp 2 ((B : E →L[ℂ] E) x,0) := by
    rw [hd,hB]
    change WithLp.toLp 2 (x,Y (Z x)) - U (WithLp.toLp 2 (Z x,S (Y (Z x)))) =
      WithLp.toLp 2 (x-W (Z x),0)
    rw [show U (WithLp.toLp 2 (Z x,S (Y (Z x)))) = WithLp.toLp 2 (W (Z x),Y (Z x)) from eqU (Z x)]
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext rfl (sub_self _)
  have solve (x : E) :
      (↑D⁻¹ : SumSpace E F →L[ℂ] SumSpace E F) (WithLp.toLp 2 (x,0)) =
        WithLp.toLp 2 ((↑B⁻¹ : E →L[ℂ] E) x,Y (Z ((↑B⁻¹ : E →L[ℂ] E) x))) := by
    have h := he ((↑B⁻¹ : E →L[ℂ] E) x)
    have cancel : (B : E →L[ℂ] E) ((↑B⁻¹ : E →L[ℂ] E) x) = x := by
      rw [← mul_apply_eq_comp,Units.mul_inv,one_apply_eq_self]
    rw [cancel] at h
    rw [← h,← mul_apply_eq_comp,Units.inv_mul,one_apply_eq_self]
  refine ⟨W,Y,B,hW,hB,eqU,fun x => ?_,fun a b => ?_⟩
  · rw [solve x]; rfl
  · rw [solve b,WithLp.prod_inner_apply]
    change ⟪a,(↑B⁻¹ : E →L[ℂ] E) b⟫_ℂ+⟪(0:F),_⟫_ℂ = _
    rw [inner_zero_left,add_zero]

end Bidisc.Agler
#print axioms Bidisc.Agler.schur_eliminate

#print axioms Bidisc.Agler.schur_eliminate_original
