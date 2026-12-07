import AccretiveTransfer
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Ring.Units

/-! The resolvent comparison in an arbitrary complete complex Hilbert space.
The two inverses are built from the input norm bounds by the Neumann series.
The real-part inequality applies also when the outer contraction has
singular defect. -/
namespace BidiscBohr.Transfer
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "A" => H →L[ℂ] H

private theorem contractive_defect (X : A) (hx : ‖X‖ ≤ 1) : 0 ≤ 1-star X*X := by
  have hs : ‖star X * X‖ ≤ 1 := by
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg X]
  exact sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg X)).mp hs)

/-- The resolvent difference factors through an operator with positive real
part. Both conclusions concern the same factor and the same inverses. -/
theorem hilbert_resolvent (X Y : A) (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ < 1) :
    ∃ (D E : Aˣ) (G : A), (D : A) = 1-Y ∧ (E : A) = 1-Y*X ∧
      G = (1-X)*(↑E⁻¹ : A)*(D : A) ∧ 0 ≤ G + star G ∧
      (↑D⁻¹ : A) - (↑E⁻¹ : A) = (↑D⁻¹ : A)*Y*G*(↑D⁻¹ : A) := by
  have hyx : ‖Y*X‖ < 1 := (norm_mul_le Y X).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg Y) hx).trans_lt hy)
  let D := Units.oneSub Y hy
  let E := Units.oneSub (Y*X) hyx
  have hD : (D : A) = 1-Y := Units.val_oneSub _ _
  have hE : (E : A) = 1-Y*X := Units.val_oneSub _ _
  let G := (1-X)*(↑E⁻¹ : A)*(D : A)
  let J : Aˣ := D⁻¹*E
  refine ⟨D,E,G,hD,hE,rfl,?_,inverse_difference X Y D E hD hE⟩
  have hc : 0 ≤ (↑D⁻¹ : A) + star (↑D⁻¹ : A) - 1 := by
    apply D.isUnit.star_left_conjugate_nonneg_iff.mp
    rw [central_energy Y D hD]
    exact contractive_defect Y hy.le
  have hj : (J : A) = 1 + ((↑D⁻¹ : A)-1)*(1-X) := denominator_factor X Y D E hD hE
  have hg : G * (J : A) = 1-X := by simp [G,J,mul_assoc]
  apply J.isUnit.star_left_conjugate_nonneg_iff.mp
  rw [transfer_energy X (↑D⁻¹ : A) (J : A) G hj hg]
  exact add_nonneg (contractive_defect X hx) (star_left_conjugate_nonneg hc _)

#print axioms hilbert_resolvent
end BidiscBohr.Transfer
