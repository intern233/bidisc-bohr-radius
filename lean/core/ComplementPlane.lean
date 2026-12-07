import ActiveCorner

/-! The active 2-by-2 corner embeds isometrically in the full C*-algebra;
the polar comparison on the plane is exactly the ambient comparison. -/
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem norm_idem {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
    (P : R) (hs : star P=P) (hi : P*P=P) : ‖P‖ ≤ 1 := by
  have h : ‖star P * P‖ = ‖P‖ * ‖P‖ := CStarRing.norm_star_mul_self
  rw [hs,hi] at h
  nlinarith [norm_nonneg P]

private theorem star_one_sub {R : Type*} [Ring R] [StarRing R] (A : R)
    (h : star A=A) : star (1-A)=1-A := by rw [star_sub,star_one,h]

/-- The complementary ambient projections have the norm and algebraic
properties used for the off-diagonal leakage inequality. -/
theorem complement_projection (J : Plane →ₗᵢ[ℂ] SumSpace E F) :
    let P := activeProj J
    let Q := 1-P
    P*P=P ∧ Q*Q=Q ∧ star P=P ∧ star Q=Q ∧ P+Q=1 ∧ Q*P=0 ∧ ‖P‖≤1 ∧ ‖Q‖≤1 := by
  let P := activeProj J
  have hi : P*P=P := activeProj_idem J
  have hs : star P=P := activeProj_selfAdjoint J
  have qi : (1-P)*(1-P)=1-P := by simp only [sub_mul,mul_sub,one_mul,mul_one,hi,sub_self,sub_zero]
  have qs : star (1-P)=1-P :=
    star_one_sub (R:=SumSpace E F →L[ℂ] SumSpace E F) P hs
  exact ⟨hi,qi,hs,qs,by abel,by rw [sub_mul,one_mul,hi,sub_self],norm_idem P hs hi,norm_idem _ qs qi⟩

end Bidisc.Agler
#print axioms Bidisc.Agler.complement_projection
