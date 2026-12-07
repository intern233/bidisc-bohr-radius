import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.NoncommRing

/-!
The exact transfer comparison of page 8. In the normalized coordinates put
Y = UZ, X = W U*, D = 1-Y, E = 1-YX and G = (1-X) E⁻¹ D.
G is twice the paper's matrix F. The two inverse matrices are genuine
units. The algebra works even if 1-X is singular.
-/

namespace BidiscBohr.Transfer

section Algebra
variable {A : Type*} [Ring A]

/-- Difference of resolvents, with the low-dimensional defect isolated. -/
theorem inverse_difference (X Y : A) (D E : Aˣ)
    (hD : (D : A) = 1 - Y) (hE : (E : A) = 1 - Y * X) :
    (↑D⁻¹ : A) - (↑E⁻¹ : A) =
      (↑D⁻¹ : A) * Y * ((1-X) * (↑E⁻¹ : A) * (D : A)) * (↑D⁻¹ : A) := by
  have hdiff : (E : A) - (D : A) = Y * (1 - X) := by rw [hD, hE]; noncomm_ring
  calc
    _ = (↑D⁻¹ : A) * ((E : A) - (D : A)) * (↑E⁻¹ : A) := by
      simp [mul_sub, sub_mul, mul_assoc]
    _ = _ := by rw [hdiff]; simp [mul_assoc]

/-- The matrix that clears the denominator of the defect G. -/
theorem denominator_factor (X Y : A) (D E : Aˣ)
    (hD : (D : A) = 1 - Y) (hE : (E : A) = 1 - Y * X) :
    (↑D⁻¹ : A) * (E : A) = 1 + ((↑D⁻¹ : A) - 1) * (1 - X) := by
  have hsum : (E : A) = (D : A) + (1 - (D : A)) * (1-X) := by
    rw [hD, hE]; noncomm_ring
  have hfactor : (↑D⁻¹ : A) * (1 - (D : A)) = (↑D⁻¹ : A) - 1 := by rw [mul_sub]; simp
  rw [hsum, mul_add, ← mul_assoc (↑D⁻¹ : A) (1-(D : A)), hfactor]
  simp
end Algebra

section Energy
variable {A : Type*} [Ring A] [StarRing A]

/-- Clearing 1-Y converts the real-part inequality into the contraction inequality. -/
theorem central_energy (Y : A) (D : Aˣ) (hD : (D : A) = 1 - Y) :
    star (D : A) * ((↑D⁻¹ : A) + star (↑D⁻¹ : A) - 1) * (D : A) =
      1 - star Y * Y := by
  have hleft : star (D : A) * star (↑D⁻¹ : A) = 1 := by rw [← star_mul]; simp
  calc
    _ = star (D : A) + (D : A) - star (D : A) * (D : A) := by
      simp only [mul_sub, mul_add, sub_mul, add_mul, mul_one, hleft, one_mul]
      simp [mul_assoc]
    _ = _ := by rw [hD, star_sub, star_one]; noncomm_ring

/-- The congruence revealing the positive part of the variable defect. -/
theorem transfer_energy (X T J G : A) (hJ : J = 1 + (T-1)*(1-X))
    (hG : G * J = 1-X) :
    star J * (G + star G) * J =
      1 - star X * X + star (1-X) * (T + star T - 1) * (1-X) := by
  calc
    _ = star J * (1-X) + star (1-X) * J := by
      rw [mul_add, add_mul, mul_assoc, hG, ← star_mul, hG]
    _ = _ := by rw [hJ]; simp only [star_add, star_sub, star_mul, star_one]; noncomm_ring
end Energy

section ComplexMatrix
open Matrix
open scoped ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

/-- The transfer defect has nonnegative real part, for contractive X and Y
with the indicated resolvents. No invertibility hypothesis on 1-X is needed. -/
theorem defect_accretive (X Y : M) (D E : Mˣ)
    (hD : (D : M) = 1 - Y) (hE : (E : M) = 1 - Y * X)
    (hX : (1 - star X * X).PosSemidef) (hY : (1 - star Y * Y).PosSemidef) :
    let G := (1-X) * (↑E⁻¹ : M) * (D : M)
    (G + star G).PosSemidef := by
  let G : M := (1-X) * (↑E⁻¹ : M) * (D : M)
  let J : Mˣ := D⁻¹ * E
  have hcenter : ((↑D⁻¹ : M) + star (↑D⁻¹ : M) - 1).PosSemidef := by
    apply D.isUnit.posSemidef_star_left_conjugate_iff.mp
    rw [central_energy Y D hD]
    exact hY
  have hcong : (star ((1:M)-X) * ((↑D⁻¹ : M) + star (↑D⁻¹ : M) - 1) * (1-X)).PosSemidef :=
    hcenter.conjTranspose_mul_mul_same (1-X)
  have hJ : (J : M) = 1 + ((↑D⁻¹ : M)-1) * (1-X) :=
    denominator_factor X Y D E hD hE
  have hG : G * (J : M) = 1-X := by simp [G, J, mul_assoc]
  change (G + star G).PosSemidef
  apply J.isUnit.posSemidef_star_left_conjugate_iff.mp
  rw [transfer_energy X (↑D⁻¹ : M) (J : M) G hJ hG]
  exact hX.add hcong
end ComplexMatrix

end BidiscBohr.Transfer

#print axioms BidiscBohr.Transfer.inverse_difference
#print axioms BidiscBohr.Transfer.defect_accretive
