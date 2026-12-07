import ReciprocalMinor
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import C59a

noncomputable section
namespace Bohr135.Axis
open Polynomial BidiscBohr

/-- The balanced coefficient of two arbitrary affine polynomials is the
inverse-denominator coefficient, provided the two off-diagonal factors have
the prescribed product. The factors may be chosen separately for each pair. -/
theorem reciprocal_from_affine (c : ℝ) (a b : ℂ) (hab : a*b=(c:ℂ)^2-1) (j k : ℕ) :
    ((C (c:ℂ)+C a*X)^j*(C b+C (c:ℂ)*X)^k).coeff k = (reciprocalCoeff c j k:ℂ) := by
  let A : ℂ[X] := C (c:ℂ)+C a*X
  let B : ℂ[X] := C b+C (c:ℂ)*X
  have hp : A*B = C (c:ℂ)*(B+X*A)-X := by
    have hh : C a*C b = (C (c:ℂ))^2-1 := by rw [← map_mul,hab,map_sub,map_pow,map_one]
    dsimp only [A,B]
    linear_combination X*hh
  have hdeg : B.natDegree ≤ 1 := by
    dsimp only [B]
    rw [natDegree_C_add]
    exact (natDegree_C_mul_le _ _).trans (by simp)
  change (A^j*B^k).coeff k = _
  induction j generalizing k with
  | zero =>
    simp only [pow_zero,one_mul,reciprocalCoeff,Complex.ofReal_pow]
    have h := coeff_pow_of_natDegree_le (m:=k) hdeg
    simpa [B,coeff_add] using h
  | succ j hj =>
    induction k with
    | zero => simp [A,reciprocalCoeff,coeff_zero_eq_eval_zero]
    | succ k hk =>
      have hpoly : A^(j+1)*B^(k+1) = C (c:ℂ)*(A^j*B^(k+1))+
          C (c:ℂ)*(X*(A^(j+1)*B^k))-X*(A^j*B^k) := by
        calc
          _ = A^j*B^k*(A*B) := by ring
          _ = _ := by rw [hp]; ring
      rw [hpoly,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul,coeff_X_mul,
        hj,hk,hj,reciprocalCoeff]
      push_cast
      ring

#print axioms reciprocal_from_affine
end Bohr135.Axis
