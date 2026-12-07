import RationalModel
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Polynomial
open scoped Polynomial

namespace BidiscBohr

private theorem choose_raise (j i : ℕ) :
    ((i:ℝ)+1) * (j.choose (i+1) : ℝ) = ((j:ℝ)-i)*(j.choose i : ℝ) := by
  by_cases hi : i ≤ j
  · have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq j i)
    push_cast [Nat.cast_sub hi] at h
    linarith only [h]
  · have hl := Nat.lt_of_not_ge hi
    simp [Nat.choose_eq_zero_of_lt hl, Nat.choose_eq_zero_of_lt (by omega : j < i+1)]

/-- The hypergeometric differential equation, cleared of the singular factor X:
(1-X) (ΘT)' = jk T - (j+k) ΘT, where Θ = X d/dX. -/
theorem binomial_differential_equation (j k : ℕ) :
    let P := binomialPoly j k
    (1-X) * (eulerOp P).derivative =
      C ((j:ℝ)*k) * P - C ((j:ℝ)+k) * eulerOp P := by
  dsimp only
  ext i
  rw [sub_mul, one_mul]
  have ec (Q : ℝ[X]) (v : ℕ) : (X*Q.derivative).coeff v = (v:ℝ)*Q.coeff v := eulerOp_coeff Q v
  cases i with
  | zero =>
    simp only [coeff_sub, coeff_X_mul_zero, coeff_derivative, eulerOp_coeff, binomialPoly_coeff,
      coeff_C_mul, Nat.cast_one, Nat.cast_zero, zero_mul, Nat.choose_zero_right]
    simp [Nat.choose_one_right]
  | succ i =>
    set t := i+1
    have h1 := choose_raise j t
    have h2 := choose_raise k t
    simp only [coeff_sub, ec, coeff_derivative, eulerOp_coeff, binomialPoly_coeff, coeff_C_mul]
    push_cast
    linear_combination (((t:ℝ)+1)*(k.choose (t+1) : ℝ))*h1 +
      (((j:ℝ)-t)*(j.choose t : ℝ))*h2

noncomputable def chartArgument (c : ℝ) := 1 - 1/c^2
noncomputable def chartProfile (m : ℕ) (P : ℝ[X]) (c : ℝ) :=
  c^(m+2) * P.eval (chartArgument c)

theorem chartArgument_deriv {c : ℝ} (hc : c≠0) :
    HasDerivAt chartArgument (2/c^3) c := by
  have h := (hasDerivAt_const c (1:ℝ)).sub
    ((hasDerivAt_const c (1:ℝ)).div (hasDerivAt_pow 2 c) (pow_ne_zero _ hc))
  convert! h using 1
  field_simp [hc]
  ring

theorem chartProfile_deriv (m : ℕ) (P : ℝ[X]) {c : ℝ} (hc : c≠0) :
    HasDerivAt (chartProfile m P)
      ((((m:ℝ)+2)*chartProfile m P c + 2*c^m*P.derivative.eval (chartArgument c))/c) c := by
  have h := (hasDerivAt_pow (m+2) c).mul
    ((P.hasDerivAt (chartArgument c)).comp c (chartArgument_deriv hc))
  convert! h using 1
  dsimp only [chartProfile, Function.comp_apply]
  rw [show m+2-1 = m+1 by omega]
  push_cast
  field_simp [hc]
  rw [pow_add c m 2, pow_succ c m]
  ring

end BidiscBohr
