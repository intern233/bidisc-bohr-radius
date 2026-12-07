import OriginalTarget
import CoefficientDomination

open Optim.BohrRadius

namespace BidiscBohr

private noncomputable def secondShift (c : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | j, k+1 => reciprocalCoeff c j k

private theorem shift_swap (c : ℝ) (j k : ℕ) :
    firstShift c k j = secondShift c j k := by
  cases k <;> simp [firstShift, secondShift, reciprocalCoeff_swap]

private theorem axis_right (c : ℝ) (j : ℕ) : reciprocalCoeff c j 0 = c^j := by
  cases j <;> rw [reciprocalCoeff]

/-- The exact recurrence used by the imported analytic Taylor-germ theorem. -/
private theorem centered_ratCoeff_lags (c : ℝ) (a : ℂ) (j k : ℕ) :
    ratCoeff 0 a a (-1) (-(c:ℂ)) (-(c:ℂ)) 1 j k =
      a*((firstShift c j k:ℂ)+(secondShift c j k:ℂ)) - (doubleShift c j k:ℂ) := by
  induction j,k using ratCoeff.induct with
  | case1 => simp [ratCoeff, firstShift, secondShift, doubleShift]
  | case2 j ih =>
    rw [ratCoeff.eq_2, ih]
    cases j <;>
      simp [firstShift, secondShift, doubleShift, axis_right, pow_succ] <;> ring
  | case3 k ih =>
    rw [ratCoeff.eq_3, ih]
    cases k <;>
      simp [firstShift, secondShift, doubleShift, reciprocalCoeff, pow_succ] <;> ring
  | case4 j k h1 h2 h3 =>
    rw [ratCoeff.eq_4, h1, h2, h3]
    cases j <;> cases k <;>
      simp [firstShift, secondShift, doubleShift, axis_right, reciprocalCoeff, pow_succ] <;> ring

/-- Identification of the centered polar family with the coefficients of the
actual rational holomorphic germ in the statement of the Bohr problem. -/
theorem polarModelCoeff_eq_original (θ : ℝ) (j k : ℕ) :
    polarModelCoeff (Real.cos θ) (Real.sin θ) 0 0 j k = Original.coeff θ j k := by
  rw [Original.coeff, centered_ratCoeff_lags, polarModelCoeff_explicit, shift_swap (Real.cos θ) j k]
  simp only [Original.phase, add_zero, sub_zero, zero_pow (by decide : 2≠0), Real.sqrt_one, one_mul]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im] <;>
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re] <;> ring_nf <;> simp

theorem centered_model_germ (θ : ℝ) :
    HasBidiscCoefficients (Original.hTheta θ) (polarModelCoeff (Real.cos θ) (Real.sin θ) 0 0) := by
  convert! Original.coeff_germ θ using 1
  funext j k
  exact polarModelCoeff_eq_original θ j k

end BidiscBohr
