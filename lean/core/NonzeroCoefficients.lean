import SymmetricChart
import BinomialSimplicity

namespace BidiscBohr

/-- No positive-bidegree coefficient of the symmetric family vanishes at a
regular angle. The proof uses simplicity of the binomial polynomial's roots. -/
theorem mixed_symmetric_coefficient_ne_zero (j k : ℕ) {t : ℝ}
    (hc : Real.cos t ≠ 0) (hs : Real.sin t ≠ 0) :
    polarModelCoeff (Real.cos t) (Real.sin t) 0 0 (j+1) (k+1) ≠ 0 := by
  let c := Real.cos t
  let s := Real.sin t
  let x := chartArgument c
  let P := binomialPoly (j+1) (k+1)
  have hsc : s^2+c^2=1 := Real.sin_sq_add_cos_sq t
  have hx : x<0 := by
    dsimp only [x, chartArgument]
    apply sub_neg.mpr
    apply (lt_div_iff₀ (sq_pos_of_ne_zero hc)).2
    nlinarith only [hsc, sq_pos_of_ne_zero hs]
  intro hz
  have h := mixed_chart_coefficients j k c s hc
  change polarModelCoeff c s 0 0 (j+1) (k+1) = 0 at hz
  rw [hz] at h
  simp only [Complex.zero_re, Complex.zero_im, mul_zero] at h
  have hu := h.1.symm
  have hl : mixedL j k c = 0 := (mul_eq_zero.mp h.2.symm).resolve_left hs
  have hw : mixedW j k c = 0 := by
    change (2*mixedW j k c-mixedU j k c)/c=0 at hl
    rw [hu, sub_zero] at hl
    rcases div_eq_zero_iff.mp hl with hh|hh
    · linarith only [hh]
    · contradiction
  have hb : 0 < chartFactor j k := by dsimp only [chartFactor]; positivity
  have powc := pow_ne_zero (j+k+2) hc
  change c^(j+k+2)*P.eval x=0 at hw
  have hp : P.eval x=0 := (mul_eq_zero.mp hw).resolve_left powc
  change chartFactor j k*(c^(j+k+2)*(eulerOp P).eval x)=0 at hu
  have hq := (mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hb.ne')).resolve_left powc
  rw [eulerOp, Polynomial.eval_mul, Polynomial.eval_X] at hq
  exact binomialPoly_simple_at_negative (j+1) (k+1) x hx hp
    ((mul_eq_zero.mp hq).resolve_left hx.ne)

end BidiscBohr
