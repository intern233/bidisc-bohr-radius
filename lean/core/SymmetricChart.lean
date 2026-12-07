import BinomialDifferential

open Polynomial
open scoped Polynomial

namespace BidiscBohr

noncomputable def chartFactor (j k : ℕ) : ℝ := 1/((j:ℝ)+1) + 1/((k:ℝ)+1)
noncomputable def mixedW (j k : ℕ) (c : ℝ) :=
  chartProfile (j+k) (binomialPoly (j+1) (k+1)) c
noncomputable def mixedU (j k : ℕ) (c : ℝ) :=
  chartFactor j k * chartProfile (j+k) (eulerOp (binomialPoly (j+1) (k+1))) c
noncomputable def mixedL (j k : ℕ) (c : ℝ) := (2*mixedW j k c - mixedU j k c)/c

private theorem factor_identity (j k : ℕ) :
    chartFactor j k * (((j:ℝ)+1)*((k:ℝ)+1)) = ((j:ℝ)+(k:ℝ)+2) := by
  dsimp [chartFactor]
  field_simp
  ring

private theorem mixed_recurrence (c : ℝ) (j k : ℕ) :
    reciprocalCoeff c (j+1) (k+1) = c * (reciprocalCoeff c j (k+1) + reciprocalCoeff c (j+1) k)
      - reciprocalCoeff c j k := by rw [reciprocalCoeff]

/-- On c ≠ 0 the real and imaginary parts of the coefficients of 1+2h
in positive bidegrees have their hypergeometric chart expressions. -/
theorem mixed_chart_coefficients (j k : ℕ) (c s : ℝ) (hc : c≠0) :
    2*(polarModelCoeff c s 0 0 (j+1) (k+1)).re = mixedU j k c ∧
    2*(polarModelCoeff c s 0 0 (j+1) (k+1)).im = s*mixedL j k c := by
  let x := chartArgument c
  let P := binomialPoly (j+1) (k+1)
  let J : ℝ := j+1
  let K : ℝ := k+1
  have hJ : J≠0 := by dsimp [J]; positivity
  have hK : K≠0 := by dsimp [K]; positivity
  have hcx : c^2*x = c^2-1 := by dsimp [x,chartArgument]; field_simp [hc]
  have h1 := congrArg (Polynomial.eval x) (binomialPoly_lower_first j (k+1))
  have h2 := congrArg (Polynomial.eval x) (binomialPoly_lower_second (j+1) k)
  simp only [eval_mul, eval_sub, eval_C, Nat.cast_add, Nat.cast_one] at h1 h2
  change J*(binomialPoly j (k+1)).eval x = J*P.eval x-(eulerOp P).eval x at h1
  change K*(binomialPoly (j+1) k).eval x = K*P.eval x-(eulerOp P).eval x at h2
  have hsum :
      (binomialPoly j (k+1)).eval x + (binomialPoly (j+1) k).eval x =
      2*P.eval x-chartFactor j k*(eulerOp P).eval x := by
    change _ = 2*P.eval x - (1/J+1/K)*(eulerOp P).eval x
    field_simp [hJ,hK]
    linear_combination K*h1 + J*h2
  have hfull : reciprocalCoeff c (j+1) (k+1) = mixedW j k c := by
    rw [reciprocalCoeff_binomial c x hcx]
    dsimp only [mixedW, chartProfile, x]
    rw [show (j+1)+(k+1) = (j+k)+2 by omega]
  have hSL : reciprocalCoeff c j (k+1) + reciprocalCoeff c (j+1) k = mixedL j k c := by
    rw [reciprocalCoeff_binomial c x hcx, reciprocalCoeff_binomial c x hcx]
    rw [show j+(k+1)=(j+k)+1 by omega, show (j+1)+k=(j+k)+1 by omega, ← mul_add, hsum]
    dsimp only [mixedL, mixedU, mixedW, chartProfile]
    change c^(j+k+1)*(2*P.eval x - chartFactor j k*(eulerOp P).eval x) =
      (2*(c^(j+k+2)*P.eval x) - chartFactor j k*(c^(j+k+2)*(eulerOp P).eval x))/c
    field_simp [hc]
    rw [pow_succ c (j+k+1)]
    ring
  have hr := mixed_recurrence c j k
  rw [hfull, hSL] at hr
  have hLU : c*mixedL j k c = 2*mixedW j k c - mixedU j k c := by
    rw [mixedL, mul_comm, div_mul_cancel₀ _ hc]
  rw [polarModelCoeff_explicit]
  simp only [add_zero, sub_zero, zero_pow (by decide : 2≠0), Real.sqrt_one, one_mul,
    firstShift, doubleShift, reciprocalCoeff_swap c k (j+1)]
  constructor
  · linear_combination c*hSL - 2*hr - hLU
  · linear_combination s*hSL

/-- The Euler equation gives the logarithmic derivative of the transformed
hypergeometric factor without any division by a coefficient of the model. -/
private theorem euler_prime_chart (j k : ℕ) (c : ℝ) (hc : c≠0) :
    let P := binomialPoly (j+1) (k+1)
    let x := chartArgument c
    (eulerOp P).derivative.eval x =
    c^2 * (((j:ℝ)+1)*((k:ℝ)+1)*P.eval x - ((j:ℝ)+(k:ℝ)+2)*(eulerOp P).eval x) := by
  dsimp only
  have h := congrArg (Polynomial.eval (chartArgument c)) (binomial_differential_equation (j+1) (k+1))
  simp only [eval_mul, eval_sub, eval_one, eval_X, eval_C, Nat.cast_add, Nat.cast_one] at h
  have hx : 1 - chartArgument c = 1/c^2 := by simp [chartArgument]
  rw [hx] at h
  field_simp [hc] at h
  linear_combination h

theorem mixedU_hasDerivAt (j k : ℕ) {c : ℝ} (hc : c≠0) :
    HasDerivAt (mixedU j k) (((j:ℝ)+(k:ℝ)+2) * mixedL j k c) c := by
  let P := binomialPoly (j+1) (k+1)
  have h := (chartProfile_deriv (j+k) (eulerOp P) hc).const_mul (chartFactor j k)
  have he := euler_prime_chart j k c hc
  change (eulerOp P).derivative.eval (chartArgument c) = _ at he
  convert! h using 1
  dsimp only [mixedL, mixedU, mixedW, chartProfile]
  rw [he]
  push_cast
  field_simp [hc]
  rw [pow_add c (j+k) 2]
  linear_combination -2*c^(j+k)*c^2*P.eval (chartArgument c) * factor_identity j k

noncomputable def mixedWprime (j k : ℕ) (c : ℝ) :=
  (((j:ℝ)+(k:ℝ)+2)*mixedW j k c +
    2*c^(j+k)*(binomialPoly (j+1) (k+1)).derivative.eval (chartArgument c))/c

theorem mixedW_hasDerivAt (j k : ℕ) {c : ℝ} (hc : c≠0) :
    HasDerivAt (mixedW j k) (mixedWprime j k c) c := by
  change HasDerivAt (chartProfile (j+k) (binomialPoly (j+1) (k+1))) _ c
  simpa only [mixedWprime, mixedW, Nat.cast_add] using
    chartProfile_deriv (j+k) (binomialPoly (j+1) (k+1)) hc

theorem mixedL_hasDerivAt (j k : ℕ) {c : ℝ} (hc : c≠0) :
    HasDerivAt (mixedL j k)
      ((2*mixedWprime j k c - ((j:ℝ)+(k:ℝ)+3)*mixedL j k c)/c) c := by
  have h := (((mixedW_hasDerivAt j k hc).const_mul 2).sub (mixedU_hasDerivAt j k hc)).div
    (hasDerivAt_id c) hc
  convert! h using 1
  simp only [Pi.sub_apply, Function.id_def]
  dsimp only [mixedL]
  field_simp [hc]
  ring

theorem mixedWprime_relation (j k : ℕ) {c : ℝ} (hc : c≠0) :
    let N := (j:ℝ)+(k:ℝ)+2
    N*c*(1-c^2)*mixedWprime j k c =
      N^2*(1-c^2)*mixedW j k c - 2*(((j:ℝ)+1)*((k:ℝ)+1))*mixedU j k c := by
  let P := binomialPoly (j+1) (k+1)
  let x := chartArgument c
  let N := (j:ℝ)+(k:ℝ)+2
  have hcx : c^2*x = c^2-1 := by dsimp [x,chartArgument]; field_simp [hc]
  have hp : (1-c^2)*P.derivative.eval x = -c^2*(eulerOp P).eval x := by
    rw [eulerOp, eval_mul, eval_X]
    linear_combination P.derivative.eval x * hcx
  have hwd : c*mixedWprime j k c = N*mixedW j k c + 2*c^(j+k)*P.derivative.eval x := by
    rw [mixedWprime, mul_comm, div_mul_cancel₀ _ hc]
  dsimp only
  change N*c*(1-c^2)*mixedWprime j k c =
    N^2*(1-c^2)*mixedW j k c -
      2*(((j:ℝ)+1)*((k:ℝ)+1))*(chartFactor j k*(c^(j+k+2)*(eulerOp P).eval x))
  rw [pow_add c (j+k) 2]
  have hf : chartFactor j k * (((j:ℝ)+1)*((k:ℝ)+1)) = N := factor_identity j k
  linear_combination N*(1-c^2)*hwd + 2*N*c^(j+k)*hp + 2*c^(j+k)*c^2*(eulerOp P).eval x*hf

end BidiscBohr
