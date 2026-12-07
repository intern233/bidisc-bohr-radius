import BinomialDifferential

open Polynomial
open scoped Polynomial

namespace BidiscBohr

/-- A polynomial solution of a second-order ordinary differential equation cannot
have a multiple root at a point where the leading coefficient is nonzero. -/
theorem polynomial_ode_no_double_root (P A B G : ℝ[X]) (r : ℝ)
    (hP : P≠0) (ha : A.eval r≠0)
    (ode : A*P.derivative.derivative = B*P + G*P.derivative)
    (hp : P.IsRoot r) : ¬ P.derivative.IsRoot r := by
  intro hq
  have hmult := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hP).2 ⟨hp,hq⟩
  have constant_contra (F : ℝ[X]) (hn : F≠0) (hr : F.IsRoot r) : F.derivative≠0 := by
    intro h
    have hconst := Polynomial.eq_C_of_derivative_eq_zero h
    have hh : F.coeff 0=0 := by
      change F.eval r = 0 at hr
      rwa [hconst, eval_C] at hr
    exact hn (hconst.trans (by simp [hh]))
  have hQ := constant_contra P hP hp
  have hR := constant_contra P.derivative hQ hq
  have hA : A≠0 := by rintro rfl; simp at ha
  have hm1 := derivative_rootMultiplicity_of_root hp
  have hm2 := derivative_rootMultiplicity_of_root hq
  have dP : (X-C r)^(P.rootMultiplicity r - 1) ∣ P :=
    (Polynomial.le_rootMultiplicity_iff hP).1 (Nat.sub_le _ _)
  have dQ : (X-C r)^(P.rootMultiplicity r - 1) ∣ P.derivative :=
    (Polynomial.le_rootMultiplicity_iff hQ).1 (by rw [hm1])
  have dA : (X-C r)^(P.rootMultiplicity r - 1) ∣ A * P.derivative.derivative := by
    rw [ode]
    exact dvd_add (dP.mul_left _) (dQ.mul_left _)
  have lower := (Polynomial.le_rootMultiplicity_iff (mul_ne_zero hA hR)).2 dA
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hA hR),
    Polynomial.rootMultiplicity_eq_zero ha, zero_add, hm2, hm1] at lower
  omega

/-- The binomial polynomial and its derivative have no common negative root. -/
theorem binomialPoly_simple_at_negative (j k : ℕ) (r : ℝ) (hr : r<0)
    (hp : (binomialPoly j k).eval r = 0) : (binomialPoly j k).derivative.eval r ≠ 0 := by
  let P := binomialPoly j k
  have hp0 : P≠0 := by
    intro h
    have h0 := congrArg (fun p : ℝ[X] => p.coeff 0) h
    simp [P, binomialPoly_coeff] at h0
  apply polynomial_ode_no_double_root P (X*(1-X)) (C ((j:ℝ)*k))
    (-(C ((j:ℝ)+k)*X+(1-X))) r hp0 _ _ hp
  · simpa using mul_ne_zero (ne_of_lt hr) (by linarith : (1:ℝ)-r≠0)
  · have h := binomial_differential_equation j k
    change (1-X)*(eulerOp P).derivative = _ at h
    simp only [eulerOp, derivative_mul, derivative_X, one_mul] at h
    linear_combination h

end BidiscBohr
