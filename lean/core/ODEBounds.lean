import BinomialDifferential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace BidiscBohr

/-- Rational elementary bounds suffice on the entire curvature-check interval. -/
theorem trigonometric_enclosure {t : ℝ} (hlo : 5/8 ≤ t) (hhi : t ≤ 3/4) :
    7/10 ≤ Real.cos t ∧ 1/2 ≤ Real.sin t := by
  have ht : 0≤t := by linarith only [hlo]
  have h2 : t^2≤(3/4:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hhi) (add_nonneg (by norm_num : (0:ℝ)≤3/4) ht)]
  have h3 : t^3≤(3/4:ℝ)^3 := by
    have hh := mul_nonneg (sub_nonneg.mpr hhi) (sq_nonneg t)
    nlinarith only [hh,h2]
  constructor
  · nlinarith only [Real.one_sub_sq_div_two_le_cos (x:=t),h2]
  · nlinarith only [Real.sin_ge_sub_cube ht,hlo,h3]

/-- Squared Euclidean norm bound for the ODE matrix applied to any vector.
The assumptions on s,c are deliberately rational. -/
theorem ode_matrix_sq_bound (n d s c u v : ℝ) (hn : 1≤n)
    (hd : d^2≤n^2) (hs : 1/2≤s) (hc : 7/10≤c) :
    (-n*v)^2 + ((n-d^2/(n*c^2))*u + 1/(s*c)*v)^2 ≤
      (4*n)^2*(u^2+v^2) := by
  let a := 1/(s*c)
  let b := n-d^2/(n*c^2)
  have nc : 0 < n*c^2 := by
    have : 0<n := by linarith
    have : 0<c := by linarith
    positivity
  have sc : 1/3 ≤ s*c := by
    have h := mul_le_mul hs hc (by norm_num : (0:ℝ)≤7/10) (by linarith : 0≤s)
    nlinarith only [h]
  have hsc : 0<s*c := by linarith only [sc]
  have ha : 0≤a := by dsimp [a]; positivity
  have ha' : a≤3 := by dsimp [a]; apply (div_le_iff₀ hsc).2; linarith only [sc]
  have c2 : 1 ≤ (5/2:ℝ)*c^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (1:ℝ)),
      mul_nonneg (sub_nonneg.mpr hc) (add_nonneg (by linarith : 0≤c) (by norm_num : (0:ℝ)≤7/10))]
  have ub : d^2/(n*c^2)≤(5/2)*n := by
    apply (div_le_iff₀ nc).2
    nlinarith only [hd, mul_nonneg (sq_nonneg n) (sub_nonneg.mpr c2)]
  have hb : -(3/2)*n ≤ b := by dsimp [b]; linarith only [ub]
  have hb' : b≤(3/2)*n := by
    have h := div_nonneg (sq_nonneg d) nc.le
    dsimp [b]
    linarith only [h,hn]
  have hbs := mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hb)
  have has := mul_nonneg (sub_nonneg.mpr ha') (add_nonneg (by norm_num : (0:ℝ)≤3) ha)
  have hnn := mul_nonneg (sub_nonneg.mpr hn) (by linarith only [hn] : 0≤n+1)
  have hsum : n^2+b^2+a^2≤(4*n)^2 := by nlinarith only [hbs,has,hnn]
  have hxy := mul_nonneg (sub_nonneg.mpr hsum) (add_nonneg (sq_nonneg u) (sq_nonneg v))
  change _ + (b*u+a*v)^2 ≤ _
  nlinarith only [hxy,sq_nonneg (a*u-b*v),sq_nonneg (n*u)]

/-- A Euclidean bound for the derivative of the ODE coefficient matrix on the
same interval, using sin²+cos²=1 and the rational lower bounds. -/
theorem ode_matrix_prime_sq_bound (n d s c u v : ℝ) (hn : 1≤n)
    (hd : d^2≤n^2) (hs : 1/2≤s) (hc : 7/10≤c) (hs1 : s≤1) (hcircle : s^2+c^2=1) :
    ((-2*d^2*s/(n*c^3))*u - ((c^2-s^2)/(s^2*c^2))*v)^2 ≤
      (16*n)^2*(u^2+v^2) := by
  let b := 2*d^2*s/(n*c^3)
  let a := (c^2-s^2)/(s^2*c^2)
  have npos : 0<n := by linarith
  have spos : 0<s := by linarith
  have cpos : 0<c := by linarith
  have nc : 0 < n*c^3 := by positivity
  have sc : 1/3 ≤ s*c := by
    nlinarith only [mul_le_mul hs hc (by norm_num : (0:ℝ)≤7/10) spos.le]
  have sc2 : 1/9 ≤ s^2*c^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr sc)
      (add_nonneg (mul_nonneg spos.le cpos.le) (by norm_num : (0:ℝ)≤1/3))]
  have c3 : 1/3 ≤ c^3 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/10) hc 3
    nlinarith only [hpow]
  have bpos : 0 ≤ b := by dsimp [b]; positivity
  have bbound : b ≤ 6*n := by
    apply (div_le_iff₀ nc).2
    nlinarith only [hd, mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hs1),
      mul_nonneg (sq_nonneg n) (sub_nonneg.mpr c3)]
  have asc : 0 < s^2*c^2 := by positivity
  have alo : -9 ≤ a := by
    apply (le_div_iff₀ asc).2
    nlinarith only [sc2,hcircle,sq_nonneg c]
  have ahi : a ≤ 9 := by
    apply (div_le_iff₀ asc).2
    nlinarith only [sc2,hcircle,sq_nonneg s]
  have hb2 := mul_nonneg (sub_nonneg.mpr bbound) (add_nonneg (by linarith : 0≤6*n) bpos)
  have ha2 := mul_nonneg (sub_nonneg.mpr ahi) (sub_nonneg.mpr alo)
  have hnn := mul_nonneg (sub_nonneg.mpr hn) (by linarith only [hn] : 0≤n+1)
  have hh : a^2+b^2 ≤ (16*n)^2 := by nlinarith only [hb2,ha2,hnn,sq_nonneg n]
  have hxy := mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (sq_nonneg u) (sq_nonneg v))
  change _ ≤ _
  rw [show -2*d^2*s/(n*c^3) = -b by dsimp [b];ring]
  change (-b*u-a*v)^2 ≤ _
  nlinarith only [hxy,sq_nonneg (a*u-b*v)]

end BidiscBohr
