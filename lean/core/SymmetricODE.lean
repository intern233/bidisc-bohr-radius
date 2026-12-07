import SymmetricChart

open scoped Topology

namespace BidiscBohr

/-- Real and imaginary components of the positive-real model's nonconstant
Taylor coefficients, equal to twice those of h. -/
noncomputable def symmetricReal (j k : ℕ) (t : ℝ) :=
  2 * (polarModelCoeff (Real.cos t) (Real.sin t) 0 0 j k).re
noncomputable def symmetricImag (j k : ℕ) (t : ℝ) :=
  2 * (polarModelCoeff (Real.cos t) (Real.sin t) 0 0 j k).im

private theorem imaginary_rhs (j k : ℕ) (c s L U W D : ℝ)
    (hc : c≠0) (hs : s≠0) (hcircle : s^2+c^2=1)
    (hLU : c*L = 2*W-U)
    (hWD : ((j:ℝ)+k+2)*c*(1-c^2)*D =
      ((j:ℝ)+k+2)^2*(1-c^2)*W - 2*(((j:ℝ)+1)*((k:ℝ)+1))*U) :
    c*L - s^2*((2*D-((j:ℝ)+k+3)*L)/c) =
    (((j:ℝ)+k+2)-((j:ℝ)-k)^2/(((j:ℝ)+k+2)*c^2))*U + (s*L)/(s*c) := by
  have hN : (j:ℝ)+k+2 ≠ 0 := by positivity
  rw [mul_div_mul_left L c hs, show s^2 = 1-c^2 by linarith only [hcircle]]
  field_simp [hc,hN]
  linear_combination -2*hWD + (((j:ℝ)+k+2)^2*(1-c^2))*hLU

/-- The ordinary differential system of the manuscript for every strictly
mixed coefficient, at all angles with nonzero sine and cosine. -/
theorem symmetricODE_mixed (j k : ℕ) (t : ℝ)
    (hc : Real.cos t ≠ 0) (hs : Real.sin t ≠ 0) :
    let N := (j:ℝ)+(k:ℝ)+2
    HasDerivAt (symmetricReal (j+1) (k+1)) (-N*symmetricImag (j+1) (k+1) t) t ∧
    HasDerivAt (symmetricImag (j+1) (k+1))
      ((N-((j:ℝ)-k)^2/(N*(Real.cos t)^2))*symmetricReal (j+1) (k+1) t +
      symmetricImag (j+1) (k+1) t/(Real.sin t*Real.cos t)) t := by
  let c := Real.cos t
  let s := Real.sin t
  let L := mixedL j k c
  let U := mixedU j k c
  let W := mixedW j k c
  let D := mixedWprime j k c
  let N := (j:ℝ)+k+2
  have hu : symmetricReal (j+1) (k+1) t = U := (mixed_chart_coefficients j k c s hc).1
  have hv : symmetricImag (j+1) (k+1) t = s*L := (mixed_chart_coefficients j k c s hc).2
  have hnear : ∀ᶠ y in 𝓝 t, Real.cos y ≠ 0 := Real.continuous_cos.continuousAt.eventually_ne hc
  have hu' : HasDerivAt (symmetricReal (j+1) (k+1)) ((N*L)*(-s)) t := by
    apply ((mixedU_hasDerivAt j k hc).comp t (Real.hasDerivAt_cos t)).congr_of_eventuallyEq
    filter_upwards [hnear] with v h
    exact (mixed_chart_coefficients j k _ _ h).1
  have hv' : HasDerivAt (symmetricImag (j+1) (k+1))
      (c*L+s*(((2*D-((j:ℝ)+k+3)*L)/c)*(-s))) t := by
    apply ((Real.hasDerivAt_sin t).mul ((mixedL_hasDerivAt j k hc).comp t
      (Real.hasDerivAt_cos t))).congr_of_eventuallyEq
    filter_upwards [hnear] with v h
    exact (mixed_chart_coefficients j k _ _ h).2
  have hcv : c*L=2*W-U := by
    change c*((2*W-U)/c)=_
    rw [mul_comm,div_mul_cancel₀ _ hc]
  have he := imaginary_rhs j k c s L U W D hc hs (Real.sin_sq_add_cos_sq t)
    hcv (mixedWprime_relation j k hc)
  dsimp only
  rw [hu,hv]
  constructor
  · convert! hu' using 1
    dsimp only [N]
    ring
  · convert! hv' using 1
    change (((j:ℝ)+k+2)-((j:ℝ)-k)^2/(((j:ℝ)+k+2)*c^2))*U+(s*L)/(s*c) = _
    rw [← he]
    ring

end BidiscBohr
