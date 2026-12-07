import SymmetricODE
import NonzeroCoefficients

namespace BidiscBohr

private theorem raxis (c : ℝ) (i : ℕ) : reciprocalCoeff c i 0=c^i := by
  cases i <;> rw [reciprocalCoeff]

private theorem symmetric_swap (j k : ℕ) :
    symmetricReal j k = symmetricReal k j ∧ symmetricImag j k = symmetricImag k j := by
  have h (t : ℝ) : polarModelCoeff (Real.cos t) (Real.sin t) 0 0 j k =
      polarModelCoeff (Real.cos t) (Real.sin t) 0 0 k j := by
    rw [polarModelCoeff_explicit, polarModelCoeff_explicit]
    have hh (c : ℝ) : doubleShift c j k=doubleShift c k j := by
      cases j <;> cases k <;> simp [doubleShift, reciprocalCoeff_swap]
    simp only [hh (Real.cos t), add_zero, sub_zero, zero_pow (by decide : 2≠0), Real.sqrt_one, one_mul]
    apply Complex.ext <;> dsimp <;> ring
  exact ⟨funext (fun t => by simp only [symmetricReal, h t]),
    funext (fun t => by simp only [symmetricImag, h t])⟩

private theorem symmetric_axis (n : ℕ) :
    symmetricReal (n+1) 0 = (fun t => Real.cos t ^ (n+1)) ∧
    symmetricImag (n+1) 0 = (fun t => Real.sin t * (Real.cos t)^n) := by
  constructor <;> funext t <;>
    simp [symmetricReal, symmetricImag, polarModelCoeff_explicit, firstShift, doubleShift,
      raxis, pow_succ] <;> ring

private theorem axis_ode (n : ℕ) (t : ℝ) (hc : Real.cos t ≠ 0) (hs : Real.sin t ≠ 0) :
    let N : ℝ := (n:ℝ)+1
    HasDerivAt (symmetricReal (n+1) 0) (-N*symmetricImag (n+1) 0 t) t ∧
    HasDerivAt (symmetricImag (n+1) 0)
      ((N-N^2/(N*(Real.cos t)^2))*symmetricReal (n+1) 0 t +
      symmetricImag (n+1) 0 t/(Real.sin t*Real.cos t)) t := by
  rw [(symmetric_axis n).1,(symmetric_axis n).2]
  dsimp only
  constructor
  · convert! (Real.hasDerivAt_cos t).pow (n+1) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  · convert! (Real.hasDerivAt_sin t).mul ((Real.hasDerivAt_cos t).pow n) using 1
    have hN : (n:ℝ)+1 ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hs]
    have hcircle := Real.sin_sq_add_cos_sq t
    cases n with
    | zero =>
      simp at *
      field_simp [hc]
      nlinarith only [hcircle]
    | succ n =>
      simp only [Nat.cast_succ, Nat.add_sub_cancel] at hN ⊢
      field_simp [hc,hN]
      simp only [pow_succ]
      ring_nf
      rw [show (Real.sin t)^2=1-(Real.cos t)^2 by linarith only [hcircle]]
      simp only [Pi.mul_apply, Pi.pow_apply]
      ring

/-- The first-order system of the report, with the normalization of H=1+2h.
This single theorem covers both axes as well as all mixed monomials. -/
theorem symmetric_coefficients_ode (j k : ℕ) (hn : j+k≠0) (t : ℝ)
    (hc : Real.cos t ≠ 0) (hs : Real.sin t ≠ 0) :
    let N : ℝ := (j:ℝ)+k
    HasDerivAt (symmetricReal j k) (-N*symmetricImag j k t) t ∧
    HasDerivAt (symmetricImag j k)
      ((N-((j:ℝ)-k)^2/(N*(Real.cos t)^2))*symmetricReal j k t +
      symmetricImag j k t/(Real.sin t*Real.cos t)) t := by
  cases j with
  | zero =>
    cases k with
    | zero => simp at hn
    | succ k =>
      rw [(symmetric_swap 0 (k+1)).1, (symmetric_swap 0 (k+1)).2]
      simp only [Nat.cast_zero, Nat.cast_succ, zero_add, zero_sub, neg_sq]
      exact axis_ode k t hc hs
  | succ j =>
    cases k with
    | zero => simpa using axis_ode j t hc hs
    | succ k =>
      convert! symmetricODE_mixed j k t hc hs using 1 <;> push_cast <;> ring_nf

/-- Every nonconstant coefficient is nonzero on the regular angle range. -/
theorem symmetric_nonconstant_nonzero (j k : ℕ) (hn : j+k≠0) {t : ℝ}
    (hc : Real.cos t ≠ 0) (hs : Real.sin t ≠ 0) :
    polarModelCoeff (Real.cos t) (Real.sin t) 0 0 j k ≠ 0 := by
  cases j with
  | zero =>
    cases k with
    | zero => simp at hn
    | succ k =>
      intro h
      have hre : symmetricReal 0 (k+1) t = 0 := by simp [symmetricReal,h]
      rw [(symmetric_swap 0 (k+1)).1,(symmetric_axis k).1] at hre
      exact pow_ne_zero _ hc hre
  | succ j =>
    cases k with
    | zero =>
      intro h
      have hre : symmetricReal (j+1) 0 t = 0 := by simp [symmetricReal,h]
      rw [(symmetric_axis j).1] at hre
      exact pow_ne_zero _ hc hre
    | succ k => exact mixed_symmetric_coefficient_ne_zero j k hc hs

end BidiscBohr
