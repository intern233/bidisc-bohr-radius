import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A coefficient-pair inequality for the two-state Bohr model

This module proves the real-variable inequality used on page 4 of the report.
The squared modulus of each coefficient in a swapped pair is
`(A ± u*D)^2 + (1-u^2-q^2)*B^2`. The coefficient minor needed for the
application to the reciprocal denominator is a separate hypothesis here.
-/

namespace BidiscBohr

/-- Rewrite the difference of squares as a minor of the denominator coefficients.
Here `X,Y,Z` are the three preceding coefficients, and `c*(X+Y)-Z` is the
coefficient given by the denominator recurrence. -/
theorem pair_discriminant_identity (c s X Y Z : ℝ) (hcircle : c ^ 2 + s ^ 2 = 1) :
    (c * (X + Y) / 2 - Z) ^ 2 + (s * (X + Y) / 2) ^ 2 - ((X - Y) / 2) ^ 2 =
      X * Y - Z * (c * (X + Y) - Z) := by
  have h := congrArg (fun t : ℝ => t * (X + Y) ^ 2) hcircle
  nlinarith only [h]

/-- A nonnegative minor supplies the hypothesis on the asymmetric coefficient. -/
theorem skew_sq_le_center_of_minor (c s X Y Z : ℝ) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hminor : 0 ≤ X * Y - Z * (c * (X + Y) - Z)) :
    ((X - Y) / 2) ^ 2 ≤ (c * (X + Y) / 2 - Z) ^ 2 + (s * (X + Y) / 2) ^ 2 := by
  apply sub_nonneg.mp
  rw [pair_discriminant_identity c s X Y Z hcircle]
  exact hminor

/-- For one coefficient, bound the modulus multiplied by the central modulus.
Opposite choices of `D` make the signed linear terms cancel. -/
private theorem signed_support (A B D u q R s x : ℝ)
    (hR : R = A ^ 2 + B ^ 2) (hs : s ^ 2 = R)
    (hx : x ^ 2 = (A + u * D) ^ 2 + (1 - u ^ 2 - q ^ 2) * B ^ 2)
    (hD : D ^ 2 ≤ R) (hdisk : u ^ 2 + q ^ 2 ≤ 1) :
    s * x ≤ R + A * (u * D) := by
  have hu : 0 ≤ 1 - u ^ 2 := by nlinarith only [hdisk, sq_nonneg q]
  have huz : (u * D) ^ 2 ≤ R := by
    nlinarith only [mul_nonneg hu (sq_nonneg D), hD]
  have hpos : 0 ≤ R + A * (u * D) := by
    nlinarith only [sq_nonneg (A + u * D), huz, hR, sq_nonneg B]
  have hRpos : 0 ≤ R := by nlinarith only [hR, sq_nonneg A, sq_nonneg B]
  have hident :
      (R + A * (u * D)) ^ 2 - (s * x) ^ 2 =
        B ^ 2 * u ^ 2 * (R - D ^ 2) + B ^ 2 * q ^ 2 * R := by
    rw [mul_pow s x 2, hs, hx, hR]
    ring
  have hsquares : (s * x) ^ 2 ≤ (R + A * (u * D)) ^ 2 := by
    apply sub_nonneg.mp
    rw [hident]
    exact add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg B) (sq_nonneg u))
      (sub_nonneg.mpr hD)) (mul_nonneg (mul_nonneg (sq_nonneg B) (sq_nonneg q)) hRpos)
  by_contra! hn
  have hsum : 0 < s * x + (R + A * (u * D)) := by linarith only [hn, hpos]
  have hprod := mul_pos (sub_pos.mpr hn) hsum
  nlinarith only [hprod, hsquares]

private theorem eq_zero_of_sq_nonpos (v : ℝ) (hv : v ^ 2 ≤ 0) : v = 0 := by
  have h : v * v = 0 := by nlinarith only [hv, sq_nonneg v]
  exact (mul_eq_zero.mp h).elim id id

/-- The sum of the two coefficient moduli is bounded by twice the central
modulus. The closed disk condition includes its boundary; zero central
modulus is also allowed. -/
theorem paired_modulus_domination (A B D u q : ℝ)
    (hD : D ^ 2 ≤ A ^ 2 + B ^ 2) (hdisk : u ^ 2 + q ^ 2 ≤ 1) :
    Real.sqrt ((A + u * D) ^ 2 + (1 - u ^ 2 - q ^ 2) * B ^ 2) +
      Real.sqrt ((A - u * D) ^ 2 + (1 - u ^ 2 - q ^ 2) * B ^ 2) ≤
      2 * Real.sqrt (A ^ 2 + B ^ 2) := by
  by_cases hz : A ^ 2 + B ^ 2 = 0
  · have ha : A = 0 := eq_zero_of_sq_nonpos A (by nlinarith only [hz, sq_nonneg B])
    have hb : B = 0 := eq_zero_of_sq_nonpos B (by nlinarith only [hz, sq_nonneg A])
    have hd : D = 0 := eq_zero_of_sq_nonpos D (by linarith only [hz, hD])
    subst A
    subst B
    subst D
    simp
  · let R := A ^ 2 + B ^ 2
    let s := Real.sqrt R
    let x := Real.sqrt ((A + u * D) ^ 2 + (1 - u ^ 2 - q ^ 2) * B ^ 2)
    let y := Real.sqrt ((A - u * D) ^ 2 + (1 - u ^ 2 - q ^ 2) * B ^ 2)
    have hRpos : 0 ≤ R := add_nonneg (sq_nonneg A) (sq_nonneg B)
    have hs : s ^ 2 = R := Real.sq_sqrt hRpos
    have hspos : 0 < s := Real.sqrt_pos.mpr (lt_of_le_of_ne hRpos (Ne.symm hz))
    have hbase : 0 ≤ (1 - u ^ 2 - q ^ 2) * B ^ 2 :=
      mul_nonneg (by linarith only [hdisk]) (sq_nonneg B)
    have hx : x ^ 2 = (A + u * D) ^ 2 + (1 - u ^ 2 - q ^ 2) * B ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) hbase)
    have hy : y ^ 2 = (A + u * (-D)) ^ 2 + (1 - u ^ 2 - q ^ 2) * B ^ 2 := by
      change (Real.sqrt _) ^ 2 = _
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg (A - u * D)) hbase)]
      ring
    have hp := signed_support A B D u q R s x rfl hs hx hD hdisk
    have hm := signed_support A B (-D) u q R s y rfl hs hy
      (by change (-D) ^ 2 ≤ A ^ 2 + B ^ 2; nlinarith only [hD]) hdisk
    change x + y ≤ 2 * s
    by_contra! hn
    have hprod := mul_pos hspos (sub_pos.mpr hn)
    nlinarith only [hp, hm, hprod, hs]

end BidiscBohr

#print axioms BidiscBohr.pair_discriminant_identity
#print axioms BidiscBohr.skew_sq_le_center_of_minor
#print axioms BidiscBohr.paired_modulus_domination
