import FrozenWinner
namespace Bohr135.Sector
open BidiscBohr Optim.BohrRadius Optim.BohrRadius.PositiveReal Bidisc.Agler Bidisc.CoeffGram
open Bohr135.Bootstrap Original Finset

private theorem mass_summable_below {H : Pt→ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    {r : ℝ} (hr : 0≤r) (hr' : r≤(radiusQ:ℝ)) :
    Summable (fun n => r^n*actualMass a n) := by
  have hR : 0≤(radiusQ:ℝ) := hr.trans hr'
  apply (linear_tail (fun n => mul_nonneg (pow_nonneg hr n) (actualMass_nonneg a n)) _).1
  intro n hn
  have hp : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have hs : Real.sqrt n≤n := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hu := (actualMass_le hH ha n).trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤2))
  have w := mul_le_mul (pow_le_pow_left₀ hr hr' n) hu (actualMass_nonneg a n) (pow_nonneg hR n)
  linarith only [w]

theorem near_implies_winning {H : Pt→ℂ} {a : Coeff} (hH : Normalized H) (ha : HasBidiscCoefficients H a)
    {ε : ℝ} (hε : ε ≤ 1/1000000000)
    (hne : 1-ε≤∑' n,modelRadius^n*actualMass a n) :
    1 < ∑' n,(radiusQ:ℝ)^n*actualMass a n := by
  let R : ℝ := radiusQ
  let r := modelRadius
  have hr : 0<r := modelRadius_spec.1.1
  have hrR : r≤R := modelRadius_lt_hi.le.trans (by norm_num [R,hi,lowerNumerator,radiusQ])
  have factor (n : ℕ) : (R/r)*(r^n*actualMass a n) ≤ R^n*actualMass a n := by
    cases n with
    | zero => simp [actualMass]
    | succ n =>
      have he : (R/r)*r^(n+1)=r^n*R := by rw [pow_succ];field_simp
      rw [← mul_assoc,he,pow_succ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrR n) (hr.le.trans hrR)) (actualMass_nonneg _ _)
  have s := (mass_summable_below hH ha hr.le hrR).mul_left (R/r)
  have h := s.tsum_le_tsum factor (mass_summable_below hH ha (hr.le.trans hrR) le_rfl)
  rw [tsum_mul_left] at h
  apply lt_of_lt_of_le _ h
  have ratio : 1 < R/r*(1-ε) := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hr,one_mul]
    have hiR : hi<R*(1-1/1000000000) := by norm_num [hi,lowerNumerator,R,radiusQ]
    exact modelRadius_lt_hi.trans (hiR.trans_le (mul_le_mul_of_nonneg_left (by linarith) (hr.le.trans hrR)))
  exact ratio.trans_le (mul_le_mul_of_nonneg_left hne (div_nonneg (hr.le.trans hrR) hr.le))

#print axioms near_implies_winning
end Bohr135.Sector
